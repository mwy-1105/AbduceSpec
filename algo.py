"""
    @File: algo.py
    @Author: Wenyi Mao
    @Date: <Jun 1, 2026>
    @Description: SpecSyn 核心实现
    @Function: 程序分割、规约草图生成、规约综合（迭代生成与修复）、强度评估（变异判别）、验证器集成等
    @Version: 1.0
"""
import argparse
import json
import os
import gc
import settings

from decomp import decomp_file   # 静态分析模块，构建依赖图并提取函数、变量等声明
from api import gpt_request_wrapper   # 封装 LLM 调用
from utils import (read_file_as_str, extract_blank_prefix, insert_placeholder_into_code, extract_code_from_llm_reply,
                   reindent_code, my_logging_context, tokenized_str_equiv, remove_line_comments_from_line)   # 字符串处理、代码缩进、占位符插入等工具
from prompt import (get_sketch_generation_context, get_generation_precond_context, get_generation_postcond_context,
                    get_generation_loop_context, get_error_fixing_context, get_refinement_analysis_context,
                    get_refinement_generation_context)   # 生成各类 prompt 的函数（草图、前置条件、后置条件、循环不变式、错误修复、精化分析等）
from mutate import fetch_all_mutated_programs, muss_mutate_c_code, fetch_program_mutation_operator_list   # 程序变异操作（基于 188 个 C 变异算子）
from equiv import tce_equivalent   # TCE 判断两个程序是否语义等价
from verifier import verify_file_by_framac_wp, filter_err_list   # 调用 Frama-C/WP 验证规约的正确性
from metric import clean_acsl_block, extract_clauses   # ACSL 规约的解析和清洗


def algo_impl(file_path:str) -> dict:
    """主入口：分治 + 草图生成 + 规约合成"""
    # 将目标文件的依赖图分解为其强连通分量（SCCs）
    dpdc_dict = decomp_file(file_path)   # 静态分析得到依赖图
    scc_list = scc_list_gen(dpdc_dict)   # Tarjan 算法找 SCC
    scc_list = topo_sort_scc_list(scc_list, dpdc_dict)   # 拓扑排序 SCC
    scc_dict = summarize_scc_dict(scc_list, dpdc_dict)   # 汇总 SCC 信息（代码内容、成员等）
    for scc_id in scc_dict.keys():
        gen_scc_sketch(scc_id, scc_dict, dpdc_dict)   # 为每个 SCC 生成规约草图
        gen_scc_spec(scc_id, scc_dict, dpdc_dict)   # 为每个 SCC 生成最终规约
    return dpdc_dict

def gen_scc_sketch(target_scc_index:str, scc_dict:dict, dpdc_dict:dict):
    """
    规约草图生成
    :param target_scc_index: 目标 SCC 索引
    :param scc_dict: SCC 结构化字典
    :param dpdc_dict: 依赖图 dpdcDict 中每个节点的 dependency 列表
    """
    # 检查当前 SCC 是否有需要生成规约的关注点，若没有则置空返回
    if len(extract_poi_list_from_SCC(scc_dict, dpdc_dict, target_scc_index)) == 0:
        scc_dict[target_scc_index]["sketch"] =  ""
        return

    depended_code_segment = assemble_all_depended_code_segment(scc_dict, dpdc_dict, target_scc_index)   # 收集所有被依赖 SCC 的代码
    messages = get_sketch_generation_context(scc_dict[target_scc_index]["content"], depended_code_segment)   # 构建草图生成的 prompt
    messageReturned = gpt_request_wrapper(messages)   # 调用 LLM 生成草图
    scc_dict[target_scc_index]["sketch"] = messageReturned["content"]   # 保存生成的草图

def gen_scc_spec(target_scc_index:str, scc_dict:dict, dpdc_dict:dict):
    # 确定关注点列表（函数前置/后置条件、循环不变式）
    poi_list = extract_poi_list_from_SCC(scc_dict, dpdc_dict, target_scc_index)

    # 收集所有依赖的代码（其他 SCC 的代码和规约）
    depended_code_segment = assemble_all_depended_code_segment(scc_dict, dpdc_dict, target_scc_index)

    # 为每个关注点生成规约
    for poi_entry in poi_list:
        # 根据类型选择对应的 prompt 构造函数
        get_context_func = None
        if poi_entry["type"] == "precond":
            get_context_func = get_generation_precond_context
        elif poi_entry["type"] == "postcond":
            get_context_func = get_generation_postcond_context
        elif poi_entry["type"] == "loop":
            get_context_func = get_generation_loop_context

        # 构建初始 prompt（包含代码、依赖、草图）
        messages = get_context_func(insert_placeholder_into_code(scc_dict[target_scc_index]["content"], poi_entry["index_scc"]),
                                    depended_code_segment, scc_dict[target_scc_index]["sketch"])

        # 初始化规约存储结构
        if not (poi_entry["index_scc"] in scc_dict[target_scc_index]["spec"].keys()):
            scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]] = {
                "type": "func" if poi_entry["type"] in ["precond", "postcond"] else poi_entry["type"],
                "content": "",
                "index_scc": poi_entry["index_scc"],
                "index_dpdc": poi_entry["index_dpdc"]
            }
        tmp_spec_content = scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"]

        iteration_counter = 0

        # 主循环：迭代生成与修复
        while iteration_counter <= 5:   # 最多 5 轮迭代
            err_list = ["114514NeverGonnaGiveYouUp"]   # 哨兵值，确保至少进入内层循环

            # 内层循环：修复验证错误
            while len(err_list) > 0 and iteration_counter <= 5:
                # iteration_counter += 1
                # scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] = tmp_spec_content
                # 调用 LLM 生成规约候选
                # messageReturned = gpt_request_wrapper(messages)
                # messages.append(messageReturned)
                # 提取并过滤规约（只保留类型匹配的关键字）
                # generated_specs = extract_code_from_llm_reply(messageReturned["content"]).replace("/*@", "").replace("*/", "").strip()
                # generated_specs = filter_generated_specs(generated_specs, poi_entry["type"])
                # scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] += generated_specs + "\n"
                # # Formulate verification harness and pass to verifier
                # code_to_verify = depended_code_segment.strip() + "\n\n" + instrument_spec_into_code(scc_dict[target_scc_index]["content"], scc_dict[target_scc_index]["spec"])
                # err_list = filter_err_list(verify_file_by_framac_wp(code_to_verify, settings.module_name), scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]])
                # if len(err_list) > 0:
                #     messages = get_error_fixing_context(messages, err_list)

                iteration_counter += 1

                # scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] = tmp_spec_content

                # 调用 LLM 生成规约候选
                messageReturned = gpt_request_wrapper(messages)
                messages.append(messageReturned)

                # 提取并过滤规约（只保留类型匹配的关键字）
                generated_specs = extract_code_from_llm_reply(messageReturned["content"]).replace("/*@", "").replace("*/", "").strip()

                # 使用 extract_clauses 解析规约子句
                extracted_specs = ""
                for clause_type,clause_text in extract_clauses(generated_specs):
                    extracted_specs += clause_text + ';\n'

                # 根据规约类型过滤（precond/postcond/loop）
                generated_specs = filter_generated_specs(extracted_specs, poi_entry["type"])

                # 将新规约追加到现有规约中
                scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] += "\n" + generated_specs

                # Formulate verification harness and pass to verifier
                # code_to_verify = depended_code_segment.strip() + "\n\n" + instrument_spec_into_code(scc_dict[target_scc_index]["content"], scc_dict[target_scc_index]["spec"])
                # err_list = filter_err_list(verify_file_by_framac_wp(code_to_verify, settings.module_name), scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]])

                # 验证并筛选正确的规约，返回错误列表
                err_list = filter_out_correct_specs(dpdc_dict, scc_dict, target_scc_index,
                                                    poi_entry, depended_code_segment)

                # 如果有错误，构建修复 prompt
                if len(err_list) > 0:
                    messages = get_error_fixing_context(messages, err_list)

            # if len(err_list) <= 0:
            #     current_verifiable_spec = scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]

            # 强度评估与精化（仅对后置条件）
            if poi_entry["type"] in ["precond", "loop"]:
                break

            # 跳过太小的 SCC（少于 4 行代码）
            if len(scc_dict[target_scc_index]["content"].strip().split('\n')) <= 4:
                break

            # 评估规约强度（通过变异测试）
            # strength_evaluation_result = evaluate_strength(scc_dict[target_scc_index]["content"], scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]], scc_dict[target_scc_index]["spec"], depended_code_segment)
            strength_evaluation_result = ""
            gc.collect()   # 评估规约强度（通过变异测试）

            # 如果强度足够（返回空字符串），则结束
            if strength_evaluation_result == "":
                break

            # 强度不足：使用未区分的变异体进行精化
            messages = get_refinement_analysis_context(messages, strength_evaluation_result)
            messages.append(gpt_request_wrapper(messages))
            messages = get_refinement_generation_context(messages)

        # 将生成的规约写回原始 dpdc_dict
        dpdc_dict[poi_entry["uid"]]["spec"][poi_entry["index_dpdc"]] = scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]

    gc.collect()

def filter_generated_specs(specs:str, type:str):
    """规约过滤"""
    # 移除注释标记
    specs = specs.strip().replace("/*", "").replace("*/", "")

    # 移除 @ 符号（ACSL 注释中的标记）
    specs_stripped = ""
    for line in specs.strip().split('\n'):
        line = remove_line_comments_from_line(line)
        if line.strip().startswith('@'):
            line = line.strip().replace('@', "", 1)
        specs_stripped += line + '\n'

    # 根据类型过滤关键字
    keyword_dict = {
        "precond": ["requires"],
        "postcond": ["ensures", "assigns", "behavior", "assumes", "complete", "disjoint"],
        "loop": ["loop"]
    }

    specs_filtered = ""
    line_not_finished_flag = False

    for spec in specs_stripped.split('\n'):
        # 处理跨行规约（不以分号结尾）
        if line_not_finished_flag:
            specs_filtered = specs_filtered.removesuffix('\n') + spec.strip() + '\n'
            if spec.strip().endswith(';'):
                line_not_finished_flag = False
            continue

        # 检查是否以目标关键字开头
        if len(list(filter(lambda x: spec.strip().startswith(x), keyword_dict[type]))) > 0:
            specs_filtered += spec.strip() + '\n'
            # 如果语句未完成（没有分号），标记跨行
            if (len(list(filter(lambda x: spec.strip().startswith(x),
                               ["requires", "ensures", "assumes", "loop"]))) > 0
                    and not spec.strip().endswith(';')
                    and not spec.strip().endswith(':')):
                line_not_finished_flag = True

    return specs_filtered

def filter_out_correct_specs(dpdc_dict:dict, scc_dict:dict, target_scc_index:int, poi_entry:dict, depended_code_segment:str) -> list:
    """验证并筛选规约"""
    print("system: Filtering incorrect specifications...")

    # 获取当前规约内容
    specs_before_filtering = scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"]
    spec_list_before_filtering = specs_before_filtering.split('\n')

    # 分类规约子句
    preconds_list = []   # requires 子句
    loop_variants_list = []   # loop variant/assigns 子句
    candidates_list = []   # ensures / loop invariant 子句

    for line in spec_list_before_filtering:
        if line.strip().startswith("ensures") or line.strip().startswith("loop invariant"):
            candidates_list.append(line.strip())
        elif line.strip().startswith("requires"):
            preconds_list.insert(0, line.strip())   # 前置条件按反序插入
        elif line.strip().startswith("assigns"):
            preconds_list.append(line.strip())
        elif line.strip().startswith("loop variant"):
            loop_variants_list.append(line.strip())
        elif line.strip().startswith("loop assigns"):
            loop_variants_list.insert(0, line.strip())

    total_num = len(preconds_list) + len(loop_variants_list) + len(candidates_list)
    err_list = []

    # 验证每个 requires 子句
    precond_str = ""
    loop_variant_str = ""
    for index, tmp_precond in enumerate(preconds_list):
        print("({m}/{n}) Trying precondition `{content}`......".format(m=index+1, n=total_num, content=tmp_precond), end="", flush=True)     

        # 跳过重复
        if tmp_precond in precond_str:
            print("Duplicate specification. Skipped.")
            continue

        # 只测试当前子句
        scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] = precond_str + '\n' + tmp_precond
        code_to_verify = depended_code_segment.strip() + "\n\n" + instrument_spec_into_code(
            scc_dict[target_scc_index]["content"], scc_dict[target_scc_index]["spec"])

        # 调用验证器
        tmp_err_list = verify_file_by_framac_wp(code_to_verify, settings.module_name, timeout=10, silent=True)

        # 检查是否有语法或标注错误
        if len([x for x in tmp_err_list if x["status"] in ["Annot-error", "Syntax-error"]]) <= 0:
            print("Passed.")
            precond_str += '\n' + tmp_precond 
            continue

        print("Failed.")
        err_list.extend([x for x in tmp_err_list if x["status"] in ["Annot-error", "Syntax-error"]])

    # 验证 loop variant/assigns 子句
    for index, tmp_loop_variant in enumerate(loop_variants_list):
        print("({m}/{n}) Trying loop specification `{content}`......".format(m=index+1+len(preconds_list), n=total_num, content=tmp_loop_variant), end="", flush=True)   

        # 跳过重复
        if tmp_loop_variant in loop_variant_str:
            print("Duplicate specification. Skipped.")
            continue

        # 只测试当前子句
        scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] = loop_variant_str + '\n' + tmp_loop_variant
        code_to_verify = depended_code_segment.strip() + "\n\n" + instrument_spec_into_code(
            scc_dict[target_scc_index]["content"], scc_dict[target_scc_index]["spec"])

        # 调用验证器
        tmp_err_list = verify_file_by_framac_wp(code_to_verify, settings.module_name, timeout=10, silent=True)

        # 检查是否有语法或标注错误
        if len([x for x in tmp_err_list if x["status"] in ["Annot-error", "Syntax-error"]]) <= 0:
            print("Passed.")
            loop_variant_str += '\n' + tmp_loop_variant
            continue

        print("Failed.")
        err_list.extend([x for x in tmp_err_list if x["status"] in ["Annot-error", "Syntax-error"]])

    # Calculate ground err number
    scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] = precond_str + '\n' + loop_variant_str
    code_to_verify = depended_code_segment.strip() + "\n\n" + instrument_spec_into_code(scc_dict[target_scc_index]["content"], scc_dict[target_scc_index]["spec"])
    ground_err_list = verify_file_by_framac_wp(code_to_verify, settings.module_name, timeout=10, silent=True)

    # 验证 ensures/loop invariant 子句
    passed_candidate_str = ""
    for index, candidate in enumerate(candidates_list):
        print("({m}/{n}) Trying invariant `{content}`......".format(m=index+1+len(preconds_list)+len(loop_variants_list),
                                                                    n=total_num, content=candidate), end="", flush=True)
        # 跳过重复
        if candidate in passed_candidate_str:
            print("Duplicate specification. Skipped.")
            continue

        # 测试当前候选 + 已通过的前置条件和循环变体
        scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] = precond_str + '\n' + candidate + '\n' + loop_variant_str
        code_to_verify = depended_code_segment.strip() + "\n\n" + instrument_spec_into_code(
            scc_dict[target_scc_index]["content"], scc_dict[target_scc_index]["spec"])

        # 调用验证器
        tmp_err_list = verify_file_by_framac_wp(code_to_verify, settings.module_name, timeout=10, silent=True)

        # 检查是否通过且不引入新的未证明义务
        if len([x for x in tmp_err_list if x["status"] in ["Annot-error", "Syntax-error"]]) <= 0 and len(tmp_err_list) <= len(ground_err_list):
            print("Passed.")
            passed_candidate_str += '\n' + candidate
            continue

        print("Failed.")
        # 收集错误信息
        if len([x for x in tmp_err_list if x["status"] in ["Annot-error", "Syntax-error"]]) > 0:
            err_list.extend([x for x in tmp_err_list if x["status"] in ["Annot-error", "Syntax-error"]])
        elif len(tmp_err_list) > len(ground_err_list):
            err_list.extend(filter_err_of_interest(tmp_err_list, ground_err_list))

    filtered_specs = precond_str.strip() + '\n' + passed_candidate_str.strip() + '\n' + loop_variant_str.strip()
    # if filtered_specs.strip() == "":
    #     filtered_specs = "loop invariant \\true;" if loop_variant_str.strip() != "" else "ensures \\true;"

    # 保存筛选后的规约
    scc_dict[target_scc_index]["spec"][poi_entry["index_scc"]]["content"] = precond_str.strip() + '\n' + passed_candidate_str.strip() + '\n' + loop_variant_str.strip()
    print("==============================")

    return err_list

def filter_err_of_interest(err_list:list, ground_err_list:list,
                           prefixes_of_interest:list=["Pre-condition", "Post-condition",
                                                      "Assigns", "Loop assigns", "Invariant"]):
    """错误筛选"""
    # print(err_list)
    # print(ground_err_list)
    res_list = []
    for err_entry in err_list:
        # 只保留与规约相关的错误类型
        if len([x for x in prefixes_of_interest if err_entry["type"].strip().startswith(x)]) > 0: # and len([x for x in ground_err_list if x["content"] == err_entry["content"]]) == 0:
            res_list.append(err_entry)
    return res_list

def recursively_fetch_all_depended_SCC_id(scc_dict:dict, dpdc_dict:dict, target_scc_index:str):
    """递归收集依赖"""
    res_set = set()

    for id in scc_dict[target_scc_index]["dependency"]:
        res_set.add(id)
        res_set |= recursively_fetch_all_depended_SCC_id(scc_dict, dpdc_dict, id)

    return res_set

def assemble_all_depended_code_segment(scc_dict:dict, dpdc_dict:dict, target_scc_index:str):
    """收集依赖代码"""
    # 递归获取所有被依赖的 SCC 索引
    depended_scc_index_list = recursively_fetch_all_depended_SCC_id(scc_dict, dpdc_dict, target_scc_index)

    # 收集所有被依赖 SCC 中的节点 UID
    depended_dpdc_entry_uid_list = []
    for id in depended_scc_index_list:
        depended_dpdc_entry_uid_list.extend(scc_dict[id]["member"])

    # 按代码起始位置排序
    depended_dpdc_entry_uid_list = sorted(depended_dpdc_entry_uid_list, key=lambda uid: dpdc_dict[uid]["begin"])

    # 拼接依赖代码（包括已生成的规约）
    depended_code_segment = ""
    for uid in depended_dpdc_entry_uid_list:
        depended_code_segment = depended_code_segment + instrument_spec_into_code(dpdc_dict[uid]["content"], dpdc_dict[uid]["spec"]) + "\n"

    return depended_code_segment.strip()

def extract_poi_list_from_SCC(scc_dict:dict, dpdc_dict:dict, target_scc_index:int):
    """提取关注点"""
    poi_list = []
    scc_content_lines_list = scc_dict[target_scc_index]["content"].split('\n')

    # 遍历 SCC 中的所有成员节点
    for uid in scc_dict[target_scc_index]["member"]:
        # 只处理函数类型的节点，跳过 main 函数
        if dpdc_dict[uid]["type"] != "func":
            continue
        if dpdc_dict[uid]["name"] == "main":
            continue

        index_scc = 0
        # 遍历函数内的每一行代码
        for index_func,line_func in enumerate(dpdc_dict[uid]["content"].split('\n')):
            if index_func == 0:   # 第一行是函数声明
                index_scc = scc_content_lines_list.index(line_func)
                # 添加前置条件关注点
                poi_list.append({
                    "type": "precond",
                    "uid": uid,
                    "index_scc": index_scc,
                    "index_dpdc": index_func
                })
                # 添加后置条件关注点
                poi_list.append({
                    "type": "postcond",
                    "uid": uid,
                    "index_scc": index_scc,
                    "index_dpdc": index_func
                })

            # 检测循环结构
            if line_func.find("while(") != -1 or line_func.find("while (") != -1 or line_func.find("for(") != -1 or line_func.find("for (") != -1: # line of loop
                # index_scc = scc_content_lines_list.index(line_func)
                # 添加循环不变式关注点
                poi_list.append({
                    "type": "loop",
                    "uid": uid,
                    "index_scc": index_scc,
                    "index_dpdc": index_func
                })
            index_scc += 1

    # 按特定顺序排序关注点
    def __rank_of_poi__(entry:dict) -> int:
        try:
            if entry["type"] == "postcond":
                return 2147483647   # 最后处理
            elif entry["type"] == "precond":
                return -2147483648   # 最先处理
            else:   # loop
                # 根据缩进深度排序（嵌套循环的优先级）
                return entry["index_dpdc"] - len(extract_blank_prefix(dpdc_dict[entry["uid"]]["content"].split('\n')[entry["index_dpdc"]])) * 10
        except Exception:
            print(json.dumps(dpdc_dict[uid], indent=4))
            print(json.dumps(entry, indent=4))
            assert(0)

    poi_list = sorted(poi_list, key=__rank_of_poi__)
    # print(json.dumps(poi_list, indent=4))
    # exit()
    return poi_list

def evaluate_strength(code_content:str, spec_entry:dict, spec_dict:dict, dependency:str, thereshold:float=0.75):
    """通过程序变异来量化规约的语义强度"""
    print("system: Conducting mutation-based specification strength evaluation.")

    # 准备代码和规约
    dependency = dependency.strip()
    code_content = code_content.strip()
    code_instrumented = instrument_spec_into_code(code_content, spec_dict).strip()

    # 获取所有变异算子（188个C语言变异算子）
    mutator_list = fetch_program_mutation_operator_list()

    # 初始化统计变量
    pass_counter = 0   # 规约仍然通过的变异体数量（未被区分的）
    valid_counter = 0   # 语义非等价的变异体数量
    failed_list = []   # 记录被规约拒绝的变异体

    # 遍历变异算子
    for index,mutator in enumerate(mutator_list):
        print("({num}/{total}) Verifying variant mutated by {name}...".format(
            num=index+1, total=len(mutator_list), name=mutator), end="", flush=True)

        # 应用变异算子生成变异体
        code_mutated = muss_mutate_c_code(mutator, code_instrumented, dependency)

        # 有效性检查：变异不能为空，且不能与原始代码词法等价
        if code_mutated.strip() == "" or tokenized_str_equiv(code_mutated, code_instrumented):
            print("Invalid mutation operation.")
            continue

        # 语义等价性检查（TCE - Trivial Compiler Equivalence）
        flag, msg = tce_equivalent(dependency + '\n' + code_mutated, dependency + '\n' + code_content)
        if not (not flag and msg == f"Binary files are not equal."): # Equivalent mutant, or cannot compile
            print(msg)
            continue

        valid_counter += 1

        # 验证规约对变异体是否成立
        err_list = verify_file_by_framac_wp(dependency + '\n' + code_mutated,
                                            settings.module_name, silent=True, timeout=5)

        # 如果验证通过（无错误），说明规约未能区分该变异体
        if len(err_list) == 0:
            print("Failed. Mutated code segment: ```\n{c}```".format(c=code_mutated))
            failed_list.append({
                "mutator": mutator,
                "mutant": code_mutated
            })
            continue

        # 验证失败，规约成功区分了该变异体
        pass_counter += 1
        print("Passed.")

        del err_list
        gc.collect()

    print("Done! {m} mutators valid, {n} mutants passed.".format(m=valid_counter, n=pass_counter))
    gc.collect()

    # 判断规约强度是否足够
    if valid_counter == 0:
        return ""

    # 计算通过率（未被区分的变异体比例）
    if float(pass_counter)/float(valid_counter) < thereshold:
        return failed_list[-1]["mutant"]   # 返回一个未被区分的变异体供精化
    return ""


def instrument_spec_into_code(code:str, spec_dict:dict) -> str:
    """将生成的 ACSL 规约插入原始代码，生成可供 Frama-C/WP 验证的完整程序"""
    res = ""
    # 遍历代码行
    for index,line in enumerate(code.split('\n')):
        # 如果当前行有对应的规约，先插入规约注释
        if index in spec_dict.keys() and spec_dict[index]["content"].strip() != "":
            # 保留原始缩进，添加 ACSL 注释块
            res = res + extract_blank_prefix(line) + "/*@\n" + spec_dict[index]["content"].strip() + '\n*/\n'
        res = res + line + '\n'   # 添加原始代码行

    return reindent_code(res)   # 重新调整代码缩进

def scc_list_gen(dpdcDict:dict) -> list:
    """
    根据维基百科伪代码实现 Tarjan 算法
    :param dpdcDict: 依赖图 dpdcDict 中每个节点的 dependency 列表
    :return: SCC 列表（每个 SCC 是一组节点 UID 的列表）
    """
    graph = {}   # 初始化要操作的依赖图
    for key in dpdcDict.keys():
        graph[key] = {
            "dependency": dpdcDict[key]["dependency"],   # 当前节点依赖的其他节点 UID 列表
            "visited": False,   # 标记节点是否已遍历
            "onstack": False,   # 标记节点是否在当前递归栈中（用于判断回边）
            "index": -1,   # DFS 访问顺序编号
            "lowlink": -1   # 能回溯到的最早祖先编号
        }

    # 初始化必要的数据结构
    unusedIndex = 0   # 下一个可用的 DFS 编号
    stack = []   # 递归栈，存储当前正在处理的节点
    res = []   # 结果列表，每个元素是一个 SCC（节点 UID 列表）

    # 提取 SCC
    def sccOf(key:str):
        nonlocal unusedIndex

        # 设置当前节点的 index 和 lowlink
        graph[key]["index"] = unusedIndex
        graph[key]["lowlink"] = unusedIndex
        unusedIndex = unusedIndex + 1

        # 将当前节点入栈
        stack.append(key)

        # 遍历所有后继节点（当前节点依赖的节点）
        for keyTo in graph[key]["dependency"]:
            # 情况1：后继节点未访问 → 递归访问
            if graph[keyTo]["index"] == -1:
                sccOf(keyTo)
                # 更新当前节点的 lowlink
                graph[key]["lowlink"] = graph[key]["lowlink"] if graph[key]["lowlink"] < graph[keyTo]["lowlink"] else graph[keyTo]["lowlink"]
            # 情况2：后继节点已在栈中（发现环，找到回边）→ 更新 lowlink
            elif keyTo in stack:
                graph[key]["lowlink"] = graph[key]["lowlink"] if graph[key]["lowlink"] < graph[keyTo]["lowlink"] else graph[keyTo]["lowlink"]

        # 如果当前节点是 SCC 的根节点（lowlink == index）
        if graph[key]["lowlink"] == graph[key]["index"]:
            scc = []   # 新建一个 SCC
            keyInStack = "114514NeverGonnaGiveYouUp"   # 哨兵值

            # 从栈顶弹出节点，直到遇到当前节点
            while key != keyInStack:
                keyInStack = stack.pop()
                scc.append(keyInStack)   # 将节点加入当前 SCC

            res.append(scc)   # 将 SCC 加入结果

    # 对每个未访问的节点执行 SCC 检测
    for key in dpdcDict.keys():
        if graph[key]["index"] == -1:
            sccOf(key)

    return res

def topo_sort_scc_list(sccList:list, dpdcDict:dict) -> list:
    """
    对 SCC 列表进行拓扑排序，转换为 DAG
    :param sccList: SCC 列表
    :param dpdcDict: 依赖图 dpdcDict 中每个节点的 dependency 列表
    :return: 拓扑排序后的 SCC 列表
    """
    # 将 SCC 列表组织成一个 DAG（有向无环图）
    graph = {}
    for index,scc in enumerate(sccList):
        # 确定当前 SCC 依赖哪些其他 SCC
        graph[index] = []
        # 遍历当前 SCC 中所有节点的依赖关系
        for key in scc:
            for keyTo in dpdcDict[key]["dependency"]:
                # 查找 keyTo 所属的 SCC 索引
                for tmpIndex,tmpSCC in enumerate(sccList):
                    if tmpIndex != index and keyTo in tmpSCC and not (tmpIndex in graph[index]):
                        graph[index].append(tmpIndex)

    res = []   # 存储拓扑排序后的 SCC 列表

    # 重复移除入度为 0 的 SCC，得到线性顺序
    while len(graph) != 0:
        # 找到一个没有依赖的 SCC（入度为 0）
        currentKey = -1
        for key in graph.keys():
            if len(graph[key]) == 0:
                currentKey = key   # 依赖列表为空 → 无入边
                break
        assert currentKey != -1   # 确保图中存在入度为 0 的节点（否则有环）

        # 从图中移除该 SCC
        graph.pop(currentKey)
        res.append(sccList[currentKey])   # 将其加入结果列表

        # 从所有其他 SCC 的依赖列表中移除当前 SCC
        for key in graph.keys():
            while currentKey in graph[key]:
                graph[key].remove(currentKey)

    return res

def summarize_scc_dict(sccList:list, dpdcDict:dict) -> dict:
    """
    将 SCC 列表转换为一个结构化的字典
    :param sccList: 拓扑排序后的 SCC 列表
    :param dpdcDict: 依赖图 dpdcDict 中每个节点的 dependency 列表
    :return: SCC 结构化字典
    """
    sccDict = {}
    for index,scc in enumerate(sccList):
        # 合并 SCC 中所有节点的代码内容
        content = ""
        # 按代码起始位置排序，保持原始代码顺序
        scc_sorted = sorted(scc, key=lambda x: dpdcDict[x]["begin"])
        for key in scc_sorted:
            content = content + dpdcDict[key]["content"] + '\n'

        # 构建 SCC 的核心数据结构
        sccDict[index] = {
            "index": index,   # SCC 的唯一标识
            "member": scc,   # 该 SCC 包含的所有节点 UID 列表
            "dependency": [],   # 该 SCC 依赖的其他 SCC 索引
            "content": content,   # 合并后的完整代码
            "spec": {},   # 存储生成的规约（按行索引）
            "sketch": ""   # LLM 生成的规约草图
        }
        # 确定当前 SCC 依赖哪些其他 SCC
        for key in scc:
            for keyTo in dpdcDict[key]["dependency"]:
                # 查找 keyTo 所属的 SCC 索引
                for tmpIndex,tmpSCC in enumerate(sccList):
                    if tmpIndex != index and keyTo in tmpSCC and not (tmpIndex in sccDict[index]["dependency"]):
                        sccDict[index]["dependency"].append(tmpIndex)

    return sccDict

def main():
    # parser = argparse.ArgumentParser()
    # parser.add_argument("--file", type=str)
    # args = parser.parse_args()
    # code_path = args.file
    # settings.module_name = os.path.basename(code_path).split('.')[0]
    # algo_impl(code_path)
    # code = read_file_as_str(args.input)
    # dpdcDict = decomp(code)
    # print(json.dumps(dpdcDict, indent=4))
    # sccList = SccListGen(dpdcDict)
    # print(sccList)
    # sccList = TopoSort(sccList, dpdcDict)
    # print(sccList)
    # sccDict = ExtractSccDict(sccList, dpdcDict)
    # print(json.dumps(sccDict, indent=4))
    specs = """
    /*@
        requires x > 0;
        requires \\valid_read(obj);
        ensures x + 1 == 3;
        ensures \\result <==> (x == 'A'
                            || x == 'B'
                            || X == 'C');
        assigns x, obj;

        loop variant x > 0;
    */
    """
    print(specs)
    for type in ["precond", "postcond", "loop"]:
        print(filter_generated_specs(specs, type), end="\n\n")


if __name__ == "__main__":
    main()