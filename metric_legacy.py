"""
    @File: metric.py
    @Author: Wenyi Mao
    @Date: <Jun 4, 2026>
    @Description: 评估指标计算模块
    @Function: 计算生成规约的精度和召回率，并与人工构造的 oracle 进行比较
    @Version: 1.0
"""
import sys
import json
import re

from pycparser import parse_file, c_ast, c_generator
from verifier import filter_err_list, verify_file_by_framac_wp
from decomp import decomp_file
from utils import read_file_as_str, remove_line_comments_from_line


# 验证规约之间蕴含关系的临时 C 代码模板
FORMAT_VERIFICATION_HARNESS = """
{deps}
/*@
    {pre}
    ensures ({target}) ==> ({oracle});
*/
void __dummy_verification_harness__ ({params}) {{}}
"""

def _safe_ratio(numerator, denominator):
    """Return a stable ratio for evaluation reporting."""
    denominator = int(denominator)
    if denominator <= 0:
        return 0.0
    return float(numerator) / float(denominator)

def calc_f1(precision, recall):
    """计算 F1 = 2PR / (P + R); 当 P + R == 0 时返回 0.0。"""
    precision = float(precision)
    recall = float(recall)
    denominator = precision + recall
    return (2.0 * precision * recall / denominator) if denominator > 0.0 else 0.0

def calc_precision(target_src_path:str, oracle_src_path:str):
    """精度计算"""
    target_spec_list = parse_acsl(target_src_path)   # 解析生成规约
    oracle_spec_list = parse_acsl(oracle_src_path)   # 解析 oracle 规约

    # 统计需要验证的规约数量
    # Legacy evaluator 保持原有语义：requires 直接计为 verified；
    # ensures / loop invariant 仍按下面的 oracle/WP harness 逐条检查。
    requires_assumed_verified = len([x for x in target_spec_list if x["type"] == "requires"])
    verified_target_spec_counter = requires_assumed_verified
    verified_non_requires_counter = 0
    total_target_spec_number = len([x for x in target_spec_list if x["type"]
                                    in ["requires", "ensures", "loop invariant"]])

    # 只验证 ensures 和 loop invariant（requires 被认为总是可验证的）
    target_spec_list = [x for x in target_spec_list if x["type"] in ["ensures", "loop invariant"]]

    # 计算 oracle 规约的错误数量（作为基线）
    oracle_code = read_file_as_str(oracle_src_path)
    oracle_code_list = oracle_code.split('\n')
    ground_truth_err_num = len([x for x in verify_file_by_framac_wp(oracle_code, "tmp", 10, True)
                                if x["status"] not in ["Extern", "Valid"]])

    # 逐个验证生成规约
    for index, target_spec_entry in enumerate(target_spec_list):
        print("({cur}/{total}) Trying generated spec `{content}`...".format(
            cur=index+1, total=len(target_spec_list), content=target_spec_entry["content"]), end="", flush=True)

        # 找到同一函数、同一类型的 oracle 规约
        oracle_candidate_spec_list = [x for x in oracle_spec_list if x["func"] == target_spec_entry["func"]
                                      and x["type"] == target_spec_entry["type"]]

        for trial, candidate_spec_entry in enumerate(oracle_candidate_spec_list):
            # 用生成规约替换 oracle 规约
            oracle_code_list_before = oracle_code_list[0:candidate_spec_entry["lineno"]]
            oracle_code_list_after = oracle_code_list[candidate_spec_entry["lineno"]:]
            # 构建验证代码
            verification_harness = ("\n".join(oracle_code_list_before) +
                                    "\n".join(oracle_code_list_after).replace(candidate_spec_entry["content"],
                                                                              candidate_spec_entry["content"] + ';\n' +
                                                                              target_spec_entry["content"], 1))

            err_list = [x for x in verify_file_by_framac_wp(verification_harness, "tmp", 10, True)
                        if x["status"] not in ["Extern", "Valid"]]   # 验证替换后的规约是否仍然有效

            # 若没有新增错误，则规约正确
            if (len([x for x in err_list
                     if x["status"] in ["Annot-error", "Syntax-error"]]) == 0 and len(err_list) <= ground_truth_err_num):
                verified_target_spec_counter += 1
                verified_non_requires_counter += 1
                print("Passed.")
                break

            if trial + 1 >= len(oracle_candidate_spec_list):
                print("Failed.")

    precision = _safe_ratio(verified_target_spec_counter, total_target_spec_number)
    print("Done! {m} specs among {n} verified. Precision: {f}".format(
        m=verified_target_spec_counter, n=total_target_spec_number, f=precision))
    return {
        "precision": precision,
        "verified_spec_count": verified_target_spec_counter,
        "generated_spec_count": total_target_spec_number,
        "requires_assumed_verified": requires_assumed_verified,
        "verified_non_requires_count": verified_non_requires_counter,
    }

def calc_recall(target_src_path:str, oracle_src_path:str):
    """召回率计算"""
    target_spec_list = parse_acsl(target_src_path)
    oracle_spec_list = parse_acsl(oracle_src_path)
    oracle_func_dict = function_variables_extractor(oracle_src_path)   # 提取函数信息

    # 过滤出兴趣点规约
    oracle_requires_list = [x for x in oracle_spec_list if x["type"] == "requires"]
    oracle_ensures_list = [x for x in oracle_spec_list if x["type"] == "ensures"]
    oracle_invariant_list = [x for x in oracle_spec_list if x["type"] == "loop invariant"]
    oracle_total_num = len(oracle_requires_list) + len(oracle_ensures_list) + len(oracle_invariant_list)

    # 提取依赖
    dpdc_dict = decomp_file(oracle_src_path)
    deps_entry_list = sorted([x for x in dpdc_dict.values() if x["type"] != "func"], key=lambda x: x["begin"])
    deps_str = ""
    for tmp_entry in deps_entry_list:
        deps_str += tmp_entry["content"] + "\n\n"
    verified_oracle_spec_counter = 0

    # 逐个验证生成规约
    for index, spec_entry in enumerate(oracle_requires_list):
        print("({cur}/{total}) Trying oracle spec `{content}`...".format(
            cur=index+1, total=oracle_total_num, content=spec_entry["content"]), end="", flush=True)

        oracle_spec_exp = extract_spec_expression(spec_entry)   # 提取规约表达式

        # 在生成规约中找匹配的候选
        candidate_spec_list = [x for x in target_spec_list
                               if x["type"] == spec_entry["type"] and x["func"] == spec_entry["func"]]
        if (len(candidate_spec_list) == 0 and
                len([x for x in target_spec_list if x["type"] == "ensures" and x["func"] == spec_entry["func"]]) != 0):
            print("Passed.")
            verified_oracle_spec_counter += 1
            continue

        # 提取参数和局部变量
        param_str = "int __result__"
        for param_entry in oracle_func_dict[spec_entry["func"]]["params"]:
            param_str += ", {type} {name}".format(
                type=param_entry["type"] if '[' not in param_entry["type"] else re.sub(r'\[[0-9]*\]', '', param_entry["type"])+'*',
                name=param_entry["name"])
        success_flag = False

        for candidate_spec_entry in candidate_spec_list:
            # 构建验证脚手架
            dummy_code = FORMAT_VERIFICATION_HARNESS.format(
                deps=deps_str, pre="", target=oracle_spec_exp, oracle=extract_spec_expression(candidate_spec_entry), params=param_str)
            dummy_code = dummy_code.replace("\\result", "__result__").replace("\\valid(", "\\valid_read(")

            # 若候选规约蕴含 oracle 规约，则验证通过
            err_list = [x for x in verify_file_by_framac_wp(dummy_code, "tmp", 10, True)
                        if x["status"] not in ["Extern", "Valid"]]
            if len(err_list) == 0:
                print("Passed.")
                success_flag = True
                verified_oracle_spec_counter += 1
                break

        if not success_flag:
            print("Failed.")

    # 验证 ensures 和 loop invariant
    for index, spec_entry in enumerate(oracle_ensures_list + oracle_invariant_list):
        print("({cur}/{total}) Trying oracle spec `{content}`...".format(
            cur=index+1+len(oracle_requires_list), total=oracle_total_num, content=spec_entry["content"]), end="", flush=True)

        oracle_spec_exp = extract_spec_expression(spec_entry)   # 提取规约表达式

        # 收集所有候选规约，用 AND 连接
        candidate_spec_list = filter(lambda x: x["type"] == spec_entry["type"]
                                               and x["func"] == spec_entry["func"], target_spec_list)
        concat_candidate_exp = "(\\true)"   # 将所有表达式拼接成一个字符串
        for candidate_spec_entry in candidate_spec_list:
            concat_candidate_exp += " && ({exp})".format(exp=extract_spec_expression(candidate_spec_entry))

        # 检索对应函数的前置条件
        oracle_precond_list = filter(lambda x: x["type"] == "requires" and x["func"] == spec_entry["func"], oracle_spec_list)
        precond_str = ""
        for tmp_entry in oracle_precond_list:
            precond_str += tmp_entry["content"] + ';\n'

        # 提取参数和局部变量
        param_str = "{type} __result__".format(
            type=oracle_func_dict[spec_entry["func"]]["type"]
            if oracle_func_dict[spec_entry["func"]]["type"] != "void" else "int")
        for param_entry in oracle_func_dict[spec_entry["func"]]["params"]:
            param_str += ", {type} {name}".format(
                type=param_entry["type"] if '[' not in param_entry["type"] else re.sub(r'\[[0-9]*\]', '', param_entry["type"])+'*',
                name=param_entry["name"])
        # if spec_entry["type"] == "loop invariant":
        #     for var_entry in oracle_func_dict[spec_entry["func"]]["locals"]:
        #         param_str += ", {type} {name}".format(
        #             type=var_entry["type"] if '[' not in var_entry["type"] else re.sub(r'\[[0-9]*\]', '', param_entry["type"])+'*',
        #             name=var_entry["name"])
        if spec_entry["type"] == "loop invariant":
            for var_entry in oracle_func_dict[spec_entry["func"]]["locals"]:
                var_type = var_entry["type"]
                if "[" in var_type:
                    var_type = (
                            re.sub(r"\[[0-9]*\]", "", var_type)
                            + "*"
                    )

                param_str += ", {type} {name}".format(
                    type=var_type,
                    name=var_entry["name"],
                )
        param_str = param_str.strip()

        # 构建验证脚手架（带前置条件）
        dummy_code = FORMAT_VERIFICATION_HARNESS.format(
            deps=deps_str, pre=precond_str, target=concat_candidate_exp, oracle=oracle_spec_exp, params=param_str)
        dummy_code = dummy_code.replace("\\result", "__result__").replace("\\valid(", "\\valid_read(")
        # print(dummy_code)

        # 若候选规约组合蕴含 oracle 规约，则验证通过
        err_list = [x for x in verify_file_by_framac_wp(dummy_code, "tmp", 10, True)
                    if x["status"] not in ["Extern", "Valid"]]
        if len(err_list) == 0:
            print("Passed.")
            verified_oracle_spec_counter += 1
            continue
        print("Failed.")

    recall = _safe_ratio(verified_oracle_spec_counter, oracle_total_num)
    print("Done! {m} specs among {n} verified. Recall: {f}".format(
        m=verified_oracle_spec_counter, n=oracle_total_num, f=recall))
    return {
        "recall": recall,
        "recovered_oracle_spec_count": verified_oracle_spec_counter,
        "oracle_spec_count": oracle_total_num,
    }

def extract_spec_expression(spec_entry:dict):
    """提取规约表达式"""
    res = spec_entry["content"].replace(spec_entry["type"], "", 1).strip()
    if res.endswith(';'):
        res = res[:-1]
    return res.strip()

def parse_acsl(filename):
    """ 解析 ACSL 规约"""
    with open(filename, "r", encoding="utf-8") as f:
        text = f.read()
    lines = text.splitlines()

    func_spans = get_functions_ast(filename)   # 获取函数范围
    blocks = extract_acsl_blocks(lines)   # 提取 /*@ ... */ 块

    results = []
    func_list = [(name, span[0], span[1]) for name, span in func_spans.items()]
    func_list.sort(key=lambda x: (x[1] or 10**9))

    for start_line, end_line, block_text in blocks:
        # 确定规约所属的函数
        assigned_fn = None
        for fname, fstart, fend in func_list:
            if fstart and fend and fstart <= start_line <= fend:
                assigned_fn = fname
                break

        # 2. if not inside, try attach to next function if only whitespace/comments between
        if not assigned_fn:
            candidate = None
            for fname, fstart, fend in func_list:
                if fstart and fstart > end_line:
                    if only_whitespace_or_comments_between(lines, end_line, fstart):
                        candidate = (fname, fstart)
                        break
            if candidate:
                assigned_fn = candidate[0]

        loop_type = detect_loop_after(lines, end_line)

        # 提取规约子句
        clauses = extract_clauses(block_text)
        for clause_type, clause_text in clauses:
            entry = {
                "content": clause_text,
                "type": clause_type,
                "lineno": start_line,
                "func": assigned_fn
            }
            # attach loop info if this is a loop clause or we detected a loop after
            if clause_type.startswith("loop") and loop_type:
                entry["loop"] = loop_type
            if entry["func"] is not None:
                results.append(entry)

    return results

def get_functions_ast(filename):
    """获取函数范围"""
    ast = parse_file(filename, use_cpp=True, cpp_args=r'-I./pycparser/utils/fake_libc_include')
    func_spans = {}

    def find_end_line(node):
        last = 0
        if getattr(node, "coord", None) and node.coord and node.coord.line:
            last = node.coord.line
        for _, child in node.children():
            last = max(last, find_end_line(child))
        return last

    class FuncVisitor(c_ast.NodeVisitor):
        def visit_FuncDef(self, node):
            start = node.decl.coord.line if node.decl and node.decl.coord else None
            end = find_end_line(node)   # 递归查找函数结束行
            func_spans[node.decl.name] = (start, end)

    FuncVisitor().visit(ast)
    return func_spans

def extract_acsl_blocks(lines):
    """
    提取 ACSL 注释块
    :param lines: C 代码行
    :return: 每个 /*@ ... */ 块的 (开始行, 结束行, 内容) 列表
    """
    blocks = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if "/*@" in line:
            start_line = i + 1
            block_lines = []
            while i < len(lines):
                block_lines.append(lines[i])
                if "*/" in lines[i]:
                    break
                i += 1
            end_line = start_line + len(block_lines) - 1
            blocks.append((start_line, end_line, "\n".join(block_lines)))
        i += 1
    return blocks


# ---------- Robust clause extraction (new) ----------
def clean_acsl_block(block_text):
    """
    清理 ACSL 块
    :param block_text: C 代码块文本
    :return: 移除 /*@ ... */ 标记和行首的 '*' 字符
    """
    # 提取 /*@ 和 */ 之间的内容
    start = block_text.find("/*@")
    if start >= 0:
        inner = block_text[start + 3:]
    else:
        inner = block_text

    end = inner.rfind("*/")
    if end >= 0:
        inner = inner[:end]

    # 清理每一行：先删除开头的空白字符，若存在则再删除一个开头的 *
    lines = inner.split('\n')
    res = ""
    for ln in lines:
        ln_stripped = ln.strip()
        # 删除行尾注释
        ln_stripped = remove_line_comments_from_line(ln_stripped).strip()
        if ln_stripped.startswith("*"):
            # 删除开头的 '*' 及其后可选的一个空格
            ln_stripped = ln_stripped[1:]
            if ln_stripped.startswith(" "):
                ln_stripped = ln_stripped[1:]
        # print(ln_stripped)
        if res.endswith(':') or res.endswith(';'):
            res += '\n'
        res += ln_stripped
    return res + '\n'

def extract_clauses(acsl_block_text):
    """提取规约子句"""
    block = clean_acsl_block(acsl_block_text)   # 移除注释标记
    results = []

    # 处理 behavior 块
    behavior_pattern = re.compile(
        r'behavior\s+(\w+)\s*:(.*?)(?=(behavior\s+\w+\s*:|complete behaviors;|disjoint behaviors;|$))',
        re.DOTALL | re.IGNORECASE,
    )

    for bmatch in behavior_pattern.finditer(block):
        bname = bmatch.group(1)
        bbody = bmatch.group(2).strip()

        # 提取 assumes 和 ensures
        assumes = []
        ensures = []

        # 分析此行为中的子句
        for line in re.split(r'\n', bbody):
            line = line.strip()
            if line.lower().startswith("assumes"):
                cond = line[len("assumes"):].strip().rstrip(";")
                assumes.append(cond)
            elif line.lower().startswith("ensures"):
                cond = line[len("ensures"):].strip().rstrip(";")
                ensures.append(cond)

        # 组合为 assumes ==> ensures
        for e in ensures:
            if assumes:
                for a in assumes:
                    combined = f"ensures ({a}) ==> ({e})"
                    results.append(("ensures", combined))
            else:
                results.append(("ensures", e))

    block = behavior_pattern.sub("", block)   # 移除 behavior 块，使其不被二次处理

    # 提取普通子句
    clause_pattern = re.compile(
        r'\b('
        r'requires|ensures|assigns|invariant|decreases|'
        r'loop\s+invariant|loop\s+assigns|loop\s+variant'
        r')\b([^\n]+;)\n',
        re.IGNORECASE | re.DOTALL,
    )

    for m in clause_pattern.finditer(block):
        ctype = m.group(1).strip()
        clause = m.group(2).strip().rstrip(";")
        results.append((ctype, f"{ctype} {clause}".strip()))

    return results

"""
def extract_clauses(acsl_block_text):
    s = _clean_acsl_block(acsl_block_text)
    if not s:
        return []

    # Keywords (multi-word ones first so we match 'loop invariant' before plain 'invariant')
    keywords = [
        "loop invariant", "loop assigns", "loop variant",
        "requires", "ensures", "assigns", "invariant", "behavior", "decreases"
    ]
    # Prepare lowercase for matching but keep original string for clause text
    sl = s.lower()

    results = []
    i = 0
    depth_paren = 0  # '(' / ')'
    depth_brack = 0  # '[' / ']'
    depth_brace = 0  # '{' / '}'
    in_quote = None  # None or quote char

    while i < len(s):
        ch = s[i]

        # Handle entering/exiting string/char literals (skip escapes)
        if in_quote:
            if ch == "\\" and i + 1 < len(s):
                i += 2
                continue
            if ch == in_quote:
                in_quote = None
            i += 1
            continue
        else:
            if ch == '"' or ch == "'":
                in_quote = ch
                i += 1
                continue

        # update depths for bracketed constructs (but only outside quotes)
        if ch == "(":
            depth_paren += 1
        elif ch == ")":
            if depth_paren > 0:
                depth_paren -= 1
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            if depth_brack > 0:
                depth_brack -= 1
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            if depth_brace > 0:
                depth_brace -= 1

        # Only consider clause keywords when we are at top-level (no open paren/bracket/brace)
        if depth_paren == 0 and depth_brack == 0 and depth_brace == 0:
            # try to match any keyword at this position (longest first by our list order)
            for kw in keywords:
                kl = len(kw)
                if sl.startswith(kw, i):
                    # Ensure keyword boundary: previous char must not be identifier char
                    if i > 0 and re.match(r"[A-Za-z0-9_\\]", s[i - 1]):
                        # previous char looks like part of identifier; skip
                        continue
                    # Start scanning forward from here to find a semicolon at depth 0
                    start = i
                    j = i
                    # local depth counters to be safe (they should be zero already)
                    p = 0
                    b = 0
                    c = 0
                    in_q = None
                    found_end = False
                    while j < len(s):
                        cj = s[j]
                        if in_q:
                            if cj == "\\" and j + 1 < len(s):
                                j += 2
                                continue
                            if cj == in_q:
                                in_q = None
                        else:
                            if cj == '"' or cj == "'":
                                in_q = cj
                                j += 1
                                continue
                            if cj == "(":
                                p += 1
                            elif cj == ")":
                                if p > 0:
                                    p -= 1
                            elif cj == "[":
                                b += 1
                            elif cj == "]":
                                if b > 0:
                                    b -= 1
                            elif cj == "{":
                                c += 1
                            elif cj == "}":
                                if c > 0:
                                    c -= 1
                            elif cj == ";" and p == 0 and b == 0 and c == 0:
                                # top-level semicolon terminates the clause
                                clause_text = s[start:j + 1].strip()
                                results.append((kw, clause_text))
                                i = j + 1
                                found_end = True
                                break
                        j += 1
                    if not found_end:
                        # No top-level semicolon found: take up to next top-level keyword or rest-of-block.
                        # Search forward for the next keyword occurrence at top-level
                        kpos = None
                        search_idx = start + kl
                        # compute top-level positions -- we reuse a simple scan similar to above but early exit
                        p = b = c = 0
                        in_q2 = None
                        idx = search_idx
                        while idx < len(s):
                            ch2 = s[idx]
                            if in_q2:
                                if ch2 == "\\" and idx + 1 < len(s):
                                    idx += 2
                                    continue
                                if ch2 == in_q2:
                                    in_q2 = None
                                    idx += 1
                                    continue
                            else:
                                if ch2 == '"' or ch2 == "'":
                                    in_q2 = ch2
                                    idx += 1
                                    continue
                                if ch2 == "(":
                                    p += 1
                                elif ch2 == ")":
                                    if p > 0:
                                        p -= 1
                                elif ch2 == "[":
                                    b += 1
                                elif ch2 == "]":
                                    if b > 0:
                                        b -= 1
                                elif ch2 == "{":
                                    c += 1
                                elif ch2 == "}":
                                    if c > 0:
                                        c -= 1
                                # only check keywords at top-level
                                if p == 0 and b == 0 and c == 0:
                                    for kw2 in keywords:
                                        if sl.startswith(kw2, idx):
                                            # ensure boundary
                                            if idx > 0 and re.match(r"[A-Za-z0-9_\\]", s[idx - 1]):
                                                continue
                                            kpos = idx
                                            break
                                    if kpos is not None:
                                        break
                            idx += 1
                        if kpos is not None:
                            clause_text = s[start:kpos].strip()
                            results.append((kw, clause_text))
                            i = kpos
                        else:
                            # give rest of block
                            clause_text = s[start:].strip()
                            results.append((kw, clause_text))
                            i = len(s)
                    break  # stop checking other keywords at this i
            else:
                i += 1
        else:
            i += 1

    # Normalize clause types (lowercase) and return
    normalized = []
    for ctype, ctext in results:
        normalized.append((ctype.lower(), ctext))
    return normalized
"""

# 辅助判断函数
def is_blank_or_comment_line(s):
    """判断行是否为空白或注释"""
    stripped = s.strip()
    if not stripped:
        return True
    if stripped.startswith("//"):
        return True
    if stripped.startswith("/*") or stripped.startswith("*") or stripped.endswith("*/"):
        return True
    return False

def only_whitespace_or_comments_between(lines, a_line, b_line):
    """判断两行之间是否只有空白或注释"""
    if a_line >= b_line:
        return False
    for idx in range(a_line, b_line - 1):
        if not is_blank_or_comment_line(lines[idx]):
            return False
    return True

def detect_loop_after(lines, block_end_line):
    """检测规约块后面是否紧跟循环"""
    i = block_end_line
    while i < len(lines):
        stripped = lines[i].strip()
        if (not stripped or stripped.startswith("//") or stripped.startswith("/*")
                or stripped.startswith("*") or stripped.endswith("*/")):
            i += 1
            continue
        m = re.match(r'^(for|while|do)\b', stripped)
        if m:
            return m.group(1)
        return None
    return None

def function_variables_extractor(file_path:str):
    """函数变量提取"""
    ast = parse_file(file_path, use_cpp=True, cpp_args=r'-I./pycparser/utils/fake_libc_include')
    extractor = FunctionExtractor()
    extractor.visit(ast)
    return extractor.func_dict

def param_info(func_decl, type_printer):
    """获取参数信息，返回形如{"name":..., "type":...}的列表"""
    info = []
    args = getattr(func_decl, 'args', None)
    if not args or not args.params:
        return info
    for p in args.params:
        if isinstance(p, c_ast.Decl):
            name = p.name or '<anon>'
            typ = type_printer.visit(p.type)
            info.append({"name": name, "type": typ})
    return info

class LocalVarCollector(c_ast.NodeVisitor):
    def __init__(self, type_printer):
        self.locals = []   # each as {"name":..., "type":..., "from_for_init":bool}
        self._seen = set()
        self._tp = type_printer

    def _record(self, decl, from_for_init=False):
        if not isinstance(decl, c_ast.Decl) or not decl.name:
            return
        # pycparser Coord objects are not hashable in some versions.
        # Store a stable string/line-column tuple instead of the Coord object itself.
        coord = getattr(decl, 'coord', None)
        coord_key = None
        if coord is not None:
            coord_key = (
                getattr(coord, 'file', None),
                getattr(coord, 'line', None),
                getattr(coord, 'column', None),
            )
        key = (decl.name, coord_key)
        if key in self._seen:
            return
        self._seen.add(key)
        self.locals.append({
            "name": decl.name,
            "type": self._tp.visit(decl.type),
            "lineno": getattr(coord, 'line', None),
            "from_for_init": from_for_init
        })

    def visit_Decl(self, node):
        """记录变量声明"""
        self._record(node, from_for_init=False)
        self.generic_visit(node)

    def visit_For(self, node):
        """处理 for 循环中的声明"""
        init = getattr(node, 'init', None)
        if isinstance(init, c_ast.Decl):
            self._record(init, from_for_init=True)   # 记录 for 循环初始化中的变量
        elif isinstance(init, c_ast.DeclList):
            for dec in (init.decls or []):
                self._record(dec, from_for_init=True)
        # Continue into inner parts:
        self.visit(node.stmt)
        if node.cond: self.visit(node.cond)
        if node.next: self.visit(node.next)

class FunctionExtractor(c_ast.NodeVisitor):
    def __init__(self):
        self._type_printer = c_generator.CGenerator()
        self.func_dict = {}

    def visit_FuncDef(self, node):
        name = node.decl.name
        typ = node.decl.type
        params = param_info(typ, self._type_printer)
        return_type_node = typ.type
        return_type = self._type_printer.visit(return_type_node)

        # 收集局部变量
        collector = LocalVarCollector(self._type_printer)
        collector.visit(node.body)

        self.func_dict[name] = {
            "name": name,
            "type": return_type,
            "params": params,
            "locals": collector.locals,
        }

def main():
    if len(sys.argv) != 3:
        print(f"Usage: python {sys.argv[0]} <target_source_file> <oracle_source_file>")
        sys.exit(1)
    target_src_filename = sys.argv[1]
    oracle_src_filename = sys.argv[2]
    precision_result = calc_precision(target_src_filename, oracle_src_filename)
    recall_result = calc_recall(target_src_filename, oracle_src_filename)

    precision = float(precision_result.get("precision", 0.0) or 0.0)
    recall = float(recall_result.get("recall", 0.0) or 0.0)
    f1 = calc_f1(precision, recall)

    print("\n=== Evaluation Summary ===")
    print(
        "Verified specification count: "
        f"{precision_result.get('verified_spec_count', 0)}/"
        f"{precision_result.get('generated_spec_count', 0)} "
        f"(requires_assumed_verified={precision_result.get('requires_assumed_verified', 0)}, "
        f"verified_ensures_or_invariants={precision_result.get('verified_non_requires_count', 0)})"
    )
    print(
        "Recovered oracle specification count: "
        f"{recall_result.get('recovered_oracle_spec_count', 0)}/"
        f"{recall_result.get('oracle_spec_count', 0)}"
    )
    print(f"Precision: {precision:.6f}")
    print(f"Recall: {recall:.6f}")
    print(f"F1: {f1:.6f}")


if __name__ == "__main__":
    main()
    # if len(sys.argv) != 2:
    #     print(f"Usage: python {sys.argv[0]} <c_source_file>")
    #     sys.exit(1)
    # filename = sys.argv[1]
    # specs = parse_acsl(filename)
    # print(json.dumps(specs, indent=4))