"""
    @File: decomp.py
    @Author: Wenyi Mao
    @Date: <Jun 2, 2026>
    @Description: 静态分析模块
    @Function: 从 C 源文件中提取所有关注点，并分析其中的依赖关系
    @Version: 1.0
"""
import settings
import os
import sys
import argparse
import secrets
import json
import re

from pycparser import c_ast, c_parser, parse_file
from utils import read_file_as_str
from files import extract_code_files_dict


def decomp_proj(dirpath:str) -> dict:
    """项目级分解"""
    file_dict = extract_code_files_dict(dirpath)   # 递归提取目录中的所有 C 文件

def decomp_file(filepath:str) -> dict:
    """文件级分解"""
    poi_dict = extract_points_of_interest(filepath)   # 分析单个 C 文件，提取所有关注点及其依赖关系
    return poi_dict   # 键为 UID，值为关注点信息

class FuncDefVisitor(c_ast.NodeVisitor):
    """AST 访问器，使用 Visitor 设计模式遍历 AST，提取函数定义"""
    def __init__(self):
        super().__init__()
        self.res_dict = {}

    def visit_FuncDef(self, node):
        # 跳过 pycparser 自动生成的假头文件
        if node.decl.coord.file.find("_fake_typedefs.h") != -1:
            return
        uid = secrets.token_urlsafe()   # 生成唯一标识符
        self.res_dict[uid] = {
            "uid": uid,
            "name": node.decl.name,
            "file": node.decl.coord.file,
            "begin": node.decl.coord.line,   # pycparser 提供的行号信息
            "end": -1,
            "type": "func",
            "content": "",
            "dependency": [],
            "spec": {}
        }

    def get_res_dict(self):
        return self.res_dict

class FuncCallVisitor(c_ast.NodeVisitor):
    """提取函数调用"""
    def __init__(self, begin, end):
        super().__init__()
        self.res_dict = {}
        self.begin = begin   # 关注点的起始行
        self.end = end   # 关注点的结束行

    def visit_FuncCall(self, node):
        # 只处理当前关注点范围内的函数调用，避免跨函数干扰
        if self.begin <= node.name.coord.line and node.name.coord.line < self.end:
            # print('%s called at %s' % (self.funcname, node.name.coord))
            self.res_dict[node.name.name] = ""   # 记录被调用的函数名
        # 递归访问参数（可能包含嵌套函数调用）
        if node.args:
            self.visit(node.args)

    def get_res_dict(self):
        return self.res_dict

class StructVisitor(c_ast.NodeVisitor):
    """处理 struct 定义"""
    def __init__(self):
        super().__init__()
        self.res_dict = {}

    def visit_Struct(self, node):
        if node.coord.file.find("_fake_typedefs.h") != -1:
            return
        # 去重检查，确保同一名称的类型只记录一次
        for entry in self.res_dict.values():
            if entry["name"] == node.name:
                return
        uid = secrets.token_urlsafe()
        self.res_dict[uid] = {
            "uid": uid,
            "name": node.name,
            "file": node.coord.file,
            "begin": node.coord.line,
            "end": -1,
            "type": "struct",
            "content": "",
            "dependency": [],
            "spec": {}
        }

    def get_res_dict(self):
        return self.res_dict

class UnionVisitor(c_ast.NodeVisitor):
    """处理 union 定义"""
    def __init__(self):
        super().__init__()
        self.res_dict = {}

    def visit_Union(self, node):
        if node.coord.file.find("_fake_typedefs.h") != -1:
            return
        # 去重检查，确保同一名称的类型只记录一次
        for entry in self.res_dict.values():
            if entry["name"] == node.name:
                return
        uid = secrets.token_urlsafe()
        self.res_dict[uid] = {
            "uid": uid,
            "name": node.name,
            "file": node.coord.file,
            "begin": node.coord.line,
            "end": -1,
            "type": "union",
            "content": "",
            "dependency": [],
            "spec": {}
        }

    def get_res_dict(self):
        return self.res_dict

class EnumVisitor(c_ast.NodeVisitor):
    """处理 enum 定义"""
    def __init__(self):
        super().__init__()
        self.res_dict = {}

    def visit_Enum(self, node):
        if node.coord.file.find("_fake_typedefs.h") != -1:
            return
        # 去重检查，确保同一名称的类型只记录一次
        for entry in self.res_dict.values():
            if entry["name"] == node.name:
                return
        uid = secrets.token_urlsafe()
        self.res_dict[uid] = {
            "uid": uid,
            "name": node.name,
            "file": node.coord.file,
            "begin": node.coord.line,
            "end": -1,
            "type": "enum",
            "content": "",
            "dependency": [],
            "spec": {}
        }

    def get_res_dict(self):
        return self.res_dict

class TypedefVisitor(c_ast.NodeVisitor):
    """提取类型别名"""
    def __init__(self):
        super().__init__()
        self.res_dict = {}

    def visit_Typedef(self, node):
        if node.coord.file.find("_fake_typedefs.h") != -1:
            return
        uid = secrets.token_urlsafe()
        self.res_dict[uid] = {
            "uid": uid,
            "name": node.name,
            "file": node.coord.file,
            "begin": node.coord.line,
            "end": -1,
            "type": "typedef",
            "content": "",
            "dependency": [],
            "spec": {}
        }

    def get_res_dict(self):
        return self.res_dict

class TypeDeclVisitor(c_ast.NodeVisitor):
    """提取类型声明，用于分析函数对自定义类型的依赖"""
    def __init__(self, begin, end):
        super().__init__()
        self.res_dict = {}
        self.begin = begin
        self.end = end

    def visit_TypeDecl(self, node):
        try:
            if node.coord.file.find("_fake_typedefs.h") != -1:
                return
            if not (self.begin <= node.coord.line and node.coord.line < self.end):
                return
            uid = secrets.token_urlsafe()
            self.res_dict[uid] = {
                "uid": uid,
                "names": node.type.names if hasattr(node.type, "names") else [node.type.name],
                "file": node.coord.file,
                "begin": node.coord.line,
                "end": -1,
                "type": "typedecl",
                "content": "",
                "dependency": []
            }
        except Exception:
            return

    def get_res_dict(self):
        return self.res_dict

class DeclVisitor(c_ast.NodeVisitor):
    """提取全局变量声明（不在任何函数内部的声明）"""
    def __init__(self):
        super().__init__()
        self.res_dict = {}

    def visit_Decl(self, node):
        if node.coord.file.find("_fake_typedefs.h") != -1:
            return
        uid = secrets.token_urlsafe()
        self.res_dict[uid] = {
            "uid": uid,
            "name": node.name,
            "file": node.coord.file,
            "begin": node.coord.line,
            "end": -1,
            "type": "decl",
            "content": "",
            "dependency": [],
            "spec": {}
        }

    def get_res_dict(self):
        return self.res_dict

def extract_points_of_interest(filepath:str) -> dict:
    """协调所有 Visitor 完成关注点提取"""
    ast = parse_file(filepath, use_cpp=True, cpp_args=r'-I./pycparser/utils/fake_libc_include')   # 解析 AST

    # 提取各类语法节点
    # 提取函数定义
    func_defs_visitor = FuncDefVisitor()
    func_defs_visitor.visit(ast)
    func_dict = func_defs_visitor.get_res_dict()

    # 提取结构体
    struct_visitor = StructVisitor()
    struct_visitor.visit(ast)
    struct_dict = struct_visitor.get_res_dict()

    # 提取联合体
    union_visitor = UnionVisitor()
    union_visitor.visit(ast)
    union_dict = union_visitor.get_res_dict()

    # 提取枚举
    enum_visitor = EnumVisitor()
    enum_visitor.visit(ast)
    enum_dict = enum_visitor.get_res_dict()

    # 提取类型别名
    typedef_visitor = TypedefVisitor()
    typedef_visitor.visit(ast)
    typedef_dict = typedef_visitor.get_res_dict()

    # 合并所有字典
    poi_dict = {**func_dict, **struct_dict, **union_dict, **enum_dict, **typedef_dict}
    # print(json.dumps(poi_dict, indent=4))

    # 计算结束行号和提取内容
    for poi_entry in poi_dict.values():
        # 计算结束行号
        poi_entry["end"] = calculate_ending_lineno(filepath, poi_entry)
        # 提取源代码内容
        poi_entry["content"] = extract_poi_content(filepath, poi_entry)
        # 提取依赖关系
        poi_entry["dependency"] = extract_dependency_for_poi_entry(poi_entry, filepath, poi_dict)

    # 提取全局变量声明
    decl_visitor = DeclVisitor()
    decl_visitor.visit(ast)
    decl_dict = decl_visitor.get_res_dict()

    filtered_decl_dict = {}
    for uid,decl_entry in decl_dict.items():
        covered_flag = False

        # 检查是否已被其他关注点覆盖（如在函数内部）
        for existing_entry in poi_dict.values():
            if decl_entry["begin"] >= existing_entry["begin"] and decl_entry["begin"] < existing_entry["end"]:
                covered_flag = True
                break

        if not covered_flag:
            # 计算结束行号、提取内容、依赖
            decl_entry["end"] = calculate_ending_lineno(filepath, decl_entry)
            decl_entry["content"] = extract_poi_content(filepath, decl_entry)
            decl_entry["dependency"] = extract_dependency_for_poi_entry(decl_entry, filepath, poi_dict)
            filtered_decl_dict[uid] = decl_entry

    # 将全局变量添加到所有其他节点的依赖中
    for uid_decl,decl_entry in filtered_decl_dict.items():
        for uid_poi in poi_dict.keys():
            poi_dict[uid_poi]["dependency"].append(uid_decl)

    poi_dict = {**poi_dict, **filtered_decl_dict}

    # 提取预处理器宏和 include
    sharp_line_dict = {}
    code_list = read_file_as_str(filepath).split('\n')
    for index,line in enumerate(code_list):
        # 提取宏定义：#define NAME value
        if m := re.match(r"[\s\t\r]*#[\s\t\r]*define[\s\t\r]*([A-Za-z0-9_]+)[\s\t\r]*(.*)", line):
            uid = secrets.token_urlsafe()
            sharp_line_dict[uid] = {
                "uid": uid,
                "name": m.group(1),
                "file": filepath,
                "begin": index + 1,
                "end": index + 2,
                "type": "define",
                "content": line,
                "dependency": [],
                "spec": {}
            }
            # 所有节点都依赖该宏
            for uid_poi in poi_dict.keys():
                poi_dict[uid_poi]["dependency"].append(uid)

        # 提取 include 语句：#include <header.h>
        elif m := re.match(r"[\s\t\r]*#[\s\t\r]*include[\s\t\r]*<(.*)>[\s\t\r]*", line): # include statemtns
            uid = secrets.token_urlsafe()
            sharp_line_dict[uid] = {
                "uid": uid,
                "name": m.group(1),
                "file": filepath,
                "begin": index + 1,
                "end": index + 2,
                "type": "include",
                "content": line,
                "dependency": [],
                "spec": {}
            }
            for uid_poi in poi_dict.keys():
                poi_dict[uid_poi]["dependency"].append(uid)
         
    poi_dict = {**poi_dict, **sharp_line_dict}
    return poi_dict

def extract_dependency_for_poi_entry(poi_entry:dict, filepath:str, poi_dict:dict) -> list:
    """提取依赖关系"""
    dependency_list = []
    ast = parse_file(filepath, use_cpp=True, cpp_args=r'-I./pycparser/utils/fake_libc_include')

    # 提取函数调用依赖
    func_calls_visitor = FuncCallVisitor(poi_entry["begin"], poi_entry["end"])
    func_calls_visitor.visit(ast)
    func_call_dict = func_calls_visitor.get_res_dict()
    for key,value in func_call_dict.items():
        if key == poi_entry["name"]:   # 跳过递归调用自身
            continue
        for uid,tmp_poi_entry in poi_dict.items():
            if tmp_poi_entry["type"] == "func" and tmp_poi_entry["name"] == key:
                dependency_list.append(uid)

    # 提取类型依赖
    type_decl_visitor = TypeDeclVisitor(poi_entry["begin"], poi_entry["end"])
    type_decl_visitor.visit(ast)
    type_decl_dict = type_decl_visitor.get_res_dict()
    for key,value in type_decl_dict.items():
        for uid,tmp_poi_entry in poi_dict.items():
            if (tmp_poi_entry["name"] in value["names"]) and (uid != poi_entry["uid"]):
                dependency_list.append(uid)

    # 提取枚举和文本匹配的依赖
    for poi_uid in poi_dict.keys():
        if poi_dict[poi_uid]["type"] == "enum":
            dependency_list.append(poi_uid)
        elif poi_dict[poi_uid]["type"] != "func" and poi_dict[poi_uid]["name"] is not None and poi_dict[poi_uid]["name"] in poi_entry["content"]:
            dependency_list.append(poi_uid)

    return list(set(dependency_list))   # 去重返回

def calculate_ending_lineno(filepath:str, poi_entry:dict) -> int:
    """计算结束行号"""
    code = read_file_as_str(poi_entry["file"])
    code_list = code.split('\n')
    current_index = poi_entry["begin"] - 1
    stack_height = 0
    found_flag = False

    # 如果以分号结尾（如单行语句），立即返回
    if code_list[current_index].strip().endswith(';'):
        found_flag = True

    # 使用大括号匹配算法找到结束位置
    while not found_flag:
        stack_height = (stack_height + code_list[current_index].strip().count('{') -
                        code_list[current_index].strip().count('}'))
        if stack_height == 0 and (code_list[current_index].strip().count('}') > 0 or
                                  code_list[current_index].strip().count(';') > 0):
            found_flag = True
        current_index += 1

    ending_lineno = current_index + 1
    if ending_lineno == poi_entry["begin"]:   # 单行情况
        ending_lineno = ending_lineno + 1
    return ending_lineno

def extract_poi_content(filepath:str, poi_entry:dict) -> str:
    """提取源代码"""
    code_list = read_file_as_str(filepath).split('\n')
    code_segment = ""
    code_segment_list = code_list[poi_entry["begin"]-1 : poi_entry["end"]-1]
    for line in code_segment_list:
        code_segment = code_segment + line + "\n"
    return code_segment

def determine_corresponding_function_of_lineno(code:str, lineno:int) -> str:
    """行号定位函数"""
    tmp_filepath = os.path.join(os.path.dirname(__file__), "./tmp/tmp.c")
    with open(tmp_filepath, "w") as fp:
        fp.write(code)
    dpdc_dict = decomp_file(tmp_filepath)
    tmp_func_name = ""
    for entry in dpdc_dict.values():
        if lineno >= entry["begin"] and lineno < entry["end"]:
            tmp_func_name = entry["name"]
            continue  
    return tmp_func_name

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--file", type=str)
    args = parser.parse_args()
    dpdc_dict = decomp_file(args.file)
    print(json.dumps(dpdc_dict, indent=4))


if __name__ == "__main__":
    main()