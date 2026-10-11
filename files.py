"""
    @File: files.py
    @Author: Wenyi Mao
    @Date: <Jun 2, 2026>
    @Description: 文件系统遍历和项目结构提取模块
    @Function: 处理包含多个 C 源文件和头文件的项目目录
    @Version: 1.0
"""
import os
import secrets


def extract_code_files_dict(dirpath:str) -> dict:
    """提取代码文件字典"""
    dirpath = os.path.abspath(dirpath)
    result = {}

    # 遍历指定目录，提取所有 C 源文件（.c）和头文件（.h）的信息
    for path,dirs,files in os.walk(dirpath):
        for filename in files:
            uid = secrets.token_urlsafe()   # 生成唯一的 UID
            result[uid] = {
                "uid": uid,
                "name": filename,
                "path": os.path.join(path, filename),
                "src": filename.endswith(".c"),
                "hdr": filename.endswith(".h")
            }

def extract_files_tree(dirpath:str) -> dict:
    """提取文件树结构"""
    dirpath = os.path.abspath(dirpath)

    result = {
        "__root__": {
            "uid": "__root__",
            "name": dirpath.split(os.sep)[-1],
            "path": dirpath,
            "type": extract_path_type(dirpath),
            "parent": "",
            "childs": []
        }
    }
    extract_files_tree_recursive(dirpath, result, "__root__")   # 递归遍历子目录，填充树结构

    return result

def extract_files_tree_recursive(dirpath:str, result:dict, root_uid:str) -> dict:
    """递归构建文件树"""
    dirpath = os.path.abspath(dirpath)

    for dir in os.listdir(dirpath):
        uid = secrets.token_urlsafe()
        tmp_path = os.path.join(dirpath, dir)
        tmp_type = extract_path_type(tmp_path)

        result[uid] = {
            "uid": uid,
            "name": dir,
            "path": tmp_path,
            "type": tmp_type,
            "parent": root_uid,
            "childs": []
        }
        result[root_uid]["childs"].append(uid)   # 将当前节点添加到父节点的 childs 列表中

        # 如果是目录（"d"），递归遍历其内容
        if tmp_type == "d":
            extract_files_tree_recursive(tmp_path, result, uid)   # 传递当前节点的 UID 作为下一层的父节点

def extract_path_type(path:str) -> str:
    """判断路径类型"""
    if os.path.isfile(path):
        return "f"
    elif os.path.isdir(path):
        return "d"
    elif os.path.islink(path):
        return "l"
    else:
        return "u"