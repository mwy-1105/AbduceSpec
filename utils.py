"""
    @File: utils.py
    @Author: Wenyi Mao
    @Date: <Jun 3, 2026>
    @Description: 工具函数
    @Function: 命令执行、文件操作、代码处理、日志记录等辅助功能
    @Version: 1.0
"""
import time
import os
import re
import argparse
import signal
import subprocess
import settings


def run_cmd_with_timeout(cmd_list:list, timeout_s:int) -> str:
    """带超时的命令执行"""
    output = ''
    try:
        process = subprocess.Popen(
            cmd_list,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            universal_newlines=True,
            text=True,
            preexec_fn=lambda: signal.alarm(timeout_s),
        )
        for line in iter(process.stdout.readline, ''):
            output += line
            # print(line.rstrip('\n'))
        process.stdout.close()
        process.out = output
        process.wait(timeout=timeout_s)
    except subprocess.TimeoutExpired as te:
        # process.kill()
        os.killpg(os.getpgid(process.pid), signal.SIGTERM)   # 超时时，终止整个进程组
    return process.out

def run_cmd_with_shell(cmd:str) -> str:
    """使用 Shell 执行命令并返回输出"""
    return subprocess.check_output(cmd.split(), shell=True)
    # (out, err) = proc.communicate()
    # return str(out)

def read_file_as_str(filepath:str) -> str:
    """读取文件内容并返回字符串"""
    with open(filepath) as f:
        return f.read()

def remove_empty_lines(code:str) -> str:
    """删除空行"""
    res = ""
    code_list = code.split('\n')
    for line in code_list:
        if line.strip() != "":
            res = res + line + '\n'
    return res

def remove_comments_in_code(code:str) -> str:
    """删除注释"""
    return remove_empty_lines(re.sub(r"(/\*([^*]|[\r\n]|(\*+([^*/]|[\r\n])))*\*+/|//.*)", "", code))

# 日志函数
# 全局时间戳和日志目录
current_time_str = time.strftime("%Y_%m_%d_%H_%M_%S", time.localtime(time.time()))
os.makedirs(os.path.dirname(__file__) + "/logs/", exist_ok=True)

def my_logging_str(content:str):
    """字符串日志，同时向控制台和日志文件输出内容"""
    os.makedirs(os.path.join(os.path.dirname(__file__), "./logs"), exist_ok=True)
    className = settings.module_name
    print(content + "\n==============================")
    with open(os.path.dirname(__file__) + "/logs/log-{name}-{time_str}.txt".format(
            name=className, time_str=current_time_str), 'a') as f:   # 日志文件命名：logs/log-{模块名}-{时间戳}.txt
        f.write(content + '\n==============================\n')

def my_logging_context(messages:list, lastOnly:bool=True):
    """LLM 对话日志"""
    className = settings.module_name
    if len(messages) == 0:
        return
    if lastOnly:   # 只记录最后一条消息
        message = messages[-1]
        my_logging_str("{role}:\n{content}".format(role=message["role"], content=message["content"]))
    else:   # 记录所有消息
        for message in messages:
            my_logging_str("{role}:\n{content}".format(role=message["role"], content=message["content"]))

def extract_code_from_llm_reply(content:str) -> str:
    """从 LLM 回复中提取代码块（Markdown 格式）"""
    content = content.replace("```java", "```")
    content = content.replace("```c", "```")
    content = content.replace("```acsl", "```")
    contentList = content.split('```')
    if len(contentList) >= 2:   # 取分割后的第二部分（第一个代码块的内容）
        return contentList[1].strip('\n')
    else:   # 若没有代码块标记，则返回全部内容
        return contentList[0].strip('\n')

def reindent_code(code:str):
    """根据大括号 { 和 } 的数量自动调整缩进"""
    lineList = code.split('\n')
    res = ""
    currentIndentNum = 0   # 跟踪当前缩进级别
    for line in lineList:
        currentIndentNum = currentIndentNum - (line.count('}') + line.count('*/'))   # 遇到 } 或 */ 时减少缩进（先减后加行）
        res = res + ('\t' * (0 if currentIndentNum < 0 else currentIndentNum)) + line.strip() + '\n'   # 使用制表符 \t 缩进
        currentIndentNum = currentIndentNum + line.count('{') +  + line.count('/*')   # 遇到 { 或 /* 时增加缩进（先加行后增）
    return res.strip()

def extract_blank_prefix(string):
    """提取行首空白"""
    string_stripped = string.strip()
    if len(string_stripped) > 0:
        return string.split(string_stripped)[0]
    else:
        return string

def insert_placeholder_into_code(code:str, target_index:int) -> str:
    """插入占位符，用于提示 LLM 在该位置生成规约"""
    res = ""
    for index,line in enumerate(code.split('\n')):
        if index == target_index:
            res = res + extract_blank_prefix(line) + "// >>>INFILL<<<\n"
        res = res + line + '\n'
    return res.strip()    

def tokenized_str_equiv(str1:str, str2:str) -> bool:
    """词法等价性检查"""
    return str1.strip().split() == str2.strip().split()   # 通过分词（按空白分割）来比较

def remove_line_comments_from_line(line: str) -> str:
    """移除行注释：扫描一行文本，识别并去除未被引号包裹的 // 后面的内容"""
    result = []
    i = 0
    n = len(line)
    in_single = False    # 是否在单引号 ' ... ' 内
    in_double = False    # 是否在双引号 " ... " 内
    escaped = False      # 是否前一个字符是转义符 '\'

    while i < n:
        c = line[i]

        if escaped:   # 如果前一个字符是转义符，则当前字符无条件放行
            result.append(c)
            escaped = False
        elif c == '\\':   # 转义符，开启 escaped 标记
            result.append(c)
            escaped = True
        elif in_single:   # 在单引号里，遇到闭合单引号则退出
            result.append(c)
            if c == '\'':
                in_single = False
        elif in_double:   # 在双引号里，遇到闭合双引号则退出
            result.append(c)
            if c == '"':
                in_double = False
        else:   # 不在任何引号里，可以检测注释起始
            if c == '\'':
                in_single = True
                result.append(c)
            elif c == '"':
                in_double = True
                result.append(c)
            elif c == '/' and i + 1 < n and line[i + 1] == '/':   # 发现 //，后面的内容全部丢弃
                break
            else:
                result.append(c)
        i += 1

    # 保留行尾的换行符
    if line.endswith('\n'):
        result.append('\n')
    return ''.join(result)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--file", type=str)
    args = parser.parse_args()
    code = read_file_as_str(args.file)
    print(reindent_code(code))


if __name__ == "__main__":
    main()