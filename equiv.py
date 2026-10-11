"""
    @File: equiv.py
    @Author: Wenyi Mao
    @Date: <Jun 2, 2026>
    @Description: TCE (Trivial Compiler Equivalence) 算法模块
    @Function: 判断两个 C 程序是否语义等价，是过滤语义等价变异体的关键组件
    @Version: 1.0
"""
import os
import tempfile
import subprocess
import sys
import hashlib
import gc

from typing import Tuple


def compile_source(source:str, output_path:str, compile_options: str = "") -> bool:
    """
    将 C 源代码编译成二进制可执行文件，用于后续比较
    :param source: C 源代码字符串
    :param output_path: 输出二进制文件的路径
    :param compile_options: 额外的编译选项
    :return: 成功编译返回 True，否则返回 False
    """
    try:
        with tempfile.NamedTemporaryFile(mode='w', suffix='.c', delete=False) as src_file:   # 创建临时文件
            src_file.write(source)
            src_path = src_file.name

        # 设置确定性编译标志，消除编译结果中的非确定性差异，确保语义等价的程序生成完全相同的二进制文件
        deterministic_flags = (
            " -g0 -fno-ident -Qn "
            "-fno-random-seed "
            "-Wno-builtin-macro-redefined " 
            "-D__DATE__=\"?\" -D__TIME__=\"?\" "
            "-Wl,--build-id=none "
            "-nostartfiles "
            "-O2"
        )

        cmd = f"gcc {deterministic_flags} {compile_options} -o {output_path} {src_path}"   # 执行编译
        
        result = subprocess.run(
            cmd, 
            shell=True,
            stdout=subprocess.PIPE, 
            stderr=subprocess.PIPE,
            text=True
        )
        
        if result.returncode != 0:
            # print(f"Compilation Error: {result.stderr}", file=sys.stderr)
            return False

        # 去除二进制中的非必要段
        subprocess.run(
            ["strip", "-R", ".comment", "-R", ".note", output_path],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL
        )
        return True

    # 确保临时源文件被删除，无论编译成功与否
    finally:
        if 'src_path' in locals() and os.path.exists(src_path):
            os.unlink(src_path)

def binary_files_equal(file1:str, file2:str) -> bool:
    """判断两个二进制文件是否完全相同"""
    def file_hash(filename):
        """计算文件的 SHA-256 哈希值"""
        hasher = hashlib.sha256()
        with open(filename, 'rb') as f:
            while chunk := f.read(4096):
                hasher.update(chunk)
        return hasher.digest()
    
    try:
        return file_hash(file1) == file_hash(file2)
    except FileNotFoundError:
        return False

def tce_equivalent(source1:str, source2:str, compile_options:str = "") -> Tuple[bool, str]:
    """
    TCE 算法的实现，判断两个 C 程序是否语义等价
    :param source1: C 源代码字符串
    :param source2: C 源代码字符串
    :param compile_options: 额外的编译选项
    :return: 等价返回 True，不等价/编译错误/异常都返回 False
    """
    try:
        # 创建临时目录
        with tempfile.TemporaryDirectory() as tmpdir:
            bin1 = os.path.join(tmpdir, "out1")
            bin2 = os.path.join(tmpdir, "out2")

            # 编译两个程序
            comp1 = compile_source(source1, bin1, compile_options)
            comp2 = compile_source(source2, bin2, compile_options)
            
            if not comp1 or not comp2:
                gc.collect()
                return False, "Compilation error occurred."

            # 比较二进制文件
            if binary_files_equal(bin1, bin2):
                gc.collect()
                return True, "Binary files are equal."
            else:
                size1 = os.path.getsize(bin1) if os.path.exists(bin1) else 0
                size2 = os.path.getsize(bin2) if os.path.exists(bin2) else 0
                gc.collect()
                return False, f"Binary files are not equal."

    except Exception as e:
        gc.collect()
        return False, f"Unknown exception: {str(e)}"


if __name__ == "__main__":
    base_code = """
    #include <stdio.h>
    int main() {
        printf("Hello, World!\\n");
        return 0;
    }
    """
    
    commented_code = """
    #include <stdio.h>
    int main() {
        // something
        printf("Hello, World!\\n");
        return 0;
    }
    """
    
    spaced_code = """
    #include <stdio.h>
    int   main(  )  {
        printf( "Hello, World!\\n" ) ;
        return 0;
    }
    """
    
    macro_code = """
    #include <stdio.h>
    #define MSG "Hello, World!\\n"
    int main() {
        printf(MSG);
        return 0;
    }
    """

    var_code = """
    #include <stdio.h>
    int main() {
        char* msg = "Hello, World!\\n";
        printf(msg);
        return 0;
    }
    """
    
    different_code = """
    #include <stdio.h>
    int main() {
        printf("Different Output!\\n");
        return 0;
    }
    """
    
    tests = [
        ("base vs commented", base_code, commented_code, True),   # 注释不影响语义
        ("base vs spaced", base_code, spaced_code, True),   # 空格不影响语义
        ("base vs macro", base_code, macro_code, True),   # 宏展开后相同
        ("base vs var", base_code, var_code, True),   # 语义等价（输出相同）
        ("base vs different", base_code, different_code, False),   # 语义不同
    ]
    
    # 测试
    for name, code1, code2, expected in tests:
        equiv, msg = tce_equivalent(code1, code2)
        result = "通过" if equiv == expected else "失败"
        print(f"[{result}] {name}: {msg}")