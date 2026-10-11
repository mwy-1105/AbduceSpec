"""
    @File: main.py
    @Author: Wenyi Mao
    @Date: <Jun 1, 2026>
    @Description: SpecSyn 主入口文件
    @Function: 解析命令行参数、设置运行环境、调用核心算法、保存输出结果
    @Version: 1.0
"""
import argparse
import os
import json
import settings

from algo import algo_impl


def main():
    # 命令行参数解析
    parser = argparse.ArgumentParser()
    parser.add_argument("--file", type=str)   # 解析命令行参数，获取要分析的 C 文件路径
    args = parser.parse_args()
    code_path = args.file

    # 创建输出目录
    os.makedirs(os.path.join(os.path.dirname(__file__), "./logs"), exist_ok=True)
    os.makedirs(os.path.join(os.path.dirname(__file__), "./output"), exist_ok=True)

    # 配置全局设置
    settings.module_name = os.path.basename(code_path).split('.')[0]
    settings.input_file_path = os.path.abspath(os.path.realpath(code_path))
    settings.output_file_path = os.path.join(os.path.dirname(__file__),
                                             "./output/{name}.json".format(name=settings.module_name))
    # 处理输出文件冲突
    tmp_output_path = settings.output_file_path

    index = 1
    while os.path.exists(tmp_output_path):
        index = index + 1
        tmp_output_path = settings.output_file_path + " ({num})".format(num=str(index))   # 若输出文件存在，自动添加序号避免覆盖
    settings.output_file_path = tmp_output_path

    dpdc_dict = algo_impl(code_path)   # 调用核心算法

    # 保存到JSON文件并输出结果
    with open(settings.output_file_path, "w") as fp:
        fp.write(json.dumps(dpdc_dict, indent=4))   # 使用 4 个空格缩进，提高可读性
    print(json.dumps(dpdc_dict, indent=4))


if __name__ == "__main__":
    main()