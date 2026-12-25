"""
    @File: api.py
    @Author: Wenyi Mao
    @Date: <Jun 2, 2026>
    @Description: LLM 调用模块
    @Function: 调用不同的 LLM
    @Version: 1.0
"""
import os
import settings

from openai import OpenAI, AzureOpenAI
from ollama import Client, chat
from utils import read_file_as_str, my_logging_context


api_key = os.environ.get("OPENAI_API_KEY")
base_url = os.environ.get("OPENAI_API_BASE")

def gpt_request_wrapper(messages:list, temperature:float=0.7):
    my_logging_context(messages, True)
    working_dir = os.path.realpath(os.path.dirname(__file__))

    # api_key_file_path = os.path.join(working_dir, "./keyfile")
    # api_key = read_file_as_str(api_key_file_path)

    # client = AzureOpenAI(
    #     azure_endpoint = "https://mygavin.openai.azure.com/", 
    #     api_key = api_key,
    #     api_version="2024-02-01"
    # )

    """
    client = OpenAI(
        api_key=api_key,
        base_url=base_url,
    )
    try:
        completion = client.chat.completions.create(
            model="gpt-5",
            messages=messages,
            # temperature=temperature
        )
        res = {'role':completion.choices[0].message.role, 'content':completion.choices[0].message.content}
    except Exception as e:
        print(f"API调用失败: {e}")
        res = {'role': 'assistant', 'content': ''}
    """

    """
    client = OpenAI(
        api_key="sk-50efb1f27eb1b07c46192c8e72f418e77db918a78ca1ec0affa13ef3d7b0afc0",
        base_url="https://api.gettoken.dev/v1"
    )
    try:
        completion = client.chat.completions.create(
            model="gpt-5.6-sol",
            messages=messages,
            temperature=temperature
        )
        res = {'role':completion.choices[0].message.role, 'content':completion.choices[0].message.content}
    except Exception as e:
        print(f"API调用失败: {e}")
        res = {'role': 'assistant', 'content': ''}
    """

    """
    client = OpenAI(
        base_url="https://integrate.api.nvidia.com/v1",
        api_key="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",
    )
    try:
        completion = client.chat.completions.create(
            # model="z-ai/glm-5.2",
            model="meta/llama-3.3-70b-instruct",
            # model="nvidia/nemotron-3-super-120b-a12b",
            # model="google/gemma-4-31b-it",
            messages=messages,
            temperature=temperature
        )
        res = {'role': completion.choices[0].message.role, 'content': completion.choices[0].message.content}
    except Exception as e:
        print(f"API调用失败: {e}")
        res = {'role': 'assistant', 'content': ''}
    """


    client = Client(
        host='https://ollama.com',
        # headers={'Authorization': 'Bearer ' + os.environ.get('OLLAMA_API_KEY')}
        # headers={'Authorization': 'Bearer ' + 'e553a35b6ca343ccb301e6765dff8e4e.luszYBUoYxMgkMqVtSlHr_uD'}
        headers={'Authorization': 'Bearer ' + '9c1f68da81264c24940e085c7ee9f02b.--j26lyDvjJPt2WXmgyuXoJQ'}
    )
    try:
        completion = client.chat(
            # model='gpt-oss:120b',
            # model='nemotron-3-ultra',
            model='gemma4',
            messages=messages,
            stream=False
        )
        # res = completion['message']['content']
        res = {
            "role": completion["message"].get("role", "assistant"),
            "content": completion["message"].get("content", "")
        }
    except Exception as e:
        print(f"API调用失败: {e}")
        res = {"role": "assistant", "content": ""}


    """
    client = OpenAI(
        base_url="https://openrouter.ai/api/v1",
        api_key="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",
    )
    try:
        completion = client.chat.completions.create(
            model="google/gemma-4-31b-it:free",   # 限速
            messages=messages,
        )
        res = {'role': completion.choices[0].message.role, 'content': completion.choices[0].message.content}
    except Exception as e:
        print(f"API调用失败: {e}")
        res = {'role': 'assistant', 'content': ''}
    """


    # client = OpenAI(
    #     api_key="sk-0ea7e92ab3654690b80389bbd753ae24",
    #     base_url="https://api.deepseek.com"
    # )
    # completion = client.chat.completions.create(
    #     model="deepseek-reasoner",
    #     messages=messages,
    #     temperature=temperature
    # )
    # res = {'role':completion.choices[0].message.role, 'content':completion.choices[0].message.content}

    my_logging_context([res], False)
    return res

    # res = {'role':"assistant", 'content':"This is a placeholder for LLM output. ```//@spec```"}
    # my_logging_context([res], False)
    # return res