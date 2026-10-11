import argparse
import json

from algo import instrument_spec_into_code


def restore_source_from_json(filepath: str) -> str:
    with open(filepath, "r", encoding="utf-8") as fp:
        dpdc_dict = json.load(fp)
    key_list = sorted(dpdc_dict.keys(), key=lambda key: dpdc_dict[key]["begin"])
    result = ""
    for key in key_list:
        tmp_spec_dict = {}
        for index, entry in dpdc_dict[key]["spec"].items():
            try:
                tmp_spec_dict[int(index)] = entry
            except Exception:
                continue
        result += instrument_spec_into_code(dpdc_dict[key]["content"], tmp_spec_dict).strip() + "\n\n"
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--file", required=True)
    parser.add_argument("--out", help="Write the restored C+ACSL source to this file instead of stdout.")
    args = parser.parse_args()
    restored = restore_source_from_json(args.file)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as fp:
            fp.write(restored)
    else:
        print(restored, end="")


if __name__ == "__main__":
    main()
