"""Build a linked index for the four 31 December families. Python 3.10+, PyYAML.

Usage: python index.py [path-to-local-openai-math-checkout]
This checks source text at a single Git revision. It does not run Lean.
"""
from pathlib import Path
from collections import Counter
from functools import lru_cache
from urllib.request import urlopen
from hashlib import sha256
import argparse
import json
import re
import subprocess

import yaml

REV = "a2bbc6fd79ca59f967fa6599169d1e688ca75185"
BASE = f"https://github.com/openai/math/blob/{REV}/"
GROUPS = (388, 389, 390, 391)


def signature(stub):
    return "".join(re.sub(r"(:=\s*by)\s+sorry\s*$", r"\1", stub).split())


def same(stub, actual):
    target = signature(stub)
    return target.endswith(":=by") and "".join(actual.split()).startswith(target)


def build(read):
    history = read("history.md").split("## December 25")[0]
    papers = re.findall(r"\((preprints/[^()]+?/paper.pdf)\)", history)
    if len(set(papers)) != 55 or len(papers) != 55:
        raise ValueError("Unexpected release list")
    cat = yaml.safe_load(read("lean/formalization.yaml"))
    src = {s["id"].removeprefix("../") for s in cat["sources"]}
    results = cat["status"]["main_results"]
    records, paper_map = [], {}
    for g in GROUPS:
        doc = read(f"lean/docs/{g}.md")
        members = set(re.findall(r"\(\.\./\.\./(preprints/[^()]+?/paper.pdf)\)",doc))
        # Include companion papers missing from the formalization guide.
        if g == 389:
            members = {p for p in papers if "/The-arithmetic-tensor-curve-" in p}
        if not members or not members.issubset(papers):
            raise ValueError(g)
        for p in members:
            if p in paper_map:
                raise ValueError("Two families",p)
            paper_map[p] = g
        for line in doc.splitlines():
            if "../ComparatorChallenges/" not in line:
                continue
            ref = re.search(r"\(\.\./ComparatorChallenges/([A-Za-z0-9_/]+\.lean)#L(\d+)(?:-L(\d+))?\)",line)
            if not ref:
                raise ValueError(line)
            short,a,b = ref.groups()
            first,last = int(a),int(b or a)
            challenge = "lean/ComparatorChallenges/"+short
            stub = "\n".join(read(challenge).splitlines()[first-1:last])
            name = re.search(r"theorem\s+([^ \n:(\[]+)",stub)[1]
            result, = [z for z in results if z["declaration"].split(".")[-1]==name]
            path = "lean/"+result["file"]
            actual = read(path)
            decl, = list(re.finditer(r"\b(?:theorem|lemma)\s+(?:[\w']+\.)*"+re.escape(name)+r"\b",actual))
            if not same(stub, actual[decl.start():]):
                raise ValueError(name)
            records.append(dict(family=g, theorem=result["declaration"],
                                target=f"{BASE}{challenge}#L{first}-L{last}",
                                proof=f"{BASE}{path}#L{actual[:decl.start()].count(chr(10))+1}",
                                signature_sha256=sha256(signature(stub).encode()).hexdigest()))
    if set(paper_map)!=set(papers) or len(records)!=39 or len({r['theorem'] for r in records})!=39:
        raise ValueError("Coverage changed")
    return dict(revision=REV, review=cat["review"]["status"],
                manuscripts=[dict(family=paper_map[p],path=p,listed_source=p in src) for p in papers],
                declarations=records)


def write(obj):
    lines=["# 39 target statements and the corresponding source declarations","",
           "This is a text index. Follow the target to read the hypotheses and the proof link to inspect the implementation. See [scope and limitations](README.md).","",
           "| Family | Target | Proof declaration |","|---|---|---|"]
    for e in obj["declarations"]:
        ident=e["theorem"].split(".")[-1]
        lines.append(f"| {e['family']} | [{ident}]({e['target']}) | [source]({e['proof']}) |")
    for f,t in (("links.md","\n".join(lines)), ("links.json",json.dumps(obj,indent=2,ensure_ascii=False))):
        Path(f).write_bytes((t+"\n").encode("utf-8"))
    for k in ("manuscripts","declarations"):
        print(k,Counter(e['family'] for e in obj[k]))
    print("listed sources",Counter(e['family'] for e in obj['manuscripts'] if e['listed_source']))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout",nargs="?",type=Path)
    args=ap.parse_args()

    @lru_cache(maxsize=None)
    def read(rel):
        if args.checkout is None:
            url = f"https://raw.githubusercontent.com/openai/math/{REV}/{rel}"
            with urlopen(url,timeout=45) as source:
                return source.read().decode("utf-8")
        return subprocess.check_output(["git","show",REV+":"+rel],cwd=args.checkout).decode("utf-8")

    if (not same("theorem x : True := by sorry","theorem x : True := by\n trivial")
            or same("theorem x : True := by","theorem x (h : False) : True := by trivial")
            or same("theorem x : True := by","theorem x : False := by contradiction")):
        raise ValueError("Signature control failed")
    write(build(read))
    print("distinct source files read",read.cache_info().currsize)
