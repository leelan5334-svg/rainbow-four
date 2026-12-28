"""Compile the independent statement and the equivalences with the solution."""
from pathlib import Path
import argparse
import os
import re
import runpy
import subprocess
from hashlib import sha256

HERE = Path(__file__).resolve().parent
OUT = HERE.parent/".build"/"question"
PROJECT = HERE.parents[1]/"problems"/"RainbowFour"


def setup():
    verify = runpy.run_path(str(PROJECT/"tools/verify.py"))
    cmd,env = verify["environment"]()
    if not (verify["OUT"]/"RainbowFour.olean").is_file():
        raise RuntimeError("Rebuild RainbowFour with tools/verify.py first.")
    OUT.mkdir(parents=True,exist_ok=True)
    return cmd,env


def build(files):
    cmd,env = setup()
    log = ["Lean 4.36.0. Rebuilt RainbowFour required for Answer and Inspect only."]
    todo = []
    for name in files:
        print("Checking",name,flush=True)
        path = HERE/(name+".lean")
        code = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b",code):
            raise RuntimeError(f"Unexpected trust extension in {name}.lean")
        if name=="Question" and any(not mod.startswith("Mathlib.") for mod in
                                    re.findall(r"(?m)^import (\S+)",code)):
            raise RuntimeError("The statement must compile against Mathlib alone.")
        todo += re.findall(r"(?m)^#print axioms (\S+)$",code)
        log.append(f"{name}.lean  sha256 {sha256(path.read_bytes()).hexdigest()}")
        penv = env.copy()
        libs = env["LEAN_PATH"].split(os.pathsep)
        # Do not put the solution directory on the search path for Question.lean.
        if name=="Question":
            penv["LEAN_PATH"] = os.pathsep.join(libs[1:])
        else:
            penv["LEAN_PATH"] = os.pathsep.join([str(OUT),*libs])
        args = [*cmd,"-DwarningAsError=true","-o",str(OUT/(name+".olean")),name+".lean"]
        ret = subprocess.run(args,cwd=HERE,env=penv,text=True,encoding="utf-8",
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if ret.stdout.strip():
            print(ret.stdout.strip(),flush=True)
        if ret.returncode:
            raise SystemExit(ret.returncode)
        log.extend(ret.stdout.strip().splitlines())
    found = re.findall(r"'(Question\.[^']+)' depends on axioms: \[([^\]]*)\]","\n".join(log))
    if len(todo)!=13 or len(set(todo))!=13 or sorted(todo)!=sorted(n for n,_ in found):
        raise RuntimeError("Incomplete audit of the independent statement and its equivalences.")
    for name,axioms in found:
        if set(axioms.replace(","," ").split())-{"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError(f"Unexpected axiom in {name}")
    if "Question.answered" not in todo:
        raise RuntimeError("Missing solution statement")
    log.append("PASS. Question.lean compiled without the solution directory on LEAN_PATH.")
    log.append("PASS. Independently stated problem linked to the proved results. Audited 13 declarations.")
    return "\n".join(log)+"\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    text = build(["Question","Answer","Inspect"])
    record = HERE/"核对记录.txt"
    if args.record:
        record.write_text(text,encoding="utf-8")
    elif record.is_file() and text!=record.read_text(encoding="utf-8"):
        raise RuntimeError("Rebuild differs from the stored record.")
    print(text.splitlines()[-1])


if __name__=="__main__":
    main()
