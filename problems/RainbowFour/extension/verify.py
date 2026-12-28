"""Rebuild the extension results with Lean 4.36.0 and the original RainbowFour modules."""
from pathlib import Path
from hashlib import sha256
import argparse
import os
import re
import runpy
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
OUT=ROOT/".build"/"extension"
MODULES=["Lift","Radii","Extend","Three","Sharp","Capacity"]
DIAMETER=ROOT.parents[1]/"交付"/"双层构造"


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dev",nargs="+",help="compile only the named modules, without writing the log")
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    if args.dev and args.record:
        p.error("An incomplete run cannot replace the log.")
    verify=runpy.run_path(str(ROOT/"tools/verify.py"))
    cmd,env=verify["environment"](not args.dev)
    if not (verify["OUT"]/"RainbowFour"/"Star.olean").is_file():
        raise RuntimeError("Run tools/verify.py in RainbowFour first.")
    OUT.mkdir(parents=True,exist_ok=True)
    if not args.dev:
        subprocess.run([sys.executable,"-B","-X","utf8",str(DIAMETER/"build.py")],check=True)
    env["LEAN_PATH"]=os.pathsep.join([str(OUT),str(DIAMETER.parent/".build/diameter"),env["LEAN_PATH"]])
    notes=["RainbowFour. Extension and persistence of private-colour witnesses.",
           "Lean "+verify["LEAN_REV"],"Mathlib "+verify["MATHLIB_REV"]]
    audit=[]
    if not args.dev and {x.stem for x in HERE.glob("*.lean")}!=set(MODULES):
        raise RuntimeError("Incomplete module list")
    for name in args.dev or MODULES:
        file=HERE/(name+".lean")
        text=file.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b",text):
            raise RuntimeError("Unverified declaration in "+file.name)
        audit+=re.findall(r"(?m)^#print axioms (\S+)$",text)
        notes.append(file.name+"  sha256 "+sha256(file.read_bytes()).hexdigest())
        command=[*cmd,"-DwarningAsError=true","-o",str(OUT/(name+".olean")),file.name]
        proc=subprocess.run(command,cwd=HERE,env=env,text=True,encoding="utf-8",
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.stdout.strip():
            print(proc.stdout.strip(),flush=True)
            notes+=proc.stdout.strip().splitlines()
        if proc.returncode:
            raise SystemExit(proc.returncode)
    if args.dev:
        return
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)","\n".join(notes))
    if not audit or len(set(audit))!=len(audit) or sorted(audit)!=sorted(x for x,_ in reports):
        raise RuntimeError("Incomplete audit")
    for name,axioms in reports:
        if set(axioms.replace(","," ").split())-{"Classical.choice","propext","Quot.sound"}:
            raise RuntimeError("Extra axiom in "+name)
    notes.append(f"PASS. Recompiled {len(MODULES)} modules and audited {len(audit)} declarations.")
    result="\n".join(notes)+"\n"
    log=HERE/"verification.txt"
    if args.record:
        log.write_text(result,encoding="utf-8")
    elif log.exists() and log.read_text(encoding="utf-8")!=result:
        raise RuntimeError("The stored log differs")
    print(notes[-1],flush=True)


if __name__=="__main__":
    main()
