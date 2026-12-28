"""Check the two-layer diameter construction after the RainbowFour build."""
from pathlib import Path
from hashlib import sha256
import argparse
import os
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
OUT = HERE.parent/".build/diameter"
BASE = HERE.parents[1]/"problems/RainbowFour"
FILES = ["Diameter"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--record",action="store_true")
    ap.add_argument("--dev",action="store_true")
    args=ap.parse_args()
    verify=runpy.run_path(str(BASE/"tools/verify.py"))
    cmd,env=verify["environment"](not args.dev)
    OUT.mkdir(exist_ok=True,parents=True)
    env["LEAN_PATH"] = str(OUT)+os.pathsep+env["LEAN_PATH"]
    notes,roots = ["Lean 4.36.0. Extended lower bound via a diameter and both layers."],[]
    for stem in FILES:
        file = HERE/(stem+".lean")
        body = file.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b",body):
            raise RuntimeError("Unexpected declaration in "+file.name)
        roots.extend(re.findall(r"(?m)^#print axioms (\S+)$",body))
        notes.append(f"{file.name}  sha256 {sha256(file.read_bytes()).hexdigest()}")
        call=[*cmd,"-DwarningAsError=true","-o",str(OUT/(stem+".olean")),file.name]
        proc=subprocess.run(call,env=env,cwd=HERE,text=True,encoding="utf-8",
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.stdout.strip():
            print(proc.stdout.strip(),flush=True)
            notes.extend(proc.stdout.strip().splitlines())
        if proc.returncode:
            raise SystemExit(proc.returncode)
    if args.dev:
        return
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]","\n".join(notes))
    if len(set(roots))!=len(roots) or sorted(roots)!=sorted(x for x,_ in reports) or "RainbowFour.Diameter.compare" not in roots:
        raise RuntimeError("Missing statements")
    for name,ax in reports:
        if set(ax.replace(","," ").split())-{"Classical.choice","propext","Quot.sound"}:
            raise RuntimeError("Additional axiom in "+name)
    notes.append(f"PASS. Audited {len(roots)} declarations including the two-layer comparison.")
    txt = "\n".join(notes)+"\n"
    log = HERE/"核对记录.txt"
    if args.record:
        log.write_text(txt,encoding="utf-8")
    elif log.is_file() and log.read_text(encoding="utf-8")!=txt:
        raise RuntimeError("Changed verification report")
    print(notes[-1],flush=True)


if __name__=="__main__":
    main()
