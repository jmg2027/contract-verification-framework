"""RollingMemory v2. Python 표준 라이브러리와 로컬 Lean만 사용한다."""
import argparse
import csv
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.dont_write_bytecode = True
from modules import ROOT, MODULES, declarations
from mutations import negative

def invoke(cmd, cwd, env=None, data=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, input=data, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=600)
    if p.returncode:
        raise RuntimeError(f"{cmd} exited {p.returncode}\n{p.stdout}")
    return p.stdout

def python(filename, *args, data=None):
    return invoke([sys.executable, "-B", str(ROOT/filename), *args], ROOT, data=data)

def build(lean, expected, opts, modules, names):
    log=[]
    with tempfile.TemporaryDirectory(prefix="rolling-") as temp:
        d=Path(temp)
        env=dict(os.environ, LEAN_PATH=temp)
        def run(*args):
            return invoke([lean,"-DwarningAsError=true",*args],d,env)
        v=invoke([lean,"--version"],d,env).strip()
        if expected and ("version "+expected+",") not in v:
            raise ValueError(f"Expected Lean {expected}, got {v}")
        log.append(v)
        for m in modules:
            name=m+".lean"
            shutil.copyfile(ROOT/name,d/name)
            msg=run("-o",m+".olean",name)
            if msg.strip():
                raise ValueError(name+" unexpected output\n"+msg)
        log.append(f"Clean modules {len(modules)}. Warnings 0.")
        audit="".join(f"import {m}\n" for m in modules)+"".join(f"#print axioms {t}\n" for t in names)
        (d/"Audit.lean").write_text(audit,encoding="utf-8")
        actual=run("Audit.lean").splitlines()
        expected_lines=[f"'{n}' does not depend on any axioms" for n in names]
        if sorted(actual)!=sorted(expected_lines):
            raise ValueError("Axiom audit failed\n"+"\n".join(sorted(set(actual)^set(expected_lines))))
        log.extend(actual)
        log.append(f"Public theorems {len(names)}. Axiom dependencies 0.")
        if not opts.track4_only:
            for m,script,args in [("Data","crosscheck.py",[]),("Bits","bitcheck.py",[]),
                                  ("StreamRows","streamcheck.py",["--lean"])]:
                src=m+".lean"
                shutil.copyfile(ROOT/src,d/src)
                log.append(python(script,*args,data=run(src)).strip())
        if not opts.no_negative:
            log.extend(negative(lean,d,opts.track4_only))
        log.append("PASS")
        return "\n".join(log)+"\n"

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("lean", nargs="?",help="Lean executable, default lean on PATH")
    group.add_argument("--both",action="store_true",help="Use two local toolchains, or LEAN_416 and LEAN_433")
    parser.add_argument("--track4-only",action="store_true",help="Check one fixed certificate without any search")
    parser.add_argument("--no-negative",action="store_true",help="Omit isolated mutation tests")
    parser.add_argument("--logs", type=Path,help="Save full #print axioms output in this directory")
    opts=parser.parse_args()
    plan=[(str(os.environ.get(key,Path.home()/(".elan/toolchains/leanprover--lean4---v"+v+"/bin/lean"))),v)
          for key,v in (("LEAN_416","4.16.0"),("LEAN_433","4.33.1"))] if opts.both else [(opts.lean or "lean",None)]
    for i,(exe,v) in enumerate(plan):
        path=shutil.which(exe)
        if not path:
            raise FileNotFoundError(exe)
        plan[i]=(os.path.abspath(path),v)
    if opts.logs:
        opts.logs.mkdir(parents=True,exist_ok=True)
    modules=[m for m in MODULES if not opts.track4_only or MODULES[m]=="T4"]
    rows=list(declarations(modules))
    names=[n for _,_,n in rows]
    if not names or len(set(names))!=len(names):
        raise ValueError("Empty or duplicate public declarations")
    with (ROOT/"theorem_index.csv").open(encoding="utf-8") as f:
        idx=[tuple(row) for row in list(csv.reader(f))[1:] if not opts.track4_only or row[0]=="T4"]
    if idx!=rows or (not opts.track4_only and (ROOT/"theorems.txt").read_text(encoding="utf-8").splitlines()!=names):
        raise ValueError("Public declarations disagree with manifest")
    scripts=["t4verify.py"] if opts.track4_only else ["synthesize.py","t1check.py","t2check.py","t3measure.py","t4verify.py","t4build.py"]
    with ThreadPoolExecutor(max_workers=len(plan)) as pool:
        jobs=[pool.submit(build,exe,v,opts,modules,names) for exe,v in plan]
        checks=""
        for script in scripts:
            text=python(script)
            checks+=text
            print(text,end="",flush=True)
        if opts.logs:
            (opts.logs/"tables.log").write_text(checks,encoding="utf-8")
        for (_,v),job in zip(plan,jobs):
            log=job.result()
            if opts.logs:
                (opts.logs/((v or "local")+".log")).write_text(log,encoding="utf-8")
            for line in log.splitlines():
                if "does not depend on any axioms" not in line:
                    print(line,flush=True)

if __name__=="__main__":
    main()
