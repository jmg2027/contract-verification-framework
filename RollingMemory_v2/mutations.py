"""원본을 건드리지 않고, 정상 빌드가 성공한 뒤 증명 의무의 실패 위치까지 검사한다."""
import os
import re
import subprocess
import tempfile
from pathlib import Path
from modules import ROOT

# 위치는 표적 정리의 시작 행에서 다음 선언 직전까지로 제한한다.
CASES = [
 ("T1-memory","T1Mealy","fun _ _ x => x, fun q d _ =>","fun _ _ _ => false, fun q d _ =>","T1Mealy","remember_route"),
 ("T1-mean","T1Coins","(graph 6 3) 23 33","(graph 6 3) 22 33","T1Coins","improves_both"),
 ("T2-update","T2Rates","def robust : Update := fun _ x => x","def robust : Update := fun _ _ => false","T2Rates","robust_cert"),
 ("T3-hits","T3Example","hits trials weight previous parity Bool.not = 8","hits trials weight previous parity Bool.not = 9","T3Example","parity_point"),
 ("T4-bias","T4Candidate","19086733664915","19086733664916","T4Result","passed"),
 ("T4-cycle","T4Candidate","cycle := [(false,false,true), (false,true,true)]","cycle := [(false,false,true)]","T4Result","passed"),
 ("T4-act","T4Candidate","(m.1,read m.2)","(!m.1,read m.2)","T4Result","passed"),
 ("NLC-halt","NLCPolicy","if q.exec && q.fail then .haltContradiction","if q.exec && q.fail then .waitPending","NLCPolicy","append_aligned")
]
def negative(lean, base, only4=False):
    report = []
    for tag, mod, a, b, target, thm in CASES:
        if only4 and not tag.startswith("T4-"):
            continue
        with tempfile.TemporaryDirectory() as tmp:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp,str(base)]))
            for m in ([mod,target] if target != mod else [mod]):
                name = m + ".lean"
                text = (ROOT/name).read_text(encoding="utf-8")
                if m == mod:
                    if text.count(a)!=1:
                        raise ValueError(tag+" needs one injection point")
                    text = text.replace(a,b)
                (Path(tmp)/name).write_text(text, encoding="utf-8")
                r = subprocess.run([lean,"-DwarningAsError=true","-o",m+".olean",name],
                    env=env,cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180)
                if m != target:
                    if r.returncode or r.stdout.strip():
                        raise ValueError(tag+" input failed before proof\n"+r.stdout[:1600])
                    continue
                lines=text.splitlines()
                start=next(i for i,l in enumerate(lines,1) if re.match(r'^(?:private )?theorem '+thm+r'\b',l))
                stop=next((i for i,l in enumerate(lines,1) if i>start and re.match(
                    r'^(?:private )?(?:def |abbrev |theorem |structure |end )',l)),len(lines)+1)
                hits=[int(x) for x in re.findall(r'^'+re.escape(name)+r':(\d+):\d+: error',r.stdout,re.M)]
                if (r.returncode!=1 or not any(start<=i<stop for i in hits) or
                    re.search(r'(?i)timeout|heartbeats|out of memory|unknown module|stack overflow|unknown identifier|unexpected token',r.stdout)):
                    raise ValueError(f"{tag} did not fail at {thm} ({start}..{stop-1})\n"+r.stdout[:2200])
                report.append(f"REJECT {tag} {name}:{next(i for i in hits if start<=i<stop)} {thm}")
    return report
