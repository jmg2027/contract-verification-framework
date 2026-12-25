"""정확한 유리수로 출력 혼합과 비트별 표, 접합 가정 표를 독립 대조한다."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import csv
import sys
sys.dont_write_bytecode=True
from streamcheck import nominal, reachable, cycles, check, TARGET

ROOT = Path(__file__).resolve().parent

def costs(bag):
    # 순서대로 범용, q'=0일 때 전용 1, 항상 전용 0
    def price(q,prev,x):
        p = x and not q
        cost = [3,1 if (not p)==prev else 5,1 if prev==0 else 5]
        return ((int(p),x), F(sum(a*b for a,b in zip(bag,cost)),sum(bag)))
    graph = {(q,z):[price(q,z,x) for x in range(2)] for q,z in product(range(2),repeat=2)}
    reach = {s:reachable(graph,s) for s in graph}
    avg = nominal(graph, reach)
    peaks = {s:max(cycles(graph,s,s,{s},0),default=F(0)) for s in graph}
    pairs = {(avg[s],max(peaks[v] for v in reach[s])) for s in graph}
    check(len(pairs)==1,"start-dependent rates")
    return pairs.pop()

def read(name):
    with (ROOT/name).open(encoding="utf-8") as f:
        return list(csv.reader(f))[1:]

def main():
    spec=[("general",(1,0,0),F(3),F(3)),("two_thirds",(0,2,1),F(23,9),F(11,3)),
          ("three_quarters",(0,3,1),F(5,2),F(4)),("eager",(0,1,0),F(7,3),F(5))]
    rows = []
    for label,bag,m,w in spec:
        check(costs(bag)==(m,w),label)
        rows.append(list(map(str,(label,*bag,m,w,(4*m+w)/5))))
    check(rows==read("track1_random.csv"),"track1_random.csv")
    check([24*m+w*w for m,w in TARGET.values()]==[81,80,81],"penalty")
    grid=[]
    for mode in ["Moore","Mealy"]:
        for b in range(4):
            if mode=="Moore" and not b:
                grid.append([mode,"0","no"]+[""]*6)
                continue
            if mode=="Moore" and b==2:
                pairs=list(TARGET.values())
            else:
                val=3 if (b==1 if mode=="Moore" else b==0) else 1
                pairs=[(val,val)]
            m,w=[min(row) for row in zip(*pairs)]
            obj=[min((1-a)*x+a*y for x,y in pairs) for a in (F(1,5),F(1,4),F(2,5))]
            grid.append(list(map(str,[mode,str(b) if b!=3 else "3+","yes",m,w,"yes" if (m,w) in pairs else "no",*obj])))
    check(grid==read("track1_mealy.csv"),"track1_mealy.csv")
    profiles=[list(map(str,(*bits,int(all(bits))))) for bits in product((0,1),repeat=4)]
    check(profiles==read("nlc.csv"),"nlc.csv")
    print("Track 1: 8 timing rows, 4 output distributions and nonlinear scores. NLC: 16 profiles.")
if __name__=="__main__":
    main()
