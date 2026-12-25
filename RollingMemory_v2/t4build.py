"""증명서 후보 생성기. Python 표준 라이브러리만 사용하며 검증 권한은 Lean에 있다."""
import argparse
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
import csv, io, json
from t4render import lean

ROOT = Path(__file__).resolve().parent
STATES = list(product(range(2), range(8)))  # d는 현재 요청에만 쓰여 계산 그래프에서 소거된다.
EVENTS = list(product(range(2), repeat=2))  # (x, 전환 여부)
D = 40  # Lean은 두 가지 d를 모두 열거하므로 80이다.
MODES = [(a,b) for a in (1,2,3) for b in (1,2,3) if a == 1 or b == 1] + [(0,0)]


def update(mode, q, x):
    a, b = mode
    if not a:
        return (q*2+x) % 8
    return min(7, q+a) if x else max(0, q-b)


def route(lo, hi, q):
    return 0 if q < lo else 1 if q >= hi else 2


def fee4(w, f, r):
    # 일반 경로 2.5, 일치 1, 불일치 5, 저부하→고부하 전환 시 3 가산
    return (10 if r == 2 else 4 if r == w else 20) + 12*(w == 0 and f)


def rows(mode):
    out = []
    for w, q in STATES:
        es = []
        for x, f in EVENTS:
            u = update(mode, q, x)
            t = 8*(w^f)+u
            prob = (3 if x == w else 1) * ((1+w) if f else (9-w))
            es.append((t,prob,x,f))
        assert sum(e[1] for e in es) == D
        out.append(es)
    return out


def solve(a, b):
    # 유리수 가우스-조르당 소거
    n = len(a)
    t = [list(map(F, row+[v])) for row,v in zip(a,b)]
    for i in range(n):
        j = next(j for j in range(i,n) if t[j][i])
        t[i], t[j] = t[j], t[i]
        p = t[i][i]
        t[i] = [x/p for x in t[i]]
        for j in range(n):
            if j != i and t[j][i]:
                p = t[j][i]
                t[j] = [x-p*y for x,y in zip(t[j],t[i])]
    return [row[n] for row in t]


def flow(rs):
    a = [[int(i==j)*D for j in range(16)] for i in range(16)]
    for i,es in enumerate(rs):
        for j,p,_,_ in es:
            a[i][j] -= p
    # π(I−P) = 0, Σπ=1
    pi = solve(list(map(list, zip(*a)))[:-1]+[[1]*16], [0]*15+[1])
    assert min(pi) > 0 and all(sum(pi[i]*a[i][j] for i in range(16)) == 0 for j in range(16))
    return a, pi


def costed(rs, lo, hi):
    return [[(t,p,fee4(i//8,f,route(lo,hi,t%8)),x,f) for t,p,x,f in es]
            for i,es in enumerate(rs)]


def expected(edges):
    return [sum(p*c for _,p,c,_,_ in es) for es in edges]


def karp(edges):
    # 4배 단위 최대 평균 사이클 후보
    n = len(edges)
    rev = [[] for _ in edges]
    for i,es in enumerate(edges):
        for j,_,c,_,_ in es:
            rev[j].append((i,c))
    dp = [[0]*n]
    for _ in range(n):
        dp.append([max(dp[-1][i]+c for i,c in ls) for ls in rev])
    return max(min(F(dp[n][j]-dp[k][j],n-k) for k in range(n)) for j in range(n))


def search():
    data = []
    for mode in MODES:
        rs = rows(mode)
        _, pi = flow(rs)
        for lo in range(9):
            for hi in range(lo,9):
                es = costed(rs,lo,hi)
                mu = sum(p*c for p,c in zip(pi,expected(es)))/(D*4)
                worst = karp(es)/4
                data.append(((4*mu+worst)/5,mu,worst,mode,lo,hi))
    return sorted(data)


def potentials(best):
    _,mu,worst,mode,lo,hi = best
    rs = rows(mode)
    es = costed(rs,lo,hi)
    a,_ = flow(rs)
    # D·(I−P)H = D·(E[C]−µ), H(0)=0
    h = solve(a[:-1]+[[1]+[0]*15],
              [F(v,4)-D*mu for v in expected(es)[:-1]]+[0])
    h = [v-min(h) for v in h]
    j = [F(0)]*16
    for _ in range(15):
        j = [max([j[i]]+[F(c,4)-worst+j[t] for t,_,c,_,_ in row]) for i,row in enumerate(es)]
    for i,row in enumerate(es):
        assert D*(mu+h[i]) == sum(p*(F(c,4)+h[t]) for t,p,c,_,_ in row)
        assert all(worst+j[i] >= F(c,4)+j[t] for t,_,c,_,_ in row)

    def reachable(start,tight):
        paths, queue = {start:[]}, deque([start])
        while queue:
            i = queue.popleft()
            for t,_,c,x,f in es[i]:
                if tight and worst+j[i] != F(c,4)+j[t]:
                    continue
                path = paths[i]+[(0,x,f)]
                if tight and t==start:
                    return path
                if t not in paths:
                    paths[t] = path
                    queue.append(t)
        return None if tight else paths

    initial = reachable(7,False)
    lead,loop = min(((path,k) for i,path in initial.items()
                    for k in [reachable(i,True)] if k), key=lambda pair:len(pair[0])+len(pair[1]))
    scale = 4
    for x in h+j+[mu,worst]:
        scale = scale*x.denominator//gcd(scale,x.denominator)
    def integer(x):
        v = x * scale
        assert int(v) == v
        return int(v)
    return dict(scale=scale,mean=integer(mu),worst=integer(worst),
                H=list(map(integer,h)),J=list(map(integer,j)),lead=lead,cycle=loop,
                update=[[update(mode,q,x) for x in (0,1)] for q in range(8)],
                read=[route(lo,hi,q) for q in range(8)],mode=mode,thresholds=(lo,hi),
                denominator=2*D)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true',help='명시적으로 후보 데이터를 재생성한다.')
    options = parser.parse_args()
    records = search()
    c = potentials(records[0])
    table = io.StringIO()
    writer = csv.writer(table,lineterminator='\n')
    writer.writerow(['rank','policy','lo','hi','nominal','adversarial','mix20','nominal_dec','adversarial_dec','mix20_dec'])
    for rank,(mix,mu,w,mode,lo,hi) in enumerate(records,1):
        name = ('shift' if mode==(0,0) else f'up{mode[0]}_down{mode[1]}')
        writer.writerow([rank,name,lo,hi,mu,w,mix]+[f'{float(x):.9f}' for x in (mu,w,mix)])
    for name,content in [('T4Candidate.lean',lean(c)),('t4candidate.json',json.dumps(c,indent=2)+'\n'),
                         ('track4.csv',table.getvalue())]:
        dest = ROOT / name
        if options.write:
            dest.write_bytes(content.encode())
        elif dest.read_bytes() != content.encode():
            raise SystemExit(f'Track 4 data mismatch: {name}')
    print('Track 4 candidate replay:',len(records),'mean',records[0][1],'worst',records[0][2])


if __name__ == '__main__':
    main()
