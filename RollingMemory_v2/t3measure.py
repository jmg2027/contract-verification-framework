"""한 비트 실험. 유리수 적중률은 정확하게, 로그는 두 공식으로 계산해 비교한다."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import log2, isclose
import argparse
import io
import csv

ROOT = Path(__file__).resolve().parent
B = (0, 1)


def law(weights):
    n = sum(weights.values())
    return {k: F(w,n) for k,w in weights.items() if w > 0}


def marginal(p, f):
    out = defaultdict(F)
    for a,w in p.items():
        out[f(a)] += w
    return dict(out)


def entropy(prob):
    return -sum(float(v)*log2(float(v)) for v in prob.values()) + 0.0


def mi(p, f, g):
    pf = marginal(p,f)
    pg = marginal(p,g)
    joint = marginal(p,lambda s:(f(s),g(s)))
    direct = sum(float(v)*log2(float(v/(pf[x]*pg[y]))) for (x,y),v in joint.items())
    chain = entropy(pf)+entropy(pg)-entropy(joint)
    assert isclose(direct,chain,abs_tol=1e-12)
    return direct


def hit(p, target, z):
    both = marginal(p,lambda a:(z(a),target(a)))
    return sum(max(v for (c,_),v in both.items() if c == m) for m in marginal(p,z))


def old(a): return a[1]
def new(a): return a[2]
def prior(a): return a[0]
def parity(q,x): return (1-q)*x
def overwrite(q,x): return x
def keep(q,x): return q


stationary = law({(q,y,x):w for q,y,w in [(0,0,3),(0,1,1),(1,1,2)] for x in B})
uniform = law({(y,y,x):1 for y,x in product(B,repeat=2)})
correlated = law({(y,y,y):1 for y in B})
rare = law({(y,y,x):1 if y else 999999 for y,x in product(B,repeat=2)})
absent = law({(0,0,x):1 for x in B})
examples = [
    ('stationary','parity',stationary,parity,2),
    ('stationary','overwrite',stationary,overwrite,2),
    ('stationary','hold',stationary,keep,2),
    ('stationary','constant',stationary,lambda q,x:0,1),
    ('uniform','hold',uniform,keep,2),
    ('uniform','overwrite',uniform,overwrite,2),
    ('uniform','pair',uniform,lambda q,x:2*q+x,4),
    ('correlated','overwrite',correlated,overwrite,2),
    ('rare_1e-6','required',rare,keep,2),
    ('nominally_absent','required',absent,keep,2)
]


def independent_check():
    p = stationary
    assert marginal(p,lambda a:(prior(a),old(a))) == marginal(p,lambda a:(parity(prior(a),new(a)),new(a)))
    assert set(marginal(p,lambda a:(old(a),new(a))).values()) == {F(1,4)}
    for tab in product(B,repeat=4):
        def z(a): return tab[2*prior(a)+new(a)]
        exact = []
        for target in [old,new]:
            best = max(sum(w for a,w in p.items() if target(a)==d[z(a)])
                       for d in product(B,repeat=2))
            assert best == hit(p,target,z)
            exact.append(best)
        assert sum(exact) <= F(3,2)
        if tab == (0,1,0,0):
            assert exact == [F(2,3),F(5,6)]
        # 역함수가 존재하는 갱신은 새 입력과 무관해야 한다.
        if any(all(d[tab[2*q+x]]==q for q,x in product(B,repeat=2)) for d in product(B,repeat=2)):
            assert tab[0]==tab[1] and tab[2]==tab[3]


def table():
    buf = io.StringIO()
    out = csv.writer(buf,lineterminator='\n')
    out.writerow(['law','rule','codes','visited','preserve','write','sum','top_k_bound','max_atom_bound',
                  'H_code_bits','I_history_code','I_previous_code','I_fresh_code','I_before_code','I_pair_code'])
    for name,rule,p,u,slots in examples:
        def z(a): return u(prior(a),new(a))
        py = marginal(p,z)
        atoms = marginal(p,lambda a:(old(a),new(a)))
        h1,h2 = hit(p,old,z),hit(p,new,z)
        top = 1+sum(sorted(atoms.values(),reverse=True)[:slots])
        bound = 1+slots*max(atoms.values())
        assert len(py) <= slots and h1+h2 <= top <= bound
        info = [entropy(py),mi(p,lambda a:a,z),mi(p,old,z),mi(p,new,z),mi(p,prior,z),
                mi(p,lambda a:(old(a),new(a)),z)]
        assert isclose(info[0],info[1],abs_tol=1e-12)
        out.writerow([name,rule,slots,len(py),h1,h2,h1+h2,top,bound]+[f'{i:.12f}' for i in info])
    return buf.getvalue()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    independent_check()
    path = ROOT / 'track3.csv'
    data = table().encode()
    if args.write:
        path.write_bytes(data)
    if path.read_bytes() != data:
        raise SystemExit('Track 3 csv mismatch')
    print('Track 3: 16 binary updates, exact Bayes hits, Shannon cross-check, 10 rows')
