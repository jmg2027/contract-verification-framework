"""검증된 데이터 필드를 고정 Lean 구문으로 직렬화한다. 정책 탐색과 독립이다."""
from itertools import product

def lean(c):
    def labels(field):
        return "\n".join(f"  | (w,_,.q{i}) => if w then {c[field][8+i]} else {c[field][i]}" for i in range(8))
    def bits(xs):
        return '['+', '.join('('+','.join('true' if b else 'false' for b in row)+')' for row in xs)+']'
    def batch(w,d):
        return '['+', '.join(f"({w},{d},.q{i})" for i in range(8))+']'
    inv = ' ++\n  '.join(batch(w,d) for w,d in product(('false','true'),repeat=2))
    steps = "\n".join(f"  | .q{i} => if x then .q{b} else .q{a}" for i,(a,b) in enumerate(c['update']))
    actions = ['low','high','any']
    read = "\n".join(f"  | .q{i} => .{actions[r]}" for i,r in enumerate(c['read']))
    return f'''import T4System

-- t4build.py가 생성한 후보 데이터다. 이 파일에는 증명과 검사기 코드를 넣지 않는다.
set_option autoImplicit false
namespace T4.Filter

def upd (x : Bool) : Q → Q
{steps}

def read : Q → R
{read}

def policy : Policy Memory Observation Action where
  init := (false,.q7)
  update := fun m o => (o.1,upd o.2 m.2)
  output := fun m => (m.1,read m.2)

def H : State → Nat
{labels('H')}

def J : State → Nat
{labels('J')}

def states : List State :=
  {inv}

def graph := close (env {c["scale"]//4}) policy

def certificate : Cert State Event where
  inv := states
  low := {c["mean"]}
  high := {c["mean"]}
  hLo := H
  hHi := H
  worstLo := {c["worst"]}
  worstHi := {c["worst"]}
  bias := J
  bound := {max(c["H"]+c["J"])}
  lead := {bits(c["lead"])}
  cycle := {bits(c["cycle"])}

end T4.Filter
'''
