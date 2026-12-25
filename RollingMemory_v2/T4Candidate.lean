import T4System

-- t4build.py가 생성한 후보 데이터다. 이 파일에는 증명과 검사기 코드를 넣지 않는다.
set_option autoImplicit false
namespace T4.Filter

def upd (x : Bool) : Q → Q
  | .q0 => if x then .q1 else .q0
  | .q1 => if x then .q2 else .q0
  | .q2 => if x then .q3 else .q0
  | .q3 => if x then .q4 else .q0
  | .q4 => if x then .q5 else .q1
  | .q5 => if x then .q6 else .q2
  | .q6 => if x then .q7 else .q3
  | .q7 => if x then .q7 else .q4

def read : Q → R
  | .q0 => .low
  | .q1 => .any
  | .q2 => .high
  | .q3 => .high
  | .q4 => .high
  | .q5 => .high
  | .q6 => .high
  | .q7 => .high

def policy : Policy Memory Observation Action where
  init := (false,.q7)
  update := fun m o => (o.1,upd o.2 m.2)
  output := fun m => (m.1,read m.2)

def H : State → Nat
  | (w,_,.q0) => if w then 19086733664915 else 0
  | (w,_,.q1) => if w then 10907730749075 else 4810163470260
  | (w,_,.q2) => if w then 11055225348275 else 5502338811060
  | (w,_,.q3) => if w then 10517015700275 else 8638474731060
  | (w,_,.q4) => if w then 6010215252275 else 23077612203060
  | (w,_,.q5) => if w then 4723891310675 else 38484432071160
  | (w,_,.q6) => if w then 6076675411475 else 42673364759160
  | (w,_,.q7) => if w then 5897272195475 else 52081772519160

def J : State → Nat
  | (w,_,.q0) => if w then 0 else 1860294661440
  | (w,_,.q1) => if w then 0 else 20463241275840
  | (w,_,.q2) => if w then 0 else 20463241275840
  | (w,_,.q3) => if w then 0 else 20463241275840
  | (w,_,.q4) => if w then 0 else 20463241275840
  | (w,_,.q5) => if w then 0 else 20463241275840
  | (w,_,.q6) => if w then 0 else 20463241275840
  | (w,_,.q7) => if w then 0 else 20463241275840

def states : List State :=
  [(false,false,.q0), (false,false,.q1), (false,false,.q2), (false,false,.q3), (false,false,.q4), (false,false,.q5), (false,false,.q6), (false,false,.q7)] ++
  [(false,true,.q0), (false,true,.q1), (false,true,.q2), (false,true,.q3), (false,true,.q4), (false,true,.q5), (false,true,.q6), (false,true,.q7)] ++
  [(true,false,.q0), (true,false,.q1), (true,false,.q2), (true,false,.q3), (true,false,.q4), (true,false,.q5), (true,false,.q6), (true,false,.q7)] ++
  [(true,true,.q0), (true,true,.q1), (true,true,.q2), (true,true,.q3), (true,true,.q4), (true,true,.q5), (true,true,.q6), (true,true,.q7)]

def graph := close (env 1860294661440) policy

def certificate : Cert State Event where
  inv := states
  low := 15250459306052
  high := 15250459306052
  hLo := H
  hHi := H
  worstLo := 39066187890240
  worstHi := 39066187890240
  bias := J
  bound := 52081772519160
  lead := [(false,false,false), (false,false,true)]
  cycle := [(false,false,true), (false,true,true)]

end T4.Filter
