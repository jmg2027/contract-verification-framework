import RobustEnvelope
open Retry

def row (k : Nat) : String :=
  let a := best (meanOpt k)
  let r := best (riskOpt k)
  let n := (menus.filter fun m => active m && decide (slots m ≤ 2^(k+1))).length
  String.intercalate "," ([k+1, mean100 a, risk500 a, mean100 r, risk500 r, n].map toString)

#eval show IO Unit from do
  for k in List.range 5 do IO.println (row k)
