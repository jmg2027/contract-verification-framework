import Synthesis

/-! 독립 전수 검사와 행 단위로 대조할 O M S F Q K, 실현 가능성, 극소성. -/
open Tradeoffs

def bitDigit (b : Bool) : String := if b then "1" else "0"

#eval show IO Unit from do
  for c in space do
    let flags := [c.readNow, c.memory, c.stable, c.fence, c.quiet, c.keyed]
    let fields := flags ++ [Search.can c, Search.computed.contains c]
    IO.println (String.intercalate "," (fields.map bitDigit))
