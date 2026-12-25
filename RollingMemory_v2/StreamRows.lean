import Certificates
open Delay

private def routeN : Route → Nat
  | .zero => 0
  | .one => 1
  | .general => 2

#eval show IO Unit from do
  let b := [false,true]
  let r : List Route := [.zero,.one,.general]
  for a in b do
   for i in b do
    for c in b do
     for d in b do
      for u in r do
       for v in r do
        let p := make a i c d u v
        let z := cert p
        let xs := [(p.next false false).toNat,(p.next false true).toNat,
                   (p.next true false).toNat,(p.next true true).toNat,
                   routeN (p.read false),routeN (p.read true),z.g,z.w]
        IO.println (String.intercalate "," (xs.map toString))
