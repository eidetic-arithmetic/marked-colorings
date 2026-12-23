import CNFMoreInstances
open StahlRUP StahlCNFMore StahlOneMark

/-- Exact equality of parsed archived formulas to the structurally generated
    formulas. This executable comparison is not a concrete kernel equality proof. -/
def compareAll (args : List String) : IO UInt32 := do
  let [certificateDir] := args
    | IO.eprintln "usage: lean --run CNFMoreCompare.lean decompressed-certificate-dir"; return 2
  for (name,c) in allCases do
    let raw ← IO.FS.readFile (certificateDir ++ "/" ++ name ++ ".cnf")
    let some (nv,f) := parseCNF raw
      | IO.eprintln s!"INVALID: {name}"; return 3
    let g := c.cnf
    if nv == c.b * vertices.length && f == g then
      IO.println s!"EXACT MATCH: {name} variables={nv} clauses={f.size}"
    else
      IO.eprintln s!"MISMATCH: {name} archived={f.size} generated={g.size}"
      return 4
  IO.println s!"MATCHED {allCases.length} archived formulas"
  return 0

#eval (do
  let some path ← IO.getEnv "STAHL_CNFS" | throw (IO.userError "STAHL_CNFS not set")
  let status ← compareAll [path]
  if status != 0 then throw (IO.userError s!"CNF comparison failed with status {status}") : IO Unit)
