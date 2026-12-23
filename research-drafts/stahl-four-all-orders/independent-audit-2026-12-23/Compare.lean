import OneMark
#eval (do
  let some path ← IO.getEnv "STAHL_CNF" | throw (IO.userError "STAHL_CNF not set")
  let status ← compareMain [path]
  if status != 0 then throw (IO.userError s!"CNF comparison failed with status {status}") : IO Unit)
