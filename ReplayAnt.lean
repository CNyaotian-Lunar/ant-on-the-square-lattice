import Lean.Replay
import Lean.Util.Path
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let external := ((← IO.FS.readFile "external.txt").splitOn "\n").map String.trim
  let imports : Array Import := (external.filter (· != "")).toArray.map fun s =>
    { module := s.toName }
  let base ← importModules imports {}
  let target ← importModules #[{module := `PaperSpec}] {}
  let mut m : Std.HashMap Name ConstantInfo := {}
  let mut excluded := 0
  for (n,c) in target.constants.toList do
    if base.contains n then continue
    if c.isUnsafe || c.isPartial then
      IO.println s!"SKIP {n} unsafe={c.isUnsafe} partial={c.isPartial}"
      excluded := excluded + 1
      continue
    if let .axiomInfo _ := c then throw <| IO.userError s!"unexpected axiom {n}"
    m := m.insert n c
  let key := `Ant.Site.Paper.fullStatement
  if !m.contains key then throw <| IO.userError "main declaration missing"
  IO.println s!"replaying {m.size} constants, skipped unsafe/partial {excluded}"
  if args.contains "negative" then
    let some (.thmInfo th) := m[key]? | throw <| IO.userError "not theorem"
    m := m.insert key (.thmInfo {th with value := mkConst `True.intro})
  let checked ← Environment.replay m base
  for n in m.keys do
    if !checked.contains n then throw <| IO.userError s!"missing {n}"
  IO.println s!"PASS {key}"
