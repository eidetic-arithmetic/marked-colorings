import Lean.Replay
import Lean.Util.FoldConsts

/-!
Recheck the local import closure with Lean's own kernel. Only the environment
of the pinned dependencies is imported. The graph declarations, including
private proof auxiliaries, are replayed from their object files in dependency
order. The same process checks the union of their axiom dependencies.
-/

open Lean

namespace FracReplay

structure State where
  env : Kernel.Environment
  modules : NameSet := {}
  seen : Std.HashSet Name := {}
  axioms : NameSet := {}
  declarations : Nat := 0
  theorems : Nat := 0
  helpers : Nat := 0

abbrev Check := StateRefT State IO

/-- Visit types, definitions, opaque bodies, and proofs, including imported ones. -/
partial def visit (n : Name) : Check Unit := do
  if (← get).seen.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  let some ci := (← get).env.find? n
    | throw <| IO.userError s!"Missing dependency {n}"
  if ci matches .axiomInfo _ then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
    modify fun s => {s with axioms := s.axioms.insert n}
  for x in ci.getUsedConstantsAsSet do visit x

/-- Use the most complete available data for each module. -/
def readFull (mod : Name) : IO ModuleData := do
  let file ← findOLean mod
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  let some (m, _) := parts.back? | throw <| IO.userError s!"Empty module {mod}"
  return m

partial def checkModule (mod : Name) : Check Unit := do
  if (← get).modules.contains mod then return
  let m ← readFull mod
  for i in m.imports do
    if (`FracDenom).isPrefixOf i.module then checkModule i.module
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  for ci in m.constants do
    -- The compiler adds an unsafe implementation of ctorIdx and executable versions of recursive definitions.
    -- Like Lean.Replay, omit it from the logical environment. Any use from a
    -- declaration being checked still fails because the name is absent.
    if (ci.isUnsafe || ci.isPartial) &&
        ((`ctorIdx._impl).isSuffixOf ci.name || (`_unsafe_rec).isSuffixOf ci.name) then
      modify fun s => {s with helpers := s.helpers+1}
      continue
    if ci.isUnsafe || ci.isPartial || (ci matches .axiomInfo _) then
      throw <| IO.userError s!"Ineligible declaration {ci.name} in {mod} (unsafe {ci.isUnsafe}, partial {ci.isPartial})"
    if ci matches .thmInfo _ then theorems := theorems + 1
    constants := constants.insert ci.name ci
  let env ← (← get).env.replay constants
  modify fun s => {s with
    env := env
    modules := s.modules.insert mod
    declarations := s.declarations + constants.size
    theorems := s.theorems + theorems}
  for (_,ci) in constants do
    for n in ci.getUsedConstantsAsSet do visit n
  IO.println s!"Replayed {mod} ({constants.size} declarations)"
  (← IO.getStdout).flush

end FracReplay

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := if args.isEmpty then [`FracDenom] else args.map String.toName
  for mod in targets do
    unless (`FracDenom).isPrefixOf mod do throw <| IO.userError s!"Not a library module: {mod}"
  let base ← importModules #[{module := `Mathlib}] {} 0
  let (_, s) ← (targets.forM FracReplay.checkModule).run {env := base.toKernelEnv}
  IO.println s!"Checked {s.modules.size} modules, {s.declarations} declarations, {s.theorems} theorems."
  IO.println s!"Excluded {s.helpers} compiler helpers."
  IO.println s!"Axiom dependencies: {s.axioms.toList}"
