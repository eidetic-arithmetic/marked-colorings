import Std

namespace StahlRUP

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Formula := Array Clause
abbrev Assignment := Std.HashSet Lit
abbrev Valuation := Nat → Bool

def neg (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Valuation) (l : Lit) : Prop := v l.1 = l.2
def Satisfies (v : Valuation) (c : Clause) : Prop := ∃ l ∈ c, Holds v l
def Model (v : Valuation) (f : Formula) : Prop := ∀ c ∈ f, Satisfies v c
def Known (v : Valuation) (ks : Assignment) : Prop := ∀ l ∈ ks, Holds v l

theorem neg_false (v : Valuation) (l : Lit) : Holds v (neg l) ↔ ¬ Holds v l := by
  rcases l with ⟨i,b⟩
  cases b <;> cases h : v i <;> simp [neg, Holds, h]

/-- An explicit unit hint points to a clause and names the forced literal. -/
def unit (c : Clause) (ks : Assignment) (pivot : Lit) : Bool :=
  c.contains pivot && c.all (fun l => l == pivot || ks.contains (neg l))

def conflict (c : Clause) (ks : Assignment) : Bool :=
  c.all (fun l => ks.contains (neg l))

theorem unit_sound (v : Valuation) (c : Clause) (ks : Assignment) (p : Lit)
    (hm : Satisfies v c) (hk : Known v ks) (hu : unit c ks p = true) :
    Holds v p := by
  obtain ⟨l, hl, ht⟩ := hm
  simp only [unit, Bool.and_eq_true, List.all_eq_true] at hu
  have hh := hu.2 l hl
  simp only [Bool.or_eq_true, beq_iff_eq, Std.HashSet.contains_iff_mem] at hh
  rcases hh with h | h
  · simpa [h] using ht
  · exact False.elim ((neg_false v l).mp (hk _ h) ht)

theorem conflict_sound (v : Valuation) (c : Clause) (ks : Assignment)
    (hm : Satisfies v c) (hk : Known v ks) (hc : conflict c ks = true) : False := by
  obtain ⟨l, hl, ht⟩ := hm
  simp only [conflict, List.all_eq_true, Std.HashSet.contains_iff_mem] at hc
  exact (neg_false v l).mp (hk _ (hc _ hl)) ht

structure Hint where
  index : Nat
  pivot : Lit

def checkUnits (f : Formula) (ks : Assignment) : List Hint → Option Assignment
  | [] => some ks
  | h :: hs =>
    match f[h.index]? with
    | none => none
    | some c => if unit c ks h.pivot then checkUnits f (ks.insert h.pivot) hs else none

theorem checkUnits_sound (v : Valuation) (f : Formula) (hs : List Hint)
    (ks out : Assignment) (hm : Model v f) (hk : Known v ks)
    (h : checkUnits f ks hs = some out) : Known v out := by
  induction hs generalizing ks with
  | nil => simp [checkUnits] at h; simpa [← h] using hk
  | cons hh hs ih =>
    simp only [checkUnits] at h
    split at h
    · contradiction
    · rename_i c hc
      split at h
      · rename_i hu
        have hp := unit_sound v c ks hh.pivot (hm c (Array.mem_of_getElem? hc)) hk hu
        apply ih _ _ h
        intro l hl
        rcases Std.HashSet.mem_insert.mp hl with he | he
        · have he' : hh.pivot = l := beq_iff_eq.mp he
          simpa [← he'] using hp
        · exact hk l he
      · contradiction

def checkRUP (f : Formula) (target : Clause) (hints : List Hint) (last : Nat) : Bool :=
  match checkUnits f (Std.HashSet.ofList (target.map neg)) hints, f[last]? with
  | some ks, some c => conflict c ks
  | _, _ => false

theorem checkRUP_sound (f : Formula) (target : Clause) (hints : List Hint) (last : Nat)
    (h : checkRUP f target hints last = true) :
    ∀ v, Model v f → Satisfies v target := by
  intro v hm
  by_cases hn : Satisfies v target
  · exact hn
  exfalso
  have hk : Known v (Std.HashSet.ofList (target.map neg)) := by
    intro l hl
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp hl))
    rw [← he, neg_false]
    intro ht
    exact hn ⟨a, ha, ht⟩
  simp only [checkRUP] at h
  split at h
  · rename_i ks c hk' hc
    exact conflict_sound v c ks (hm c (Array.mem_of_getElem? hc))
      (checkUnits_sound v f hints _ ks hm hk hk') h
  · contradiction

structure Step where
  clause : Clause
  hints : List Hint
  last : Nat

/-- Deletion-free LRUP checker. The final empty clause is checked, not assumed. -/
def checkProof (f : Formula) : List Step → Bool
  | [] => false
  | s :: ss =>
    checkRUP f s.clause s.hints s.last &&
      (s.clause.isEmpty || checkProof (f.push s.clause) ss)

theorem checkProof_sound (f : Formula) (proof : List Step) (h : checkProof f proof = true) :
    ¬ ∃ v, Model v f := by
  induction proof generalizing f with
  | nil => simp [checkProof] at h
  | cons s ss ih =>
    simp only [checkProof, Bool.and_eq_true, Bool.or_eq_true] at h
    intro ⟨v, hv⟩
    have ht := checkRUP_sound f s.clause s.hints s.last h.1 v hv
    rcases h.2 with he | he
    · have hnil : s.clause = [] := List.isEmpty_iff.mp he
      simp [Satisfies, hnil] at ht
    · apply ih (f.push s.clause) he
      refine ⟨v, ?_⟩
      intro c hc
      rcases Array.mem_push.mp hc with hc | hc
      · exact hv c hc
      · simpa [hc] using ht

#print axioms checkProof_sound
end StahlRUP

namespace StahlRUP

def parseInts (s : String) : Option (List Int) :=
  (s.splitOn " " |>.filter (· != "")).mapM String.toInt?

def parseLit (nv : Nat) (i : Int) : Option Lit :=
  if i == 0 || i.natAbs > nv then none else some (i.natAbs, i > 0)

def parseClause (nv : Nat) (s : String) : Option Clause := do
  let xs ← parseInts s
  match xs.reverse with
  | 0 :: rs => rs.reverse.mapM (parseLit nv)
  | _ => none

def parseCNF (s : String) : Option (Nat × Formula) := do
  let lines := s.splitOn "\n" |>.filter (fun l => l != "" && !l.startsWith "c")
  let head :: rest := lines | none
  let ["p", "cnf", a, b] := head.splitOn " " | none
  let nv ← a.toNat?
  let nc ← b.toNat?
  let clauses ← rest.mapM (parseClause nv)
  if clauses.length == nc then some (nv, clauses.toArray) else none

def parseHints (nv : Nat) : List Int → Option (List Hint × Nat)
  | [last] => if last < 0 then none else some ([], last.toNat)
  | id :: lit :: tail => do
      if id < 0 then none else
      let pivot ← parseLit nv lit
      let (hs, last) ← parseHints nv tail
      some (⟨id.toNat, pivot⟩ :: hs, last)
  | _ => none

def parseStep (nv : Nat) (line : String) : Option Step := do
  let len :: rest ← parseInts line | none
  if len < 0 then none else
  let clause ← (rest.take len.toNat).mapM (parseLit nv)
  let count :: tail := rest.drop len.toNat | none
  if count < 0 || tail.length != 2*count.toNat+1 then none else
  let (hs,last) ← parseHints nv tail
  some ⟨clause,hs,last⟩

def parseProof (nv : Nat) (s : String) : Option (List Step) :=
  (s.splitOn "\n" |>.filter (· != "")).mapM (parseStep nv)

end StahlRUP

def main (args : List String) : IO UInt32 := do
  let [cnfFile, proofFile] := args | IO.eprintln "usage: RUP formula.cnf proof.lrup"; return 2
  let some (nv,f) := StahlRUP.parseCNF (← IO.FS.readFile cnfFile)
    | IO.eprintln "invalid CNF"; return 3
  let some proof := StahlRUP.parseProof nv (← IO.FS.readFile proofFile)
    | IO.eprintln "invalid proof syntax"; return 4
  if StahlRUP.checkProof f proof then
    IO.println s!"ACCEPTED by sound Lean checker: {nv} variables, {f.size} clauses, {proof.length} RUP additions"
    return 0
  else
    IO.eprintln "REJECTED"
    return 5
