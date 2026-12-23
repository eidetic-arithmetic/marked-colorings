import CNFBridge

namespace StahlOneMark
open StahlFour StahlCNF StahlRUP

def isDisjoint (s t : FourSet n) : Bool :=
  (List.finRange n).all (fun i => !(s.val i && t.val i))

theorem isDisjoint_sound (s t : FourSet n) (h : isDisjoint s t = true) :
    Disjoint s t := by
  intro i hi
  simp only [isDisjoint, List.all_eq_true] at h
  have hh := h i (List.mem_finRange i)
  simp [hi.1,hi.2] at hh

def localClauses (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat) : List Clause :=
  (List.range vs.length).flatMap (fun i =>
    match vs[i]? with
    | some s => exactBlock (rowVars b i) (dem s)
    | none => [])

def edgeClauses (b : Nat) (vs : List (FourSet n)) : List Clause :=
  (List.range vs.length).flatMap (fun i =>
    (List.range i).flatMap (fun j =>
      match vs[i]?,vs[j]? with
      | some s,some t =>
        if isDisjoint s t then (List.range b).map (conflictClause b i j)
        else []
      | _,_ => []))

def anchoredFormula (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (i j : Nat) : Formula :=
  (localClauses b vs dem ++ edgeClauses b vs ++
    [[(var b i 0,true)],[(var b i 1,true)],[(var b j 2,true)]]).toArray

theorem local_shape (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (cl : Clause) (h : cl ∈ localClauses b vs dem) :
    ∃ i s, vs[i]? = some s ∧ cl ∈ exactBlock (rowVars b i) (dem s) := by
  simp only [localClauses, List.mem_flatMap] at h
  obtain ⟨i,_,hi⟩ := h
  cases hs : vs[i]? with
  | none => simp [hs] at hi
  | some s => exact ⟨i,s,hs,by simpa [hs] using hi⟩

theorem edge_shape (b : Nat) (vs : List (FourSet n)) (cl : Clause)
    (h : cl ∈ edgeClauses b vs) :
    ∃ i j c s t, vs[i]? = some s ∧ vs[j]? = some t ∧ c < b ∧
      Disjoint s t ∧ cl = conflictClause b i j c := by
  simp only [edgeClauses, List.mem_flatMap] at h
  obtain ⟨i,_,j,_,hh⟩ := h
  cases hs : vs[i]? with
  | none => simp [hs] at hh
  | some s =>
    cases ht : vs[j]? with
    | none => simp [hs,ht] at hh
    | some t =>
      simp only [hs,ht] at hh
      split at hh
      · rename_i hd
        obtain ⟨c,hc,he⟩ := List.mem_map.mp hh
        exact ⟨i,j,c,s,t,hs,ht,List.mem_range.mp hc,isDisjoint_sound s t hd,he.symm⟩
      · simp at hh

theorem anchored_shape (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (i j : Nat) : AnchoredEncoded (anchoredFormula b vs dem i j) b vs dem i j := by
  intro cl hc
  simp only [anchoredFormula, List.mem_toArray, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (h | h) | (h | h | h)
  · exact Or.inl (local_shape b vs dem cl h)
  · exact Or.inr (Or.inl (edge_shape b vs cl h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Lexicographic selection of four points; each returned mask carries
    a checked four-cardinality proof. -/
def mask (xs : List Nat) : Mask 11 := fun i => xs.contains i.val

def toFour (xs : List Nat) : Option (FourSet 11) :=
  if h : (List.finRange 11).countP (mask xs) = 4 then some ⟨mask xs,h⟩
  else none

def vertices : List (FourSet 11) := (selections 4 (List.range 11)).filterMap toFour

def anchorA : FourSet 11 := ⟨mask [0,1,2,3], by decide⟩
def anchorB : FourSet 11 := ⟨mask [4,5,6,7], by decide⟩

def oneMark (s : FourSet 11) : Nat := 1 + if s.val 0 then 1 else 0

def cnf : Formula := anchoredFormula 5 vertices oneMark 0 295

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchors_A : vertices[0]? = some anchorA := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchors_B : vertices[295]? = some anchorB := by rfl

theorem anchors_disjoint : Disjoint anchorA anchorB :=
  isDisjoint_sound _ _ (by decide)

theorem no_one_mark_five_cover
    (proof : List Step) (hr : checkProof cnf proof = true)
    (fs : List (Family 11)) (hlen : fs.length = 5)
    (hc : ∀ g ∈ fs, Intersecting g)
    (hd : ∀ s : FourSet 11, oneMark s ≤ incidence fs s) : False := by
  apply no_anchored_cover_of_refutation cnf proof fs vertices oneMark 0 295
    anchorA anchorB anchors_A anchors_B (by decide) (by decide)
    anchors_disjoint hc (fun s _ => hd s) _ hr
  rw [hlen]
  exact anchored_shape 5 vertices oneMark 0 295

#print axioms anchors_A
#print axioms anchors_B
#print axioms no_one_mark_five_cover

#eval vertices.length
#eval cnf.size

end StahlOneMark

def compareMain (args : List String) : IO UInt32 := do
  let [cnfFile] := args | IO.eprintln "usage: OneMark archived.cnf"; return 2
  let some (nv,f) := StahlRUP.parseCNF (← IO.FS.readFile cnfFile)
    | IO.eprintln "invalid CNF"; return 3
  if nv == 1650 && f == StahlOneMark.cnf then
    IO.println s!"EXACT MATCH: reconstructed Lean one-mark CNF, {f.size} clauses"
    return 0
  else
    IO.eprintln s!"MISMATCH archived={f.size}, generated={StahlOneMark.cnf.size}"
    return 4
