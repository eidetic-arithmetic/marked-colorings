import RUPKernel
namespace StahlRUP

abbrev KnownList (v : Valuation) (ks : List Lit) := ∀ l ∈ ks, Holds v l

theorem knownNil (v : Valuation) : KnownList v [] := by simp
theorem knownCons (v : Valuation) (l : Lit) (ls : List Lit)
    (hl : Holds v l) (hls : KnownList v ls) : KnownList v (l :: ls) := by
  intro x hx
  rcases List.mem_cons.mp hx with e | hx
  · simpa [e] using hl
  · exact hls x hx

theorem assumeNeg (v : Valuation) (target : Clause) (l : Lit)
    (hn : ¬ Satisfies v target) (h : l ∈ target) : Holds v (neg l) :=
  (neg_false v l).mpr (fun ht => hn ⟨l,h,ht⟩)

def unitLocal (c : Clause) (ks : List Lit) (p : Lit) : Bool :=
  c.contains p && c.all (fun l => l == p || ks.contains (neg l))

def conflictLocal (c : Clause) (ks : List Lit) : Bool :=
  c.all (fun l => ks.contains (neg l))

theorem unitLocal_sound (v : Valuation) (c : Clause) (ks : List Lit)
    (p : Lit) (hm : Satisfies v c) (hk : KnownList v ks)
    (hu : unitLocal c ks p = true) : Holds v p := by
  obtain ⟨l, hl, ht⟩ := hm
  simp only [unitLocal, Bool.and_eq_true, List.all_eq_true] at hu
  have hh := hu.2 l hl
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hh
  rcases hh with h | h
  · simpa [h] using ht
  · exact False.elim ((neg_false v l).mp (hk _ h) ht)

theorem conflictLocal_sound (v : Valuation) (c : Clause) (ks : List Lit)
    (hm : Satisfies v c) (hk : KnownList v ks)
    (hc : conflictLocal c ks = true) : False := by
  obtain ⟨l, hl, ht⟩ := hm
  simp only [conflictLocal, List.all_eq_true, List.contains_iff_mem] at hc
  exact (neg_false v l).mp (hk _ (hc _ hl)) ht

/-- A formula with multiple independent literal-array blocks. Its semantics
    is the original CNF conjunction, with no clause omissions. -/
def blocked (bs : Array Formula) : Formula :=
  (bs.toList.flatMap (fun b => b.toList)).toArray

theorem model_block (v : Valuation) (bs : Array Formula)
    (b : Formula) (i : Nat) (hb : bs[i]? = some b)
    (hm : Model v (blocked bs)) : Model v b := by
  have hmem := Array.mem_of_getElem? hb
  intro c hc
  apply hm
  simp only [blocked, List.mem_toArray, List.mem_flatMap]
  exact ⟨b, by simpa using hmem, by simpa using hc⟩

theorem model_index (v : Valuation) (f : Formula) (i : Nat)
    (c : Clause) (hc : f[i]? = some c) (hm : Model v f) : Satisfies v c :=
  hm c (Array.mem_of_getElem? hc)

#print axioms unitLocal_sound
#print axioms conflictLocal_sound
#print axioms model_block
#print axioms assumeNeg
end StahlRUP
