import GroundTenAllParity
import GroundReduction
import GroundNine

namespace StahlFour
namespace GroundTenAll

def valid3 (v : V) : Prop := (List.finRange 9).countP (fun i => v.val.testBit i.val) = 3
instance (v : V) : Decidable (valid3 v) := inferInstanceAs (Decidable ((List.finRange 9).countP (fun i => v.val.testBit i.val) = 3))
def uor (a b c : V) : V := ⟨a.val ||| b.val ||| c.val, by change _ < 2^9; exact Nat.or_lt_two_pow (n := 9) (Nat.or_lt_two_pow (n := 9) a.isLt b.isLt) c.isLt⟩
def pickTriple (u : V) : V :=
  (([7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448] : List V).find? (fun z => decide (disj u z))).getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem outside_exists : ∀ u : V, (List.finRange 9).countP (fun i => u.val.testBit i.val) ≤ 6 →
    valid3 (pickTriple u) ∧ disj u (pickTriple u) := by decide

def smallSet (v : V) (hv : valid v) : FourSet 9 := ⟨fun i => v.val.testBit i.val, hv⟩
def bigSet (x : Fin 10) (v : V) (hv : valid v) : FourSet 10 := groundLift x (smallSet v hv)
def markMask (x : Fin 10) (v : V) : Mask 10 :=
  fun j => if h : j = x then true else v.val.testBit (groundUnskip x j h).val

@[simp] theorem mark_at (x : Fin 10) (v : V) : markMask x v x = true := by simp [markMask]
@[simp] theorem mark_skip (x : Fin 10) (v : V) (i : Fin 9) :
    markMask x v (groundSkip x i) = v.val.testBit i.val := by
  simp [markMask, groundSkip_ne, groundUnskip_skip]

def markSet (x : Fin 10) (v : V) (hv : valid3 v) : FourSet 10 :=
  ⟨markMask x v, by
    rw [(ground_finRange_perm x).countP_eq (markMask x v), List.countP_append, List.countP_map, List.countP_singleton]
    simp [Function.comp_def, valid3] at hv ⊢
    omega⟩

theorem disj_bits {a b : V} (h : disj a b) (i : Nat) :
    ¬ (a.val.testBit i = true ∧ b.val.testBit i = true) := by
  intro hp
  have hb := congrArg (fun z : Nat => z.testBit i) h
  simp [Nat.testBit_and, hp.1, hp.2] at hb

theorem big_disj (x : Fin 10) (a b : V) (ha : valid a) (hb : valid b) (hd : disj a b) :
    ∀ i, (bigSet x a ha).val i = true → (bigSet x b hb).val i = false := by
  intro j hj
  by_cases he : j = x
  · subst j; simp [bigSet] at hj
  · let i := groundUnskip x j he
    have eq : groundSkip x i = j := groundSkip_unskip x j he
    rw [← eq, bigSet, groundLift_at_skip] at hj
    rw [← eq, bigSet, groundLift_at_skip]
    simp [smallSet] at hj ⊢
    cases ht : b.val.testBit i.val
    · rfl
    · exact False.elim (disj_bits hd i.val ⟨hj,ht⟩)

theorem marked_disj (x : Fin 10) (a z : V) (ha : valid a) (hz : valid3 z)
    (h : ∀ i : Fin 9, ¬ (a.val.testBit i.val = true ∧ z.val.testBit i.val = true)) :
    ∀ j, (bigSet x a ha).val j = true → (markSet x z hz).val j = false := by
  intro j hj
  by_cases he : j = x
  · subst j; simp [bigSet] at hj
  · let i := groundUnskip x j he
    have eq : groundSkip x i = j := groundSkip_unskip x j he
    rw [← eq, bigSet, groundLift_at_skip] at hj
    rw [← eq]
    change markMask x z (groundSkip x i) = false
    rw [mark_skip]
    simp [smallSet] at hj
    cases ht : z.val.testBit i.val
    · rfl
    · exact False.elim (h i ⟨hj,ht⟩)

theorem count_positive_index {α : Type} (fs : List α) (b : α → Bool) (h : 0 < fs.countP b) :
    ∃ i : Fin fs.length, b (fs.get i) = true := by
  induction fs with
  | nil => simp at h
  | cons f fs ih =>
    cases he : b f with
    | true => exact ⟨⟨0,by simp⟩,he⟩
    | false =>
      have h' : 0 < fs.countP b := by simpa [List.countP_cons,he] using h
      obtain ⟨i,hi⟩ := ih h'
      exact ⟨⟨i.val+1,by simp⟩,hi⟩

def bits (b0 b1 b2 b3 : Bool) (i : C) : Bool :=
  if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3

theorem three_false : ∀ a b c : C, ∀ b0 b1 b2 b3 : Bool, a ≠ b → a ≠ c → b ≠ c →
    bits b0 b1 b2 b3 a = false → bits b0 b1 b2 b3 b = false → bits b0 b1 b2 b3 c = false →
    [b0,b1,b2,b3].countP id ≤ 1 := by decide

def castSlot (fs : List α) (hlen : fs.length = 4) (i : C) : Fin fs.length :=
  ⟨i.val, by rw [hlen]; exact i.isLt⟩

theorem countP_four_get (fs : List α) (hlen : fs.length = 4) (b : α → Bool) :
    fs.countP b = [b (fs.get (castSlot fs hlen 0)), b (fs.get (castSlot fs hlen 1)),
      b (fs.get (castSlot fs hlen 2)), b (fs.get (castSlot fs hlen 3))].countP id := by
  cases fs with
  | nil => simp at hlen
  | cons f0 fs =>
    cases fs with
    | nil => simp at hlen
    | cons f1 fs =>
      cases fs with
      | nil => simp at hlen
      | cons f2 fs =>
        cases fs with
        | nil => simp at hlen
        | cons f3 fs =>
          cases fs with
          | nil => simp [castSlot, List.countP_cons] <;> rfl
          | cons f4 fs => simp at hlen

theorem bits_eta (f : C → Bool) (i : C) : bits (f 0) (f 1) (f 2) (f 3) i = f i := by
  have h : ∀ i : C, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases h i with rfl | rfl | rfl | rfl <;> simp [bits]

theorem cover_four_exclusion (x : Fin 10) (fs : List (Family 10))
    (h : Covers fs 1 (unitWeight x)) (hlen : fs.length = 4) : False := by
  have hv (v : V) (hh : valid v) : ∃ i : Fin fs.length, fs.get i (bigSet x v hh) = true := by
    apply count_positive_index fs (fun f => f (bigSet x v hh))
    have ho := h.2 (bigSet x v hh)
    unfold incidence at ho
    omega
  let ix (v : V) (hh : valid v) := Classical.choose (hv v hh)
  have hit (v : V) (hh : valid v) : fs.get (ix v hh) (bigSet x v hh) = true := Classical.choose_spec (hv v hh)
  let col (v : V) : C := if hh : valid v then ⟨(ix v hh).val, by have H := (ix v hh).isLt; omega⟩ else 0
  have col_valid (v : V) (hh : valid v) : (col v).val = (ix v hh).val := by simp [col,hh]
  have hProper : Proper col := by
    intro a b ha hb hd he
    have hix : ix a ha = ix b hb := Fin.ext (by rw [← col_valid a ha, ← col_valid b hb,he])
    have h1 := hit a ha
    have h2 := hit b hb
    rw [← hix] at h2
    obtain ⟨j,hj,hk⟩ := h.1 _ (List.get_mem fs (ix a ha)) _ _ h1 h2
    rw [big_disj x a b ha hb hd j hj] at hk
    contradiction
  apply no_color col hProper
  intro a b c ha hb hc hu
  let u := uor a b c
  let z := pickTriple u
  have hz := outside_exists u hu
  let t := markSet x z hz.1
  have hmark : 2 ≤ incidence fs t := by
    have hd := h.2 t
    have he : marked (unitWeight x) t = 1 := by
      rw [marked_unit]
      simp [t, markSet]
    omega
  have hdisjA (i : Fin 9) : ¬ (a.val.testBit i.val = true ∧ z.val.testBit i.val = true) := by
    intro hp
    apply disj_bits hz.2 i.val
    have hh : u.val.testBit i.val = true := by simp [u,uor,Nat.testBit_or,hp.1]
    exact ⟨hh,hp.2⟩
  have hdisjB (i : Fin 9) : ¬ (b.val.testBit i.val = true ∧ z.val.testBit i.val = true) := by
    intro hp
    apply disj_bits hz.2 i.val
    have hh : u.val.testBit i.val = true := by simp [u,uor,Nat.testBit_or,hp.1]
    exact ⟨hh,hp.2⟩
  have hdisjC (i : Fin 9) : ¬ (c.val.testBit i.val = true ∧ z.val.testBit i.val = true) := by
    intro hp
    apply disj_bits hz.2 i.val
    have hh : u.val.testBit i.val = true := by simp [u,uor,Nat.testBit_or,hp.1]
    exact ⟨hh,hp.2⟩
  have miss (v : V) (hh : valid v)
      (dj : ∀ i : Fin 9, ¬ (v.val.testBit i.val = true ∧ z.val.testBit i.val = true)) :
      fs.get (ix v hh) t = false := by
    cases he : fs.get (ix v hh) t
    · rfl
    · obtain ⟨j,hj,hk⟩ := h.1 _ (List.get_mem fs (ix v hh)) _ _ (hit v hh) he
      rw [marked_disj x v z hh hz.1 dj j hj] at hk
      contradiction
  by_cases hpos : twocol (col a) (col b) (col c)
  · exact hpos
  · exfalso
    have hnot := hpos
    have hA := miss a ha hdisjA
    have hB := miss b hb hdisjB
    have hC := miss c hc hdisjC
    let bc (i : C) : Bool := fs.get (castSlot fs hlen i) t
    have hm (v : V) (hh : valid v) (he : fs.get (ix v hh) t = false) :
        bc (col v) = false := by
      have hix : castSlot fs hlen (col v) = ix v hh := Fin.ext (col_valid v hh)
      change fs.get (castSlot fs hlen (col v)) t = false
      rw [hix]
      exact he
    simp only [twocol,not_or] at hnot
    have hcount := three_false (col a) (col b) (col c) (bc 0) (bc 1) (bc 2) (bc 3)
      hnot.1 hnot.2.1 hnot.2.2
      (by rw [bits_eta]; exact hm a ha hA)
      (by rw [bits_eta]; exact hm b hb hB)
      (by rw [bits_eta]; exact hm c hc hC)
    unfold incidence at hmark
    rw [countP_four_get fs hlen (fun f => f t)] at hmark
    change 2 ≤ [bc 0,bc 1,bc 2,bc 3].countP id at hmark
    omega

#print axioms cover_four_exclusion
end GroundTenAll
end StahlFour

