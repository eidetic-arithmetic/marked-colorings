/-
At any palette size the multiplicities of a fold give its fractional
ratio exactly. A disjoint pair permits the corresponding edge to be added.
-/
import FracDenom.FoldSum
import FracDenom.FirstFold

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I Ω : Type} {s n : ℕ} {G : SimpleGraph V} {a v : V} {b : I → V}

namespace Fold
variable [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω s)

lemma joint_full : f.joint a v = s ↔ f.colors a = f.colors v := by
  constructor
  · intro h
    have e₁ : f.colors a ∩ f.colors v = f.colors a :=
      eq_of_subset_of_card_le inter_subset_left (by rw [size]; exact h.ge)
    have e₂ : f.colors a ∩ f.colors v = f.colors v :=
      eq_of_subset_of_card_le inter_subset_right (by rw [size]; exact h.ge)
    exact e₁.symm.trans e₂
  · intro he; simp [joint,he,size]

lemma joint_zero : f.joint a v = 0 ↔ Disjoint (f.colors a) (f.colors v) := by
  rw [joint,Finset.card_eq_zero,Finset.disjoint_iff_inter_eq_empty]

variable [Fintype V] [DecidableEq V]

noncomputable def fractional (hs : 0 < s) : FracColoring G where
  w J := f.mult J / (s : ℝ)
  nonneg _ := by positivity
  indep J hi := by
    have hx : f.mult J = 0 := by
      by_contra h
      obtain ⟨o,ho⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
      apply hi; rw [← (Finset.mem_filter.mp ho).2]; exact f.indep o
    simp [hx]
  cover x := by
    rw [← Finset.sum_div,← Nat.cast_sum,f.sum_mult (fun I => x ∈ I)]
    simp [show (s : ℝ) ≠ 0 by positivity,f.size]

lemma fractional_weight (hs : 0 < s) :
    (f.fractional hs).weight = (Fintype.card Ω : ℝ) / s := by
  have he : ∑ J, f.mult J = Fintype.card Ω := by simpa using f.sum_mult (fun _ => True)
  rw [FracColoring.weight,fractional]
  simp only [← Finset.sum_div,← Nat.cast_sum,he]

include f in
lemma ratio (hs : 0 < s) : fracChromaticNumber G ≤ (Fintype.card Ω : ℝ) / s :=
  (fracChromaticNumber_le (f.fractional hs)).trans_eq (f.fractional_weight hs)

def join (h : f.joint a v = 0) : Fold (G ⊔ edge a v) Ω s where
  colors := f.colors
  size := f.size
  separate x y e := by
    rw [← PortChain.singleton_join_eq,joinAB_adj] at e
    simp only [Finset.mem_singleton] at e
    rcases e with e | ⟨-,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact f.separate e
    · exact f.joint_zero.mp h
    · exact (f.joint_zero.mp h).symm

end Fold

variable [Fintype V] [DecidableEq V]

theorem HasFold.ratio (h : HasFold G s n) (hs : 0 < s) :
    fracChromaticNumber G ≤ (n : ℝ) / s := by
  classical
  obtain ⟨Ω,_,rfl,⟨f⟩⟩ := h
  exact f.ratio hs

lemma gap_denominator {r : ℝ} {c : ℤ} {d : ℕ} (hs : 0 < s)
    (hl : 3 < r) (hu : r ≤ 3 + 1 / (s : ℝ)) (hd : 0 < d) (he : r = c / d) : s ≤ d := by
  have hb := denom_ge (b := 3) (ε := 1 / (s : ℝ)) (by exact_mod_cast hl)
    (by exact_mod_cast hu) hd he
  rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)] at hb
  exact_mod_cast hb

lemma gap_bound (hs : 0 < s) (hl : 3 < fracChromaticNumber G)
    (hu : fracChromaticNumber G ≤ 3 + 1 / (s : ℝ)) :
    s^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨c,d,hd,-,hb,he⟩ := fracChromaticNumber_eq_div' G
  exact (Nat.pow_le_pow_left (gap_denominator hs hl hu hd he) 2).trans hb

lemma HasFold.one_upper (hs : 0 < s) (h : HasFold G s (3*s+1)) :
    fracChromaticNumber G ≤ 3 + 1 / (s : ℝ) := by
  refine (h.ratio hs).trans_eq ?_
  push_cast; field_simp

theorem Occurs.veto {z : I → ℕ} (h : Occurs G a b s (3*s+1) z)
    (hs : 0 < s) {i : I} (hz : z i = 0) :
    fracChromaticNumber (G ⊔ edge a (b i)) ≤ 3 + 1 / (s : ℝ) := by
  obtain ⟨Ω,j,_,f,hΩ,hf⟩ := h
  exact HasFold.one_upper hs ⟨Ω,j,hΩ,⟨f.join ((hf i).trans hz)⟩⟩

end FracDenom
