/-
An induction principle on real fractional colorings. Keep the entire
independent-set distribution, including its zero set and every tight
vertex. Only bounded integral scales are needed as generators.
-/
import FracDenom.ConeInduction
import FracDenom.IntegralDefs

open Finset
namespace FracDenom

/-- A sufficient cutoff for testing linear images of colorings of total
weight b. -/
def testBound (n b : ℕ) := LPBasis.rayBound (n + b + 1)

namespace ColorRays
variable {V : Type} [DecidableEq V] {b : ℕ}

abbrev Slot (V : Type) (b : ℕ) := Finset V ⊕ V ⊕ Option (Fin b)
abbrev Row (V : Type) (b : ℕ) := V ⊕ Option (Fin b)

/-- The slots contain the weights, the vertex slacks, and b+1 copies
of the scale. This keeps all matrix entries in {-1,0,1}. -/
def matrix : Row V b → Slot V b → ℤ
  | .inl v, .inl I => if v ∈ I then 1 else 0
  | .inl v, .inr (.inl w) => if w = v then -1 else 0
  | .inl _, .inr (.inr none) => -1
  | .inr none, .inl _ => 1
  | .inr none, .inr (.inr _) => -1
  | .inr (some _), .inr (.inr none) => -1
  | .inr (some i), .inr (.inr (some j)) => if j = i then 1 else 0
  | _,_ => 0

lemma small (i : Row V b) (j : Slot V b) : matrix i j ^ 2 ≤ 1 := by
  rcases i with i|(_|i) <;> rcases j with j|j|(_|j) <;>
    simp only [matrix] <;> (try split_ifs) <;> norm_num

variable [Fintype V]

lemma balanced_iff (x : Slot V b → ℝ) :
    LPBasis.Balanced matrix x ↔
      (∀ v, ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), x (.inl I) =
        x (.inr (.inl v)) + x (.inr (.inr none))) ∧
      (∑ I, x (.inl I) = (b+1:ℕ) * x (.inr (.inr none))) ∧
      (∀ i, x (.inr (.inr (some i))) = x (.inr (.inr none))) := by
  have vert (v : V) :
      (∑ j, (matrix (.inl v) j : ℝ) * x j) =
        (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), x (.inl I)) -
        (x (.inr (.inl v)) + x (.inr (.inr none))) := by
    simp [Fintype.sum_sum_type,Fintype.sum_option,matrix,ite_mul,sum_filter,sub_eq_add_neg,add_comm]
  have copy (i : Fin b) :
      (∑ j, (matrix (.inr (some i)) j : ℝ) * x j) =
        x (.inr (.inr (some i))) - x (.inr (.inr none)) := by
    simp [Fintype.sum_sum_type,Fintype.sum_option,matrix,ite_mul,sub_eq_add_neg,add_comm]
  have total (h : ∀ i, x (.inr (.inr (some i))) = x (.inr (.inr none))) :
      (∑ j, (matrix (.inr none) j : ℝ) * x j) =
        (∑ I, x (.inl I)) - (b+1:ℕ) * x (.inr (.inr none)) := by
    simp [Fintype.sum_sum_type,Fintype.sum_option,matrix,h]
    ring
  constructor
  · intro h
    have hc (i) := sub_eq_zero.mp ((copy i).symm.trans (h _))
    exact ⟨fun v => sub_eq_zero.mp ((vert v).symm.trans (h _)),
      sub_eq_zero.mp ((total hc).symm.trans (h _)),hc⟩
  · rintro ⟨hv,hw,hc⟩ (v|(_|i))
    · rw [vert,hv,sub_self]
    · rw [total hc,hw,sub_self]
    · rw [copy,hc,sub_self]

variable {G : SimpleGraph V}

noncomputable def embed (b : ℕ) (f : FracColoring G) : Slot V b → ℝ
  | .inl I => f.w I
  | .inr (.inl v) => (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), f.w I) - 1
  | .inr (.inr _) => 1

lemma embed_nonneg (f : FracColoring G) (j : Slot V b) : 0 ≤ embed b f j := by
  rcases j with I|v|k
  · exact f.nonneg _
  · exact sub_nonneg.mpr (f.cover v)
  · exact zero_le_one

lemma embed_balanced (f : FracColoring G) (hw : f.weight = (b+1:ℕ)) :
    LPBasis.Balanced matrix (embed b f) := by
  rw [balanced_iff]
  exact ⟨fun _ => (sub_add_cancel _ _).symm,by simpa only [embed,mul_one,FracColoring.weight] using hw,fun _ => rfl⟩

end ColorRays
end FracDenom
