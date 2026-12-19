/-
Nonnegative weights on the active generators. At integral weights
they retain every hole in the requested monoid.
-/
import FracDenom.DiagramGenerators

open Finset
namespace FracDenom.Diagram.ListOf

variable {J R : Type} {m : ℕ} {M : Family J m}
    [Fintype R] (A : ListOf M R)

noncomputable def degree (t : R → ℝ) := ∑ r, t r * (A.gen r).1

noncomputable def observation (t : R → ℝ) (i : Fin m) := ∑ r, t r * (A.gen r).2 i

noncomputable def banned [DecidableEq J] (t : R → ℝ) (j : J) :=
  ∑ r, if j ∈ A.label r then 0 else t r * (A.gen r).1

structure Weights (T : Finset J) (s : ℝ) (t : R → ℝ) : Prop where
  pos : ∀ r, 0 ≤ t r
  active : ∀ r, t r ≠ 0 → T ⊆ A.label r
  total : A.degree t = s

variable {T : Finset J} {s : ℝ} {t : R → ℝ}

lemma one {r : R} (ht : ∀ r, 0 ≤ t r) : t r ≤ t r * (A.gen r).1 :=
  le_mul_of_one_le_right (ht r) (by exact_mod_cast A.positive r)

lemma component (ht : ∀ r, 0 ≤ t r) (r : R) : t r ≤ A.degree t :=
  (A.one ht).trans (single_le_sum (f := fun r => t r * (A.gen r).1)
    (fun i _ => mul_nonneg (ht i) (by positivity)) (mem_univ _))

lemma lower (ht : ∀ r, 0 ≤ t r) (i : Fin m) : 0 ≤ A.observation t i :=
  sum_nonneg (fun r _ => mul_nonneg (ht r) (by positivity))

lemma upper (ht : ∀ r, 0 ≤ t r) (i : Fin m) : A.observation t i ≤ A.degree t :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.bounded r i)) (ht r)

section Gates
variable [DecidableEq J]

lemma bans (ht : ∀ r, 0 ≤ t r) (j : J) :
    0 ≤ A.banned t j ∧ A.banned t j ≤ A.degree t := by
  constructor
  · exact sum_nonneg fun r _ => by split_ifs; exacts [le_rfl,mul_nonneg (ht r) (by positivity)]
  · exact sum_le_sum fun r _ => by split_ifs; exacts [mul_nonneg (ht r) (by positivity),le_rfl]

lemma off (ht : ∀ r, 0 ≤ t r) (h : ∀ j ∈ T, A.banned t j ≤ 0) :
    ∀ r, t r ≠ 0 → T ⊆ A.label r := by
  intro r hr j hj
  by_contra e
  have hl : (if j ∈ A.label r then 0 else t r * (A.gen r).1) ≤ A.banned t j :=
    single_le_sum (f := fun a => if j ∈ A.label a then 0 else t a * (A.gen a).1)
      (fun a _ => by split_ifs; exacts [le_rfl,mul_nonneg (ht a) (by positivity)]) (mem_univ _)
  rw [ite_eq_right e] at hl
  exact hr (((A.one ht).trans (hl.trans (h j hj))).antisymm (ht r))

variable {A}

lemma Weights.allowed (ht : A.Weights T s t) (j : J) (hj : j ∈ T) :
    A.banned t j = 0 := by
  apply sum_eq_zero
  intro r _
  by_cases e : t r = 0
  · simp [e]
  · exact ite_eq_left (ht.active r e hj)

end Gates

theorem mem_iff (T : Finset J) (s : ℕ) (z : Fin m → ℕ) :
    (s,z) ∈ M T ↔ ∃ n : R → ℕ, A.Weights T s (fun r => n r) ∧
      ∀ i, A.observation (fun r => n r) i = z i := by
  rw [A.span]
  apply exists_congr
  intro n
  have eq1 : (↑(∑ r, n r • A.gen r).1:ℝ) = A.degree (fun r => n r) := by
    simp [degree,Prod.fst_sum]
  have eq2 (i) : (↑((∑ r, n r • A.gen r).2 i):ℝ) = A.observation (fun r => n r) i := by
    simp [observation,Prod.snd_sum,Finset.sum_apply]
  constructor
  · rintro ⟨hx,he⟩
    rw [← he] at eq1
    refine ⟨⟨fun _ => Nat.cast_nonneg _,fun r hr => hx r (by exact_mod_cast hr),eq1.symm⟩,?_⟩
    intro i
    rw [← eq2,← he]
  · rintro ⟨hx,he⟩
    refine ⟨fun r hr => hx.active r (by exact_mod_cast hr),Prod.ext ?_ (funext fun i => ?_)⟩
    · exact Nat.cast_injective (hx.total.symm.trans eq1.symm)
    · exact Nat.cast_injective ((he i).symm.trans (eq2 i).symm)

end FracDenom.Diagram.ListOf
