/-
The row device and symbolic count programs.

Both circuits of the paper, the Walsh circuit (`KeyProof`) and the count circuits
(`CountCircuit`), impose linear equations on frequencies in one way.  A *row* is a pair of
predicates `P⁺, P⁻` of a trial.  The row device adds a free bit `u` and two outputs

  `o₁ = P⁺ ∨ (¬P⁺ ∧ ¬P⁻ ∧ u)`,   `o₂ = P⁻ ∨ (¬P⁺ ∧ ¬P⁻ ∧ u)`,

both with quota `1/2`.  On every trial `[o₁] - [o₂] = [P⁺] - [P⁻]` (`ind_out_sub`, no
hypothesis), so equal quotas force `Pr(P⁺) = Pr(P⁻)` (`row_eq`).  Conversely, if `P⁺, P⁻`
exclude each other and the free bit is uniform and independent, `Pr(o₁) = Pr(o₂) = 1/2`
exactly when `Pr(P⁺) = Pr(P⁻)` (`ind_out1`, `ind_out2`).

A *symbolic count program* (`SymProg`) is a list of such rows whose predicates read a
symbol chosen once per trial: a row says `∑_{s ∈ P⁺} x_s = ∑_{s ∈ P⁻} x_s` for the symbol
frequencies `x`.  A row over symbols costs one device, however many symbols it mentions;
this is how the Walsh circuit has `O(r)` gates while `W x` has `r²` entries.  An ordinary
count-program equality `u = v` between two signals `a, b` is the row with
`P⁺ = a ∧ ¬b`, `P⁻ = b ∧ ¬a` (`cmp_out1`, `cmp_out2`, `ind_cmp`).  `SymProg.sound`: trials
meeting the quotas of every row device give symbol frequencies solving the program.
-/
import FracDenom.Labeled

open Finset

namespace FracDenom


/-! ### The row device -/

/-- First output of the row device. -/
def out1 (pos neg u : Bool) : Bool := pos || ((!pos && !neg) && u)

/-- Second output of the row device. -/
def out2 (pos neg u : Bool) : Bool := neg || ((!pos && !neg) && u)

/-- **The row identity**, on every trial and without any exclusivity. -/
lemma ind_out_sub (pos neg u : Bool) :
    ind (out1 pos neg u) - ind (out2 pos neg u) = ind pos - ind neg := by
  cases pos <;> cases neg <;> cases u <;> simp [out1, out2, ind]

/-- The first output, for exclusive predicates. -/
lemma ind_out1 {pos neg : Bool} (u : Bool) (h : (pos && neg) = false) :
    ind (out1 pos neg u) = ind pos + (1 - ind pos - ind neg) * ind u := by
  cases pos <;> cases neg <;> cases u <;> simp_all [out1, ind]

/-- The second output, for exclusive predicates. -/
lemma ind_out2 {pos neg : Bool} (u : Bool) (h : (pos && neg) = false) :
    ind (out2 pos neg u) = ind neg + (1 - ind pos - ind neg) * ind u := by
  cases pos <;> cases neg <;> cases u <;> simp_all [out2, ind]

section Weights

variable {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)

/-- The row identity in expectation, for arbitrary weights. -/
lemma row_sub (pos neg u : Ω → Bool) :
    ∑ ω, w ω * ind (out1 (pos ω) (neg ω) (u ω)) - ∑ ω, w ω * ind (out2 (pos ω) (neg ω) (u ω)) =
      ∑ ω, w ω * ind (pos ω) - ∑ ω, w ω * ind (neg ω) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← mul_sub, ← mul_sub, ind_out_sub]

/-- **Row device.**  Equal quotas on the two outputs force equal frequencies of `P⁺, P⁻`. -/
lemma row_eq (pos neg u : Ω → Bool)
    (hq : ∑ ω, w ω * ind (out1 (pos ω) (neg ω) (u ω)) =
      ∑ ω, w ω * ind (out2 (pos ω) (neg ω) (u ω))) :
    ∑ ω, w ω * ind (pos ω) = ∑ ω, w ω * ind (neg ω) := by
  have := row_sub w pos neg u
  linarith

/-- The row device read only on the trials of nonzero weight. -/
lemma row_eq' (pos neg u : Ω → Bool) (o₁ o₂ : Ω → Bool)
    (h₁ : ∀ ω, w ω ≠ 0 → o₁ ω = out1 (pos ω) (neg ω) (u ω))
    (h₂ : ∀ ω, w ω ≠ 0 → o₂ ω = out2 (pos ω) (neg ω) (u ω))
    (hq : ∑ ω, w ω * ind (o₁ ω) = ∑ ω, w ω * ind (o₂ ω)) :
    ∑ ω, w ω * ind (pos ω) = ∑ ω, w ω * ind (neg ω) := by
  have e : ∀ (o : Ω → Bool) (f : Ω → Bool), (∀ ω, w ω ≠ 0 → o ω = f ω) →
      ∑ ω, w ω * ind (o ω) = ∑ ω, w ω * ind (f ω) := fun o f hf =>
    Finset.sum_congr rfl fun ω _ => by
      by_cases h0 : w ω = 0
      · simp [h0]
      · rw [hf ω h0]
  rw [e o₁ _ h₁, e o₂ _ h₂] at hq
  exact row_eq w pos neg u hq

end Weights

/-! ### Comparison of two signals -/

/-- The comparison device is the row device of `a ∧ ¬b` and `b ∧ ¬a`. -/
lemma cmp_out1 (a b u : Bool) :
    ((a && !b) || ((a == b) && u)) = out1 (a && !b) (b && !a) u := by
  cases a <;> cases b <;> cases u <;> rfl

lemma cmp_out2 (a b u : Bool) :
    ((b && !a) || ((a == b) && u)) = out2 (a && !b) (b && !a) u := by
  cases a <;> cases b <;> cases u <;> rfl

lemma ind_cmp (a b : Bool) : ind (a && !b) - ind (b && !a) = ind a - ind b := by
  cases a <;> cases b <;> simp [ind]

/-! ### Symbolic count programs -/

/-- A symbolic count program over a symbol alphabet `S`: rows `P⁺ᵢ, P⁻ᵢ ⊆ S`. -/
structure SymProg (S ι : Type*) where
  pos : ι → S → Bool
  neg : ι → S → Bool

namespace SymProg

variable {S ι : Type*} [Fintype S] (P : SymProg S ι)

/-- Solutions: symbol frequencies with `∑_{P⁺ᵢ} x = ∑_{P⁻ᵢ} x` in every row. -/
def Sol (x : S → ℝ) : Prop :=
  ∀ i, ∑ s, x s * ind (P.pos i s) = ∑ s, x s * ind (P.neg i s)

/-- The symbol frequencies of weighted trials. -/
noncomputable def freq {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (sym : Ω → S) (s : S) : ℝ :=
  by classical exact ∑ ω, if sym ω = s then w ω else 0

lemma sum_freq {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (sym : Ω → S) (f : S → ℝ) :
    ∑ s, freq w sym s * f s = ∑ ω, w ω * f (sym ω) := by
  classical
  simp only [freq, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq]; simp

/-- **Soundness of symbolic count programs.**  Weighted trials, each reading a symbol
`sym ω` and a free bit `u ω i` per row, whose two device outputs of every row have equal
weight, have symbol frequencies solving the program. -/
theorem sound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (sym : Ω → S) (u : Ω → ι → Bool)
    (hq : ∀ i, ∑ ω, w ω * ind (out1 (P.pos i (sym ω)) (P.neg i (sym ω)) (u ω i)) =
      ∑ ω, w ω * ind (out2 (P.pos i (sym ω)) (P.neg i (sym ω)) (u ω i))) :
    P.Sol (freq w sym) := by
  intro i
  rw [sum_freq, sum_freq]
  exact row_eq w _ _ _ (hq i)


/-! ### Completeness: independent uniform free bits -/

section Complete

variable {S ι : Type*} [Fintype S] [Fintype ι] [DecidableEq ι] (P : SymProg S ι)

/-- Trials of a symbolic count program: a symbol drawn from `x`, and one independent uniform
free bit per row. -/
noncomputable def wt (x : S → ℝ) (ω : S × (ι → Bool)) : ℝ := x ω.1 / Fintype.card (ι → Bool)

omit [Fintype S] in
lemma sum_bit (i : ι) : ∑ u : ι → Bool, ind (u i) = (Fintype.card (ι → Bool) : ℝ) / 2 := by
  let fl : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun u => Function.update u i (!u i)
      invFun := fun u => Function.update u i (!u i)
      left_inv := fun u => by funext x; by_cases hx : x = i <;> simp [Function.update, hx]
      right_inv := fun u => by funext x; by_cases hx : x = i <;> simp [Function.update, hx] }
  have e : ∑ u : ι → Bool, ind (u i) = ∑ u : ι → Bool, ind (!u i) := by
    rw [← Equiv.sum_comp fl]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [fl]
  have hs : ∑ u : ι → Bool, (ind (u i) + ind (!u i)) = Fintype.card (ι → Bool) := by
    have : ∀ u : ι → Bool, ind (u i) + ind (!u i) = 1 := fun u => by cases u i <;> simp [ind]
    simp [this]
  rw [Finset.sum_add_distrib, ← e] at hs
  linarith

/-- Free bits average to `1/2`; symbol functions keep their mean. -/
lemma sum_wt (x : S → ℝ) (f g : S → ℝ) (i : ι) :
    ∑ ω, wt x ω * (f ω.1 + g ω.1 * ind (ω.2 i)) = ∑ s, x s * (f s + g s / 2) := by
  have hN : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [wt, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ _u : ι → Bool, x s / Fintype.card (ι → Bool) * f s = x s * f s := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have e2 : ∑ u : ι → Bool, x s / Fintype.card (ι → Bool) * (g s * ind (u i)) =
      x s * (g s / 2) := by
    simp_rw [← mul_assoc, ← Finset.mul_sum, sum_bit]; field_simp
  rw [e1, e2]

lemma sum_wt' (x : S → ℝ) (f : S → ℝ) [Nonempty ι] :
    ∑ ω : S × (ι → Bool), wt x ω * f ω.1 = ∑ s, x s * f s := by
  have := sum_wt x f (fun _ => 0) (Classical.arbitrary ι)
  simpa using this

/-- **Completeness of symbolic count programs.**  If the symbol frequencies `x` solve the
program and the two predicates of every row exclude each other, drawing the symbol from `x`
and every free bit uniformly and independently meets the quota `1/2` on both outputs of every
row (Lemma 4.2(b)). -/
theorem complete (x : S → ℝ) (hsum : ∑ s, x s = 1) (hsol : P.Sol x)
    (hex : ∀ i s, (P.pos i s && P.neg i s) = false) (i : ι) :
    ∑ ω, wt x ω * ind (out1 (P.pos i ω.1) (P.neg i ω.1) (ω.2 i)) = 1 / 2 ∧
      ∑ ω, wt x ω * ind (out2 (P.pos i ω.1) (P.neg i ω.1) (ω.2 i)) = 1 / 2 := by
  have h := hsol i
  have key : ∀ f : S → ℝ, ∑ s, x s * (f s + (1 - ind (P.pos i s) - ind (P.neg i s)) / 2) =
      (∑ s, x s * f s) + (1 - ∑ s, x s * ind (P.pos i s) - ∑ s, x s * ind (P.neg i s)) / 2 := by
    intro f
    simp only [mul_add, mul_div_assoc', mul_sub, mul_one, Finset.sum_add_distrib,
      ← Finset.sum_div, Finset.sum_sub_distrib, hsum]
  constructor
  · simp_rw [ind_out1 _ (hex i _)]
    rw [sum_wt x (fun s => ind (P.pos i s)) (fun s => 1 - ind (P.pos i s) - ind (P.neg i s)),
      key]
    linarith
  · simp_rw [ind_out2 _ (hex i _)]
    rw [sum_wt x (fun s => ind (P.neg i s)) (fun s => 1 - ind (P.pos i s) - ind (P.neg i s)),
      key]
    linarith

end Complete

end SymProg

end FracDenom
