/-
Recover a large satisfying subword despite local violations and
mismatches of counts. The number of equations does not enter.
-/
import FracDenom.Imbalance
import FracDenom.SmallPiece
import FracDenom.Horizon

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors LPBasis
noncomputable section
open Classical
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E) {s d : ℕ}

/-- The unnormalized sum required to correct a histogram on the alphabet. -/
def allowance (n d : ℕ) := (2^n + n + (n+1)*d) * rayBound (n+1)

def comparison (w : W) (a : W → Bool) : ℤ :=
  (if a w then 1 else 0) - (if a (rep Y w) then 1 else 0)

lemma comparison_bound (w a) : comparison Y w a ^ 2 ≤ 1 := by
  unfold comparison
  split <;> split <;> norm_num

def level (w : W) (b : Bool) : Finset (W → Bool) := univ.filter fun a => a w = b

lemma comparison_eq (p : (W → Bool) → ℝ) (w) :
    ∑ a, (comparison Y w a : ℝ) * p a =
      (∑ a ∈ level w true, p a) - ∑ a ∈ level (rep Y w) true, p a := by
  simp only [level,comparison,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,
    ite_mul,one_mul,zero_mul,sum_sub_distrib,Finset.sum_filter]

lemma comparison_count (z : (W → Bool) → ℕ) (w) :
    ∑ a, (comparison Y w a : ℝ) * z a =
      ((∑ a ∈ level w true, z a : ℕ) : ℝ) - (∑ a ∈ level (rep Y w) true, z a : ℕ) := by
  simpa only [Nat.cast_sum] using comparison_eq Y (fun a => (z a : ℝ)) w

lemma hist_freq (σ : Fin s → W → Bool) (w : W) :
    ∑ a ∈ level w true, hist σ univ a = freq σ w :=
  hist_filter σ univ (fun a => a w = true)

structure Valid (z : (W → Bool) → ℕ) : Prop where
  ok : ∀ a, z a ≠ 0 → Y.Ok a
  bal : Balanced (comparison Y) (fun a => (z a : ℝ))

variable {Y}

lemma Valid.count {z : (W → Bool) → ℕ} (h : Valid Y z) (e : E) :
    ∑ a ∈ level (Y.eqn e).1 true, z a = ∑ a ∈ level (Y.eqn e).2 true, z a := by
  have he (w) : ∑ a ∈ level w true, z a = ∑ a ∈ level (rep Y w) true, z a := by
    have hh := h.bal w
    rw [comparison_count,sub_eq_zero,Nat.cast_inj] at hh
    exact hh
  rw [he (Y.eqn e).1,rep_pair]
  exact (he _).symm

lemma Valid.batch {σ : Fin s → W → Bool} (h : Valid Y (hist σ univ)) : Batch Y σ := by
  refine ⟨fun j => h.ok (σ j) ?_,fun e => ?_⟩
  · unfold hist
    apply Nat.ne_of_gt
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · rw [← hist_freq,← hist_freq,h.count]

lemma Valid.attains {z : (W → Bool) → ℕ} (h : Valid Y z) :
    Attains Y (∑ a, z a) (fun w => ∑ a ∈ level w true, z a) := by
  obtain ⟨g,hg,hP⟩ := list_of_counts z rfl
  have he w : freq g w = ∑ a ∈ level w true, z a := hP (fun a => a w = true)
  exact ⟨g,⟨fun i => h.ok _ (hg i),fun e => by rw [he,he,h.count]⟩,he⟩

def Almost (Y : Sys W C E) (σ : Fin s → W → Bool) (d : ℕ) : Prop :=
  (univ.filter fun i => ¬ Y.Ok (σ i)).card ≤ d ∧
  ∀ w w', rep Y w = rep Y w' → freq σ w ≤ freq σ w' + d

def Keeps (Y : Sys W C E) (σ : Fin s → W → Bool) (D : ℕ) : Prop :=
  ∃ S : Finset (Fin s), Valid Y (hist σ S) ∧ s-S.card ≤ D

lemma Keeps.of_valid {σ : Fin s → W → Bool} {z : (W → Bool) → ℕ}
    (hz : Valid Y z) (hle : ∀ a, z a ≤ hist σ univ a) (hd : s-(∑ a, z a) ≤ d) :
    Keeps Y σ d := by
  obtain ⟨S,-,he⟩ := hist_select hle
  exact ⟨S,he.symm ▸ hz,by rwa [← hist_total σ S,he]⟩

theorem Almost.keeps {σ : Fin s → W → Bool} (h : Almost Y σ d) :
    Keeps Y σ (allowance (Fintype.card W) d) := by
  let bad := univ.filter (fun a => ¬ Y.Ok a)
  let x := hist σ univ
  have hb : ∑ a ∈ bad, x a ≤ d :=
    (hist_filter σ univ (fun a => ¬ Y.Ok a)).trans_le h.1
  have hc (w) : |∑ a, (comparison Y w a : ℝ) * x a| ≤ d := by
    unfold x
    rw [comparison_count,hist_freq,hist_freq,abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add']
      exact_mod_cast h.2 w (rep Y w) (rep_idem Y _).symm
    · rw [sub_le_iff_le_add']
      exact_mod_cast h.2 (rep Y w) w (rep_idem Y _)
  obtain ⟨z,hz,hbal,hbad,hd⟩ := correct (comparison_bound Y) hc bad hb
  apply Keeps.of_valid (z := z) _ hz
  · simpa only [x,hist_total,card_univ,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_bool,allowance] using hd
  · exact ⟨fun a ha => by_contra fun hna => ha (hbad a (by simp [bad,hna])),hbal⟩

end
end FracDenom.Direct
