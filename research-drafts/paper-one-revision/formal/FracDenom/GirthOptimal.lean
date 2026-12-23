/-
Maximum-weight stable sets and the symmetric difference estimate.
-/
import FracDenom.GirthWeight

open SimpleGraph Finset
namespace FracDenom.Girth
open ColoringTransport

variable {P : Type} [Fintype P] [DecidableEq P] {n p : ℕ} {R : SimpleGraph P}
    {G : SimpleGraph (Point P n)} {I : Finset (Point P n)}

omit [Fintype P] [DecidableEq P] in
theorem volume_empty {w : P → ℝ} (hw : ∀ v, 0 < w v) (he : volume w I ≤ 0) : I = ∅ := by
  by_contra! h
  exact he.not_gt (sum_pos (fun i _ => hw i.1) h)

omit [Fintype P] [DecidableEq P] in
theorem volume_one (I : Finset (Point P n)) : volume (fun _ => 1) I = I.card := by
  simp [volume]

variable (h : Links R p G) (hp : 0 < p) (hn : 0 < n) (C : R.Coloring (Fin p))
include h hp hn C

theorem Links.maximum {w : P → ℝ} (hw : ∀ v, 0 < w v)
    {α : ℝ} (bound : ∀ T : Finset P, R.IsIndepSet (T : Set P) → ∑ v ∈ T, w v ≤ α)
    (hi : G.IsIndepSet (I : Set (Point P n))) :
    volume w I ≤ n*α ∧ (volume w I = n*α ↔ ∃ T : Finset P, R.IsIndepSet (T : Set P) ∧
      ∑ v ∈ T, w v = α ∧ preSet Prod.fst T = I) := by
  let T := preSet (Prod.fst : Point P n → P) (large p I)
  obtain ⟨ha,hb⟩ := h.stability hp hn C w (fun v => (hw v).le) bound hi
  have hx : 0 ≤ volume w (I \ T) := sum_nonneg fun i _ => (hw i.1).le
  refine ⟨(le_add_of_nonneg_right hx).trans ha,?_,?_⟩
  · intro he
    have h₁ : volume w (I \ T) ≤ 0 := by simpa [he] using ha
    have h₂ : volume w (T \ I) ≤ 0 := by simpa [he] using hb
    have ht : T = I := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (volume_empty hw h₂))
      (sdiff_eq_empty_iff_subset.mp (volume_empty hw h₁))
    refine ⟨_,h.large_indep hn hi,?_,ht⟩
    apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
    rw [← volume_full]
    change volume w T = _
    rw [ht,he]
  · rintro ⟨T,-,hT,rfl⟩
    rw [volume_full,hT]

theorem Links.near_maximum {a δ : ℕ}
    (bound : ∀ T : Finset P, R.IsIndepSet (T : Set P) → T.card ≤ a)
    (hi : G.IsIndepSet (I : Set (Point P n))) (he : I.card + δ = n*a) :
    let S := large p I
    let T := preSet (Prod.fst : Point P n → P) S
    R.IsIndepSet (S : Set P) ∧ (I \ T).card ≤ δ ∧ (T \ I).card ≤ 2*δ ∧
      (I \ T).card + (T \ I).card ≤ 3*δ ∧ (2*δ < n → S.card = a) := by
  intro S T
  have hw (t : Finset P) (ht : R.IsIndepSet (t : Set P)) : ∑ _ ∈ t, (1:ℝ) ≤ a := by
    simpa using bound t ht
  have hs := h.stability hp hn C (fun _ => 1) (by simp) hw hi
  simp only [volume_one] at hs
  have hh : (I.card:ℝ) + δ = (n:ℝ)*a := by exact_mod_cast he
  have ha : (I \ T).card ≤ δ := by exact_mod_cast (show ((I \ T).card:ℝ) ≤ δ by
    unfold T S; linarith [hs.1])
  have hb : (T \ I).card ≤ 2*δ := by exact_mod_cast (show ((T \ I).card:ℝ) ≤ 2*δ by
    unfold T S; linarith [hs.2])
  have ht : R.IsIndepSet (S : Set P) := h.large_indep hn hi
  refine ⟨ht,ha,hb,by omega,fun hd => ?_⟩
  have hc : T.card = n*S.card := by
    have hv := volume_full n (fun _ : P => 1) S
    simp only [volume_one,sum_const,nsmul_eq_mul,mul_one] at hv
    exact_mod_cast hv
  have hx := card_sdiff_add_card I T
  have hy : I.card ≤ (I ∪ T).card := card_le_card subset_union_left
  have hz := bound S ht
  by_contra! hne
  have hm := Nat.mul_le_mul_left n (show S.card+1 ≤ a by omega)
  rw [Nat.mul_succ] at hm
  omega

end FracDenom.Girth
