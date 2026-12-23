/-
A one-sided comparison of minimum prices only needs the order
bound for atoms of the source. A genuine fractional increase is
detected at a small tight fold of the source.
-/
import FracDenom.FoldPrice

namespace FracDenom.Solo
open SimpleGraph

variable {p r : ℕ → ℕ} {B : ℕ} {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}

theorem through (hp : PriceSeries.Pieces p B) (hr : PriceSeries r) (a b : ℝ)
    (h : ∀ s, 0 < s → s ≤ B → (r s:ℝ) ≤ a*p s + b*s) :
    ∀ s, 0 < s → (r s:ℝ) ≤ a*p s + b*s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    by_cases hb : s ≤ B
    · exact h _ hs hb
    obtain ⟨t,⟨ht,he⟩,hlt,hu⟩ := hp s hs
    have hh := h (s-t) (by omega) (by omega)
    have hk := ih t hlt (by omega)
    have hw := hr.add t (s-t)
    rw [Nat.add_sub_of_le ht] at hw
    apply le_trans (Nat.cast_le.mpr hw)
    rw [he,Nat.cast_add,Nat.cast_add]
    refine (add_le_add hk hh).trans_eq ?_
    rw [Nat.cast_sub ht]
    ring

theorem all (x : V) :
    (∀ s, foldPrice H s ≤ foldPrice G s) ↔
    ∀ s, 0 < s → s ≤ atomBound (Fintype.card V) → foldPrice H s ≤ foldPrice G s := by
  classical
  refine ⟨fun h s _ _ => h s,fun h s => ?_⟩
  by_cases hs : 0 < s
  · simpa using through (foldPrice.pieces x G) (foldPrice.series H) 1 0
      (fun k hk hu => by simpa using h k hk hu) s hs
  · rw [Nat.eq_zero_of_not_pos hs,(foldPrice.series H).zero]; exact Nat.zero_le _

theorem price_cutoff (x : V) {q : ℕ} (hq : foldPrice G q < foldPrice H q)
    (he : ∀ s, 0 < s → s < q → foldPrice H s ≤ foldPrice G s) :
    q ≤ atomBound (Fintype.card V) := by
  by_contra! hn
  exact hq.not_ge ((all x).mpr (fun s hs hu => he s hs (hu.trans_lt hn)) q)

theorem strict [DecidableEq V] [DecidableEq W] (h : fracChromaticNumber G < fracChromaticNumber H) :
    ∃ s, 0 < s ∧ s^2 ≤ (Fintype.card V)^(Fintype.card V) ∧ foldPrice G s < foldPrice H s := by
  obtain ⟨s,hs,ht,hb⟩ := small_tight_fold G
  refine ⟨s,hs,hb,?_⟩
  have he := (foldPrice.tight_iff.mp ht).trans_lt
    ((mul_lt_mul_of_pos_right h (by positivity : (0:ℝ) < s)).trans_le (foldPrice.lower H s))
  exact_mod_cast he

end FracDenom.Solo
