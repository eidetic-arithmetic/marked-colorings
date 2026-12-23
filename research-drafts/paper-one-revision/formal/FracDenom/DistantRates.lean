/-
The named extension relation for every palette up to the horizon.
Below the line there are no extensions. At equality the tip assignment
must be a coloring. Strictly above the line every assignment extends.
-/
import FracDenom.DistantClear
import FracDenom.DistantExact

open SimpleGraph Finset
namespace FracDenom.Distant
open Rings

variable {V U W Ω : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {p k g d L s n : ℕ} {B : Mount V W U p k g d} (h : Ratio p k)

include h

theorem extra_iff : extra p k s ≤ n ↔ p*s < k*n := by
  refine ⟨fun hn => (extra_strict h s).trans_le (Nat.mul_le_mul_left k hn),fun hn => ?_⟩
  by_cases e : k ∣ s
  · obtain ⟨t,rfl⟩ := e
    rw [extra_mul h]
    have hh : k*(p*t) < k*n := by rwa [show k*(p*t) = p*(k*t) by ring]
    exact Nat.lt_of_mul_lt_mul_left hh
  · rw [extra,ite_eq_right e,add_zero]
    exact (rounded h.den).mpr hn.le

theorem grid_eq (he : p*s = k*n) : ∃ t, s = k*t ∧ n = p*t := by
  obtain ⟨t,rfl⟩ : k ∣ s := h.reduced.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right ..)
  exact ⟨t,rfl,Nat.eq_of_mul_eq_mul_left h.den (he.symm.trans (by ring))⟩

namespace FreeTips
variable (r : FreeTips B L) (F : SimpleGraph V) (x : V)
include r

include x in
theorem named [Fintype Ω] [DecidableEq Ω] (hs : 0 < s) (hl : s ≤ k*L)
    (X : V → Finset Ω) (hx : ∀ i, (X i).card = s) :
    (∃ f : Fold (B.net F) Ω s, ∀ i, f.colors (B.tip i) = X i) ↔
    p*s < k*Fintype.card Ω ∨ (p*s = k*Fintype.card Ω ∧
      ∀ ⦃i j⦄, F.Adj i j → Disjoint (X i) (X j)) := by
  constructor
  · rintro ⟨f,hf⟩
    have hd := B.floor F x h.den (s := s) (m := Fintype.card Ω)
      ⟨Ω,inferInstance,rfl,⟨f⟩⟩
    rcases hd.eq_or_lt with he|ht
    · refine Or.inr ⟨he,?_⟩
      obtain ⟨t,rfl,hn⟩ := grid_eq h he
      obtain ⟨q,hq⟩ := B.back F hn f
      intro i j e
      rw [← hf,← hf,hq,hq]
      exact q.separate e
    · exact Or.inl ht
  · rintro (hn|⟨hn,he⟩)
    · exact r F hs hl ((extra_iff h).mpr hn) X hx
    · obtain ⟨q,hq⟩ := B.extend F hn.le ⟨X,hx,fun _ _ e => he e⟩
      exact ⟨q,fun i => (hq i).symm⟩

omit [Fintype V] [DecidableEq V] in
theorem above (hs : 0 < s) (hl : s ≤ k*L) (hn : p*s < k*n) :
    HasFold (B.net F) s n := by
  have he : extra p k s ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact (extra_iff h).mpr hn
  have ht := (double_le h s).trans (((cost_bounds p k 1 s).1.trans
    (cost_bounds p k 1 s).2).trans he)
  obtain ⟨X,_,hx,_,_⟩ := two_sets ht
  obtain ⟨f,_⟩ := r F hs hl he (fun _ => X) (fun _ => hx)
  exact ⟨Fin n,inferInstance,Fintype.card_fin _,⟨f⟩⟩

include x in
theorem test (hs : 0 < s) (hl : s ≤ k*L) :
    HasFold (B.net F) s n ↔ p*s < k*n ∨ (p*s = k*n ∧ HasFold F s n) := by
  constructor
  · intro hf
    rcases (B.floor F x h.den hf).eq_or_lt with he|ht
    · refine Or.inr ⟨he,?_⟩
      obtain ⟨t,rfl,rfl⟩ := grid_eq h he
      exact (B.grid F t).mp hf
    · exact Or.inl ht
  · exact fun e => e.elim (above h r F hs hl) (fun he => B.forward F he.1.le he.2)

include x in
theorem price (hs : 0 < s) (hl : s ≤ k*L) :
    foldPrice (B.net F) s = roundUp p k s +
      @ite ℕ (k ∣ s ∧ ¬HasFold F s (roundUp p k s)) (Classical.propDecidable _) 1 0 := by
  classical
  have h₁ := (rounded h.den).mpr (B.floor F x h.den (foldPrice.has (B.net F) s))
  have h₂ := (above h r F hs hl (extra_strict h s)).bound
  split
  · rename_i e
    have hd := e.1
    rw [extra,ite_eq_left hd] at h₂
    apply h₂.antisymm
    apply Nat.succ_le_of_lt
    apply h₁.lt_of_ne
    intro he
    apply e.2
    obtain ⟨t,rfl⟩ := hd
    have hu := foldPrice.has (B.net F) (k*t)
    rw [← he,rounded_mul h.den] at hu
    rw [rounded_mul h.den]
    exact (B.grid F t).mp hu
  · rename_i e
    rw [add_zero]
    by_cases hd : k ∣ s
    · exact (B.forward F ((rounded h.den).mp (le_refl _))
        (not_not.mp (fun ef => e ⟨hd,ef⟩))).bound.antisymm h₁
    · rw [extra,ite_eq_right hd,add_zero] at h₂
      exact h₂.antisymm h₁

include x in
theorem scale (hl : 0 < L) :
    (p:ℝ)/k ≤ fracChromaticNumber (B.net F) ∧
      fracChromaticNumber (B.net F) ≤ (p:ℝ)/k + 1/(k*L) ∧
      (fracChromaticNumber (B.net F) = (p:ℝ)/k ↔ fracChromaticNumber F ≤ (p:ℝ)/k) := by
  have hd := h.den
  have hh := (above h r F (Nat.mul_pos hd hl) le_rfl
    (extra_strict h (k*L))).ratio (Nat.mul_pos hd hl)
  rw [extra_mul h] at hh
  refine ⟨B.lower_net F x,hh.trans_eq ?_,B.at_base F x h⟩
  push_cast
  field_simp

end FreeTips
end FracDenom.Distant
