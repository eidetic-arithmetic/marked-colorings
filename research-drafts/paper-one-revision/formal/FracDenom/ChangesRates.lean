/-
The original and both modified graphs have identical tight
folds in the simultaneous construction. The two increments
of fractional price are the two slopes of the schedules.
-/
import FracDenom.ChangesRealize

open SimpleGraph
namespace FracDenom.Changes
open Swing Rings

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {x y : V}
    {p s : ℕ} {a b d : ℕ → ℕ}

theorem Line.gain (h : Line p d) (he : ∀ s, foldPrice H s = foldPrice G s + d s) :
    fracChromaticNumber H = fracChromaticNumber G + (d p:ℝ)/p := by
  obtain ⟨t,ht,hg,hh⟩ := common G H
  have h1 := foldPrice.tight_iff.mp (hg.times p)
  have h2 := foldPrice.tight_iff.mp (hh.times p)
  rw [he,h.mul,Nat.cast_add,h1,Nat.cast_mul,Nat.cast_mul] at h2
  have hp : (0:ℝ) < p := by exact_mod_cast h.pos
  apply mul_right_cancel₀ (mul_pos hp (by positivity : (0:ℝ) < t)).ne'
  rw [← h2,add_mul,← mul_assoc ((d p:ℝ)/p),div_mul_cancel₀ _ hp.ne']

theorem Pair.gains (h : Pair G x y a b) (hs : Schedule p a b) :
    fracChromaticNumber (G ⊔ edge x y) = fracChromaticNumber G + (a p:ℝ)/p ∧
    fracChromaticNumber (identify G x y) = fracChromaticNumber G + (b p:ℝ)/p :=
  ⟨hs.first.gain h.joined,hs.second.gain h.merged⟩

def slope (p : ℕ) := 6+4*p*(8*(2*p)+6)

theorem ordinary_le (p s : ℕ) : slope p*s ≤ ordinary p s := by
  have hb := Nat.mul_le_mul_left (4*p) (base_le (2*p) s)
  unfold ordinary commonPrice slope
  rw [add_mul,mul_assoc (4*p)]
  omega

theorem ordinary_eq (hs : 2*p ∣ s) : ordinary p s = slope p*s := by
  have he := dvd_trans (dvd_mul_left p 2) hs
  simp only [ordinary,commonPrice,base_eq (2*p) s hs,off,he,ite_true]
  unfold slope
  ring

theorem Exact.value (h : Exact p a b G x y) : fracChromaticNumber G = slope p :=
  Swing.value G (Nat.mul_pos (by decide : 0 < 2) h.schedule.pos)
    (fun s => by rw [h.price]; exact ordinary_le ..)
    (by rw [h.price]; exact ordinary_eq (dvd_refl _))

theorem Line.breakdown (h : Line p d) (s : ℕ) :
    ordinary p s + d s = 6*s + 4*p*base (2*p) s + roundUp (d p) p s + center p d s := by
  have := (h.range s).2
  unfold ordinary commonPrice
  omega

theorem Line.tight_test (h : Line p d) (s : ℕ) :
    ordinary p s+d s ≤ slope p*s+roundUp (d p) p s ↔ 2*p ∣ s := by
  constructor
  · intro he
    rw [h.breakdown,slope,add_mul,mul_assoc (4*p)] at he
    by_contra hn
    have hp := h.pos
    have := Nat.mul_lt_mul_of_pos_left (base_strict _ _ hn (by omega))
      (by omega : 0 < 4*p)
    omega
  · intro hs
    rw [ordinary_eq hs,h.at_multiple (dvd_trans (dvd_mul_left p 2) hs)]

theorem Line.scales (h : Line p d) (hc : ∀ s, foldPrice G s = ordinary p s+d s)
    (hv : fracChromaticNumber G = slope p + (d p:ℝ)/p) (s : ℕ) :
    TightFold G s ↔ 2*p ∣ s := by
  rw [foldPrice.tight_iff,hc,hv,add_mul]
  have hp : (0:ℝ) < p := by exact_mod_cast h.pos
  constructor
  · intro he
    apply (h.tight_test s).mp
    have hu : (d p:ℝ)*s ≤ p*(roundUp (d p) p s:ℝ) :=
      by exact_mod_cast (rounded h.pos).mp le_rfl
    have hu' : (d p:ℝ)/p*s ≤ roundUp (d p) p s := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ (p:ℝ)]
      exact hu
    exact_mod_cast he.trans_le (add_le_add le_rfl hu')
  rintro ⟨k,rfl⟩
  rw [ordinary_eq (dvd_mul_right ..),mul_comm 2 p,mul_assoc p,h.mul]
  push_cast
  field_simp

theorem Exact.scales (h : Exact p a b G x y) (s : ℕ) :
    (TightFold G s ↔ 2*p ∣ s) ∧ (TightFold (G ⊔ edge x y) s ↔ 2*p ∣ s) ∧
      (TightFold (identify G x y) s ↔ 2*p ∣ s) := by
  obtain ⟨he,hf⟩ := h.pair.gains h.schedule
  rw [h.value] at he hf
  exact ⟨(Line.zero h.schedule.pos).scales
      (fun t => by simpa using h.price t) (by simpa using h.value) s,
    h.schedule.first.scales (fun t => by rw [h.pair.joined,h.price]) he s,
    h.schedule.second.scales (fun t => by rw [h.pair.merged,h.price]) hf s⟩

end FracDenom.Changes
