/-
Information lower bounds for all programmable hosts. Only real
optimal mass is used. The matching hypothesis converts the number
of switches into an order bound.
-/
import FracDenom.MeterHost
import FracDenom.MeterPrice
import FracDenom.SwitchAntichain

open SimpleGraph

namespace FracDenom.Meter
variable {h u v : ℕ} {A : Type} [Fintype A] [DecidableEq A] {G J : SimpleGraph A} {x y : A}

abbrev Fraction (h : ℕ) :=
  {p : Fin (2^h) × Fin (2^h) // p.1.val ≤ p.2.val ∧ 0 < p.2.val ∧ p.1.val.Coprime p.2.val}

noncomputable def value (p : Fraction h) : ℝ := (p.val.1.val:ℝ)/p.val.2.val

lemma unique : Function.Injective (value (h := h)) := by
  rintro ⟨⟨a,b⟩,_,hb,h1⟩ ⟨⟨c,d⟩,_,hd,h2⟩ e
  change 0 < b.val at hb
  change 0 < d.val at hd
  change (a.val:ℝ)/b.val = (c.val:ℝ)/d.val at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  have he : a.val*d.val = c.val*b.val := by exact_mod_cast e
  have eb : b.val ∣ d.val := h1.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left _ _)
  have ed : d.val ∣ b.val := h2.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
  have he' := Nat.dvd_antisymm eb ed
  rw [he'] at he
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hd he)) (Fin.ext he'))

def Programs (G J : SimpleGraph A) (x y : A) (h : ℕ) :=
  ∀ u v : ℕ, u ≤ v → 0 < v → v < 2^h → ∃ K : SimpleGraph A, K ≤ J ∧
    fracChromaticNumber (G ⊔ K) = 3 ∧ ∀ f : FracColoring (G ⊔ K), f.weight = 3 →
      eventMass f.w {x} {y} = (u:ℝ)/v

theorem Host.programs {p : A → Board.Point} (e : Host h G J x y p) : Programs G J x y h := by
  intro a b ha hb hl
  obtain ⟨K,hK,he⟩ := e.select a b ha hb hl
  exact ⟨K,hK,he.chi hb,he.read⟩

theorem Programs.capacity (e : Programs G J x y h) :
    Fintype.card (Fraction h) ≤ J.edgeSet.ncard.choose (J.edgeSet.ncard/2) := by
  choose K hk hc hm using fun p : Fraction h =>
    e _ _ p.property.1 p.property.2.1 p.val.2.isLt
  exact switch_subgraphs G J x y 3 value unique K hk hc hm

theorem Programs.size (e : Programs G J x y h) (hh : 0 < h) (hd : DegLE J 1) :
    h+1 ≤ J.edgeSet.ncard ∧ 2*(h+1) ≤ Fintype.card A := by
  have hp : 1 < 2^h := one_lt_pow₀ (by decide) hh.ne'
  let v := 2^h-1
  have hv : 0 < v := by unfold v; omega
  have hl : v < 2^h := by unfold v; omega
  choose K hk hc hm using fun i : Fin (2^h) => e i.val v (by unfold v; omega) hv hl
  have hi : Function.Injective (fun i : Fin (2^h) => (i.val:ℝ)/v) := by
    intro a b he
    exact Fin.ext (Nat.cast_injective (div_left_inj₀ (by positivity : (v:ℝ) ≠ 0) |>.mp he))
  have h1 := switch_subgraphs G J x y 3 _ hi K hk hc hm
  rw [Fintype.card_fin] at h1
  have h2 : 0 < J.edgeSet.ncard := by
    by_contra! hf
    rw [show J.edgeSet.ncard = 0 by omega] at h1
    exact hp.not_ge (by simpa using h1)
  have he := h1.trans_lt (Nat.choose_lt_two_pow _ _ h2)
  have ha : h+1 ≤ J.edgeSet.ncard := by
    by_contra! hf
    exact he.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨ha,(Nat.mul_le_mul_left _ ha).trans hd.matching_size⟩

end FracDenom.Meter
