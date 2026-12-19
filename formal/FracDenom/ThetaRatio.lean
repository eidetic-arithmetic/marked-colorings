/-
The two bounds agree at three. Above three the excess over nine
quarters is sandwiched between explicit functions of the old excess.
-/
import FracDenom.ThetaLift
import FracDenom.Reach

open Finset SimpleGraph
namespace FracDenom.Theta

variable {V : Type} {G : SimpleGraph V} {t : Slots V} {s n : ℕ}

theorem project (h : HasFold (net G t) s n) : HasFold G (12*s-5*n) n := by
  classical
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := h
  obtain ⟨g,_⟩ := extract f hn
  exact ⟨Ω,i,hn,⟨g⟩⟩

variable [Fintype V]

theorem triple_fold (ht : Assigned G t) (h : HasFold G s n) (hs : 3*s ≤ n) :
    HasFold (net G t) (n+s) (3*n) := by
  classical
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := h
  obtain ⟨g,_⟩ := lift f hn hs ht
  exact ⟨Ω × Label,inferInstance,by rw [Fintype.card_prod,Fintype.card_fin,hn,mul_comm],⟨g⟩⟩

theorem sandwich (ht : Assigned G t) (s : ℕ) :
    (HasFold G s (3*s) → HasFold (net G t) (4*s) (9*s)) ∧
    (HasFold (net G t) (4*s) (9*s) → HasFold G (3*s) (9*s)) := by
  exact ⟨fun h => by simpa only [show 3*s+s = 4*s by omega,show 3*(3*s) = 9*s by omega]
    using triple_fold ht h le_rfl,fun h => by
      simpa only [show 12*(4*s)-5*(9*s) = 3*s by omega] using project h⟩

variable [DecidableEq V]

theorem nonneg (G : SimpleGraph V) : 0 ≤ fracChromaticNumber G := by
  obtain ⟨f,h⟩ := exists_optimal G
  exact h ▸ f.weight_nonneg

theorem upper (ht : Assigned G t) :
    fracChromaticNumber (net G t) ≤ max (9/4) (3*fracChromaticNumber G/(fracChromaticNumber G+1)) := by
  obtain ⟨s,hs,⟨n,h,he⟩,_⟩ := small_tight_fold G
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rcases le_total n (3*s) with hn|hn
  · have h' := (sandwich ht s).1 (h.pad hn)
    apply le_max_of_le_left
    refine (h'.ratio (by omega)).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · apply le_max_of_le_right
    refine ((triple_fold ht h hn).ratio (by omega)).trans ?_
    have := nonneg G
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity),he]
    exact le_of_eq (by ring)

theorem coefficient {s n : ℕ} (h : HasFold G (12*s-5*n) n) :
    fracChromaticNumber G * (12*(s:ℝ)-5*n) ≤ n := by
  have hg := nonneg G
  by_cases hh : 5*n ≤ 12*s
  · by_cases hz : 12*s-5*n = 0
    · have he : 12*(s:ℝ) = 5*n := by exact_mod_cast (show 12*s = 5*n by omega)
      rw [he,sub_self,mul_zero]
      positivity
    · have he := (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)).mp
        (h.ratio (Nat.pos_of_ne_zero hz))
      push_cast [Nat.cast_sub hh] at he
      exact he
  · have he : 12*(s:ℝ) ≤ 5*n := by exact_mod_cast (show 12*s ≤ 5*n by omega)
    exact (mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr he)).trans (by positivity)

variable [Nonempty V]

theorem lower (G : SimpleGraph V) (t : Slots V) :
    max (9/4) (12*fracChromaticNumber G/(5*fracChromaticNumber G+1)) ≤
      fracChromaticNumber (net G t) := by
  classical
  obtain ⟨s,hs,⟨n,h,he⟩,_⟩ := small_tight_fold (net G t)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hg := nonneg G
  have h' := coefficient (project h)
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := h
  have h₁ : 9*(s:ℝ) ≤ 4*n := by exact_mod_cast nine f hn
  refine max_le ?_ ?_
  · apply le_of_mul_le_mul_right _ hs'
    linarith
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hs'
    rw [he] at h'
    linarith

theorem threshold (ht : Assigned G t) :
    fracChromaticNumber (net G t) = 9/4 ↔ fracChromaticNumber G ≤ 3 := by
  have hg := nonneg G
  have hl := lower G t
  constructor
  · intro he
    have h := (le_max_right _ _).trans (hl.trans_eq he)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  · intro h
    refine le_antisymm ((upper ht).trans (max_le le_rfl ?_)) ((le_max_left _ _).trans hl)
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem excess (ht : Assigned G t) {e : ℝ} (he : 0 ≤ e) (h : fracChromaticNumber G = 3+e) :
    3*e/(4*(16+5*e)) ≤ fracChromaticNumber (net G t) - 9/4 ∧
    fracChromaticNumber (net G t) - 9/4 ≤ 3*e/(4*(4+e)) := by
  have a := (le_max_right _ _).trans (lower G t)
  have b := upper ht
  rw [h] at a b
  constructor
  · apply le_trans _ (sub_le_sub_right a (9/4))
    apply le_of_eq
    field_simp
    ring
  · apply le_trans (sub_le_sub_right b (9/4))
    rw [sub_le_iff_le_add]
    refine max_le (le_add_of_nonneg_left (by positivity)) ?_
    apply le_of_eq
    field_simp
    ring

end FracDenom.Theta
