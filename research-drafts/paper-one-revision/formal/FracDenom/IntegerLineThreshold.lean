/-
Strict unit excess at every rational threshold above two.
-/
import FracDenom.IntegerLineBefore
import FracDenom.OrbitIndependence

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}
open Swing Interpolation
variable {q h d L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ} {T : AddSubmonoid ℕ}

theorem implication (hq : 2*h < q) (hd : 0 < h) (ht : 0 < t)
    (hs : ∀ z ∈ H, 0 < z.1 ∧ q*z.1 < h*z.2) (hv : h*n = q*t+1) :
    Entails H t n ↔ (t,n) ∈ H := by
  rcases eq_or_lt_of_le (show 1 ≤ h from hd) with he|he
  · subst h
    simp only [one_mul] at hv hs
    rw [hv]
    exact strict (by omega) ht hs
  exact Orbit.implication hq he (fun _ hx => (hs _ hx).2) hv

theorem gap_before (hc : 3 ≤ c) (hf : Price f) (hu : ∀ i, c*i ≤ f i)
    (ht : 0 < t) (he : f t = c*t+1) (hw : ∀ i, 0 < i → f i = c*i → t < i)
    (hd : c = 3 → f (t+1) ≠ c*(t+1)) : Erasure.Gap f t := by
  apply Orbit.omit_one hf
  intro H hH hl
  have hb : Bounds c H := ⟨hc,fun _ hx => (hH _ hx).1,
    fun x hx => (hu _).trans_eq (hH x hx).2.2.symm⟩
  rw [he] at hl
  have hj (s) (hs : (s,c*s) ∈ H) : f s = c*s := (hH _ hs).2.2.symm
  rcases (before hb ht (fun i hi => hw i (hH _ hi).1 (hj _ hi))).mp hl with hi|⟨h3,hi⟩
  · exact (hH _ hi).2.1 rfl
  exact hd h3 (hj _ hi)

theorem gap_at (hq : 2*h < q) (hd : 0 < h) (hf : Price f)
    (hs : ∀ i, 0 < i → q*i < h*f i) (ht : h*f t = q*t+1) : Erasure.Gap f t := by
  have hp : 0 < t := by
    by_contra! he
    obtain ⟨V,j,G,hg⟩ := hf
    rw [Nat.eq_zero_of_le_zero he,← hg,(foldPrice.series G).zero,mul_zero,mul_zero] at ht
    omega
  apply Orbit.omit_one hf
  intro H hH he
  have hu (z) (hz : z ∈ H) : 0 < z.1 ∧ q*z.1 < h*z.2 := by
    rw [(hH _ hz).2.2]
    exact ⟨(hH _ hz).1,hs _ (hH _ hz).1⟩
  exact (hH _ ((implication hq hd hp hu ht).mp he)).2.1 rfl

theorem independent (hq : 2*h < q) (hd : 0 < h) (hf : Price f)
    (hs : ∀ i, 0 < i → q*i < h*f i) (he : ∀ t ∈ E, h*f t = q*t+1) : Universal f E := by
  refine (Low.unrestricted ..).mpr ⟨?_,hf,fun t ht => gap_at hq hd hf hs (he _ ht)⟩
  have hu := hs 1 Nat.one_pos
  by_contra! hn
  have := Nat.mul_le_mul_left h (show f 1 ≤ 2 by omega)
  omega

end FracDenom.IntegerLine
