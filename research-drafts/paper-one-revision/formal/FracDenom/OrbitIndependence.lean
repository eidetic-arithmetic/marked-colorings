/-
An excess-one test can be raised without changing any other budget of a price strictly above the threshold.
-/
import FracDenom.OrbitThreshold
import FracDenom.LowChoices

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings Swing Interpolation
variable {q h n t m s a r k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}


theorem omit_one (hf : Price f)
    (u : ∀ H : Finset (ℕ × ℕ), (∀ z ∈ H, 0 < z.1 ∧ z.1 ≠ t ∧ z.2 = f z.1) →
      ¬ Pentagon.Entails H t (f t)) : Erasure.Gap f t := by
  obtain ⟨r,hr,v⟩ := Erasure.choose_step hf t
  let H := ((Ico 1 (2*r)).erase t).image fun i => (i,f i)
  have hv : ¬ Pentagon.Entails H t (f t) := by
    apply u
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨he,ht⟩ := mem_erase.mp hi
    exact ⟨(mem_Ico.mp ht).1,he,rfl⟩
  by_contra hn
  apply hv
  intro V inst G hu
  rw [← foldPrice.le]
  by_contra! he
  refine hn ⟨_,inst,G,he,fun s hs => v.extend (Erasure.singleton hr) G ?_ s (mt mem_singleton.mp hs)⟩
  intro i hi hl he
  exact (hu (i,f i) (mem_image.mpr ⟨i,mem_erase.mpr
    ⟨mt mem_singleton.mpr he,mem_Ico.mpr ⟨hi,hl⟩⟩,rfl⟩)).bound

theorem gap_at (hq : 2*h < q) (hh : 2 ≤ h) (hf : Price f) (hs : ∀ i, 0 < i → q*i < h*f i)
    (ht : h*f t = q*t+1) : Erasure.Gap f t := by
  apply omit_one hf
  intro H hH
  have hu (z) (hz : z ∈ H) : q*z.1 < h*z.2 := by
    rw [(hH _ hz).2.2]
    exact hs z.1 (hH _ hz).1
  exact fun he => (hH _ ((implication hq hh hu ht).mp he)).2.1 rfl

theorem independent (hq : 2*h < q) (hh : 2 ≤ h) (hf : Price f)
    (hs : ∀ i, 0 < i → q*i < h*f i) (he : ∀ t ∈ E, h*f t = q*t+1) : Universal f E := by
  refine (Low.unrestricted ..).mpr ⟨?_,hf,fun t ht => gap_at hq hh hf hs (he _ ht)⟩
  have hu := hs 1 Nat.one_pos
  by_contra! hn
  have hv := Nat.mul_le_mul_left h (show f 1 ≤ 2 by omega)
  omega

theorem enabled_test (hq : 2*h < q) (hh : 2 ≤ h) (hf : Price f)
    (hs : ∀ i, 0 < i → q*i < h*f i) (ht : h*f t = q*t+1) : Price (bump f t) := by
  have hw := independent (E := {t}) hq hh hf hs (by simpa)
  exact ((Low.criterion ..).mp hw).2.2 _ (mem_singleton_self _)

end FracDenom.Orbit
