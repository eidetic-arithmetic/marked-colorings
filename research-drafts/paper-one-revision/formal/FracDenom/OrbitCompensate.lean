/-
Balanced supply for every nonprimary demand, even when many primary prices have been raised.
-/
import FracDenom.OrbitReserve

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}


theorem compensate (w : Reserve p D L) (E : Finset ℕ) (hs : s ≤ L)
    (hn : p.q*s < p.h*n) (he : ∀ a, s ≠ fold p a) (hk : D k = 0) :
    Supply p D E s n (save s k) := by
  induction s using Nat.strong_induction_on generalizing n k with
  | ind s ih =>
    by_cases ht : s < p.m
    · exact opening D E k ht hn
    obtain ⟨ht',hm,hr⟩ := remainder hn he (le_of_not_gt ht)
    have hf : fold p 0 = p.m := by simp [fold]
    obtain ⟨l,hl,hkl,-⟩ := w.choose 0 (by omega) k k hk hk
    have hp : Supply p D E p.m p.n (owe p.m l) :=
      primary E hl hf.symm (by rw [p.gap]; omega)
    have hh : Supply p D E (p.m+(s-p.m)) (p.n+(n-p.n)) (save (p.m+(s-p.m)) k) := by
      by_cases hv : ∃ a, s-p.m = fold p a
      · obtain ⟨a,ha⟩ := hv
        obtain ⟨j,hj,hlj,hkj⟩ := w.choose a (by omega) l k hl hk
        exact cancel_other hp hkl (primary E hj ha hr) hlj hkj
      push Not at hv
      exact cancel_saved hp hkl
        (ih (s-p.m) (by have := p.right.den; omega) (by omega) hr hv hl)
    rwa [Nat.add_sub_of_le ht'.le,Nat.add_sub_of_le hm] at hh

theorem supply_other (w : Reserve p D L) (E : Finset ℕ) (hs : s ≤ L) (hn : p.q*s < p.h*n)
    (he : ∀ a, s ≠ fold p a) : HasFold (trial p D E) s n := by
  obtain ⟨k,hk⟩ := w.first
  apply (compensate w E hs hn he hk).sufficient
  intro u
  unfold save
  split <;> omega

theorem supply_raised (w : Reserve p D L) (E : Finset ℕ) (hs : fold p a ≤ L) :
    HasFold (trial p D E) (fold p a) (size p a+1) := by
  obtain ⟨k,hk⟩ := w.included hs
  rw [← hk]
  exact slack p D E k

theorem fulfill (w : Reserve p D L) (hs : s ≤ L) (hn : p.q*s < p.h*n)
    (he : ∀ a ∈ E, s = fold p a → n ≠ size p a) : HasFold (trial p D E) s n := by
  by_cases ht : ∃ a, s = fold p a
  · obtain ⟨a,rfl⟩ := ht
    have hl := fits.mpr hn
    rw [budget_fold] at hl
    by_cases ha : a ∈ E
    · exact (supply_raised w E hs).pad (Nat.succ_le_of_lt (hl.lt_of_ne (he a ha rfl).symm))
    obtain ⟨k,hk⟩ := w.included hs
    rw [← hk] at hl ha ⊢
    exact (available p k ha).pad hl
  push Not at ht
  exact supply_other w E hs hn ht

end FracDenom.Orbit
