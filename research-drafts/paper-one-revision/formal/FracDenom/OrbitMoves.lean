/-
Every nonconstant one-site change completes or punctures a
full interval. In particular both endpoints have a valid state.
-/
import FracDenom.OrbitDecode

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}

theorem inner_host (hp : 0 < p.h) (hl : k ≠ i) (hr : k ≠ last i)
    (he : (arc p.h i).erase k ⊆ arc p.h j) : j = i :=
  full_host hp (he (mem_erase.mpr ⟨Ne.symm hl,self_mem hp i⟩))
    (he (mem_erase.mpr ⟨Ne.symm hr,end_mem hp i⟩))

theorem Rep.host (v : Rep a A) (hp : 2 ≤ p.h) (he : A ⊆ arc p.h j) :
    j = anchor a ∨ j = anchor a - 1 := by
  cases v with
  | large i =>
    exact Or.inl (full_host (by omega) (he (self_mem (by omega) i)) (he (end_mem (by omega) i)))
  | small => exact short_host hp he
  | inner _ _ _ hl hr => exact Or.inl (inner_host (by omega) hl hr he)

theorem Rep.whole (v : Rep a A) (hp : 0 < p.h) (hc : A.card = p.h) :
    ∃ i, a = full i ∧ A = arc p.h i := by
  have := v.size hp
  have hv : defect a = 0 := by omega
  cases v with
  | large i => exact ⟨i,rfl,rfl⟩
  | small | inner => simp [defect] at hv

theorem Rep.removal (v : Rep b B) (hp : 2 ≤ p.h)
    (hj : j ∈ arc p.h i) (he : B = (arc p.h i).erase j) : Change (full i) b j := by
  have hl : B.card < p.h := by
    rw [he,card_erase_of_mem hj,arc_card (by have := p.left.room; omega)]; omega
  have hv : B ⊆ arc p.h i := he ▸ erase_subset ..
  have drop (k) (hk : k ∈ arc p.h i) (hn : k ∉ B) : j = k := by
    by_contra h
    exact hn (he.symm ▸ mem_erase.mpr ⟨Ne.symm h,hk⟩)
  cases v with
  | large =>
    rw [arc_card (by have := p.left.room; omega)] at hl
    exact (lt_irrefl _ hl).elim
  | small k =>
    rcases short_host hp hv with rfl|rfl
    · rw [drop _ (end_mem (by omega) i) (trimmed (by omega) _)]
      exact .end_out _
    rw [drop _ (self_mem (by omega) _) (front k)]
    exact .front_out _
  | inner k t hm h₁ h₂ =>
    have eh := inner_host (by omega) h₁ h₂ hv
    subst i
    rw [drop _ hm (notMem_erase _ _)]
    exact .remove _ _

end FracDenom.Orbit
