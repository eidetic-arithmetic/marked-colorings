/-
Subadditivity on disjoint groups and the lower bound for every frame.
-/
import FracDenom.MergerPeak

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


noncomputable def bill (F : (X → I) → Finset Ω) (f : Frame X I) (P : Finset X) :=
  ∑ x ∈ P, one F x f

noncomputable def ceiling (F : (X → I) → Finset Ω) (P : Finset X) := ∑ x ∈ P, peak F x

omit [Fintype X] in
theorem bill_insert (F : (X → I) → Finset Ω) (f : Frame X I) (h : x ∉ P) :
    bill F f (insert x P) = one F x f + bill F f P := sum_insert h

theorem ceiling_insert (F : (X → I) → Finset Ω) (h : x ∉ P) :
    ceiling F (insert x P) = peak F x + ceiling F P := sum_insert h

theorem bill_le (F : (X → I) → Finset Ω) (f : Frame X I) (P : Finset X) :
    bill F f P ≤ ceiling F P := sum_le_sum fun x _ => below F x f

theorem System.bound (p : System U t F) (f : Frame X I) (P : Finset X) :
    face F f P ≤ bill F f P := by
  induction P using Finset.induction_on with
  | empty => rw [p.blank]; exact Nat.zero_le _
  | @insert x P hx ih =>
    have he := (p.step f (disjoint_singleton_left.mpr hx)).1
    rw [singleton_union] at he
    rw [bill_insert _ _ hx]
    exact he.trans (Nat.add_le_add_left ih _)

theorem System.lower (p : System U t F) (f : Frame X I) : t ≤ bill F f U :=
  (p.full f (Subset.refl U)).symm.le.trans (p.bound f U)

theorem System.rest_sum (p : System U t F) (f : Frame X I) (d : Disjoint P Q)
    (e : P ∪ Q = U) : face F f P + face F f Q = t := by
  have he : face F f Q = face F f Pᶜ := by
    apply p.localize
    intro x hx
    rw [← e,mem_union] at hx
    rw [mem_compl]
    exact ⟨fun h => Finset.disjoint_right.mp d h,fun h => hx.resolve_left h⟩
  rw [he,p.sum]

end FracDenom.Merger
