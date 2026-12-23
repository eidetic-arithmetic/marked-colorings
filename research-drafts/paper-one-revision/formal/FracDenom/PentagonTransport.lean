/-
Hold the inferred letter fixed as the surrounding lists
are prescribed, coordinate by coordinate.
-/
import FracDenom.PentagonDetect

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} {D : I → ℕ} {k l : I} {i j : Site}
variable {R S : Series D} {A : Tuples D → Prop} {x : I → ℕ}
variable [DecidableEq I]
variable {e : Slot (D k) ≃ Name (D k)} {q : Color}

theorem Transversal.stable (h : Transversal A) (hr : Legal R) (l : I) :
    Stable (fun B => Forced (vary A (Function.update R l B) k) e q) := by
  intro B C hb hc hd
  have same (i) (hi : B i = C i) (X : ListAt (D k)) :
      vary A (Function.update R l B) k i X ↔ vary A (Function.update R l C) k i X := by
    unfold vary
    rw [row_edit,row_edit,hi]
  constructor
  · intro hh
    apply Forced.site hh (h.test (hr.edit hc) k)
    exact fun i j hij => (hd i j hij).imp (same i) (same j)
  intro hh
  apply Forced.site hh (h.test (hr.edit hb) k)
  exact fun i j hij => (hd i j hij).imp
    (fun hi X => (same i hi X).symm) (fun hj X => (same j hj X).symm)

theorem Transversal.travel (h : Transversal A)
    (hh : Forced (vary A (initial D x) k) e q) (Y : Tuples D) (s : Finset I) :
    ∃ R, Legal R ∧ Forced (vary A R k) e q ∧
      (∀ l ∈ s, R l 0 = Y l) ∧ (∀ l ∉ s, R l = initial D x l) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,legal D x,hh,by simp,fun _ _ => rfl⟩
  | @insert l s hl ih =>
    obtain ⟨R,hr,hf,hin,hout⟩ := ih
    have he : Function.update R l (panel 1 (x l)) = R :=
      (congrArg (Function.update R l) (hout l hl).symm).trans (Function.update_eq_self _ _)
    obtain ⟨B,hb,hY,hc⟩ := (h.stable (k := k) (e := e) (q := q) hr l).prescribe
      (r := x l) (by rwa [he]) (Y l)
    refine ⟨_,hr.edit hb,hc,?_,?_⟩
    · intro j hj
      by_cases hv : j = l
      · subst j; rwa [Function.update_self]
      rw [Function.update_of_ne hv]
      exact hin j ((mem_insert.mp hj).resolve_left hv)
    intro j hj
    rw [mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1]
    exact hout j hj.2

theorem Transversal.star [Fintype I] (h : Transversal A) :
    ∃ k, ∃ x : Name (D k), ∀ X, A X ↔ x ∈ (X k).val := by
  obtain ⟨k,t,e,q,hh⟩ := h.detect
  refine ⟨k,e (.inl q),fun X => ?_⟩
  obtain ⟨R,hr,hf,he,_⟩ := h.travel hh X univ
  have hv : row R 0 = X := funext fun j => he j (mem_univ _)
  have hu := hf.rule (h.test hr k) 0 (X k)
  rwa [vary,hv,Function.update_eq_self] at hu

end FracDenom.Pentagon
