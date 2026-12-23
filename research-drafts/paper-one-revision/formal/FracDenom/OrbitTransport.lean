/-
Any rule preserved by local agreement of the surrounding lists can be taken to an arbitrary tuple.
-/
import FracDenom.OrbitRead

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}


def Shares (R S : Series p D) := ∀ i, ∃ j, Local i j ∧ row R j = row S j

def Keeps (P : Series p D → Prop) :=
  ∀ ⦃R S⦄, Legal R → Legal S → Shares R S → P R → P S

theorem Shares.symm (h : Shares R S) : Shares S R :=
  fun i => (h i).imp fun _ h => ⟨h.1,h.2.symm⟩

variable [DecidableEq I] {P : Series p D → Prop}

theorem Keeps.stable (h : Keeps P) (hr : Legal R) (k : I) :
    Stable (fun B => P (Function.update R k B)) := by
  refine ⟨p.rank,?_⟩
  intro B F hb hf hd
  have hs : Shares (Function.update R k B) (Function.update R k F) := by
    intro i
    obtain ⟨j,hj,he⟩ := hd i
    exact ⟨j,hj,by rw [row_edit,row_edit,he]⟩
  exact ⟨h (hr.edit hb) (hr.edit hf) hs,h (hr.edit hf) (hr.edit hb) hs.symm⟩

theorem Keeps.travel (h : Keeps P) (hh : P (initial p D x)) (Y : Tuples p D) (s : Finset I) :
    ∃ R, Legal R ∧ P R ∧ (∀ l ∈ s, R l 0 = Y l) ∧
      (∀ l ∉ s, R l = initial p D x l) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,legal p.rank D x,hh,by simp,fun _ _ => rfl⟩
  | @insert l s hl ih =>
    obtain ⟨R,hr,hf,hin,hout⟩ := ih
    have he : Function.update R l (panel 1 (x (some l))) = R :=
      (congrArg (Function.update R l) (hout l hl).symm).trans (Function.update_eq_self _ _)
    obtain ⟨B,hb,hY,hv⟩ := (h.stable hr l).prescribe
      (r := x (some l)) (by rwa [he]) (Y l)
    refine ⟨_,hr.edit hb,hv,?_,?_⟩
    · intro j hj
      by_cases hw : j = l
      · subst j; rwa [Function.update_self]
      rw [Function.update_of_ne hw]
      exact hin j ((mem_insert.mp hj).resolve_left hw)
    intro j hj
    rw [mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1]
    exact hout j hj.2

omit [DecidableEq I] in
theorem Keeps.all [Fintype I] (h : Keeps P) (hh : P (initial p D x)) (Y : Tuples p D) :
    ∃ R, Legal R ∧ P R ∧ row R 0 = Y := by
  classical
  obtain ⟨R,hr,hf,hin,-⟩ := h.travel hh Y univ
  exact ⟨R,hr,hf,funext fun j => hin _ (mem_univ _)⟩

end FracDenom.Orbit
