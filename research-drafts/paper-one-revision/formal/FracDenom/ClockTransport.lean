/-
Rigidity of nearly full independent sets on arbitrary finite products, even with the extra odd cycle.
-/
import FracDenom.ClockRead

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}
variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}
variable {x : Option I → ℕ}
variable [DecidableEq I]

variable {e : Slot h (D k) ≃ Name h (D k)} {q : Color h}

theorem Transversal.stable (u : Transversal A) (hc : Maps C) (hr : Legal R) (l : I) :
    Stable (fun B => Chosen (vary A C (Function.update R l B) k) e q) := by
  refine ⟨u.wide,?_⟩
  intro B F hb hf hd
  obtain ⟨j,hj⟩ := hd
  have same (i) (hi : B i = F i) (X : ListAt h (D k)) :
      vary A C (Function.update R l B) k i X ↔ vary A C (Function.update R l F) k i X := by
    unfold vary
    rw [row_edit,row_edit,hi]
  constructor
  · intro hh
    exact hh.stable (u.test hc (hr.edit hf) k) ⟨j,fun i hi hk => same i (hj _ hi hk)⟩
  intro hh
  exact hh.stable (u.test hc (hr.edit hb) k) ⟨j,fun i hi hk X => (same i (hj _ hi hk) X).symm⟩

theorem Transversal.travel (u : Transversal A) (hc : Maps C)
    (hh : Chosen (vary A C (initial h D x) k) e q) (Y : Tuples h D) (s : Finset I) :
    ∃ R, Legal R ∧ Chosen (vary A C R k) e q ∧
      (∀ l ∈ s, R l 0 = Y l) ∧ (∀ l ∉ s, R l = initial h D x l) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,legal u.wide D x,hh,by simp,fun _ _ => rfl⟩
  | @insert l s hl ih =>
    obtain ⟨R,hr,hf,hin,hout⟩ := ih
    have he : Function.update R l (panel 1 (x (some l))) = R :=
      (congrArg (Function.update R l) (hout l hl).symm).trans (Function.update_eq_self _ _)
    obtain ⟨B,hb,hY,hv⟩ := (u.stable (k := k) (e := e) (q := q) hc hr l).prescribe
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
theorem Transversal.star [Fintype I] (u : Transversal A) :
    ∃ k, ∃ x : Name h (D k), ∀ y X, A y X ↔ x ∈ (X k).val := by
  classical
  obtain ⟨k,t,e,q,hh⟩ := u.detect
  refine ⟨k,e (.inl q),fun y X => ?_⟩
  obtain ⟨z,hz⟩ := smaller_onto u.wide 0 y
  have hv := (u.extra (legal u.wide D t) (t none) z).mp hh
  obtain ⟨R,hr,hf,he,_⟩ := u.travel (smaller_maps u.wide z) hv X univ
  have hm : row R 0 = X := funext fun j => he j (mem_univ _)
  have hu := hf.rule (u.test (smaller_maps u.wide z) hr k) 0 (X k)
  rwa [vary,hz,hm,Function.update_eq_self] at hu

end FracDenom.OddPal
