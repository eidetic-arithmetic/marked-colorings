/-
In a product the winding coordinate reads a star against all possible inputs in the other coordinates.
-/
import FracDenom.OrbitTransport

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}


open Rings (arc)

theorem Transversal.window (u : Transversal A) (w : Color p) :
    Keeps (fun R => ∀ i y, y ∈ extraRows A R i ↔ w ∈ arc p.m y) := by
  intro R S _ hs he hr
  have v := u.rows hs
  apply v.force
  intro i y hi
  obtain ⟨j,hj,ht⟩ := he i
  have hh (z : Color p) : z ∈ extraRows A S j ↔ w ∈ arc p.m z := by
    rw [← hr j z,extra_mem,extra_mem,ht]
  rcases hj with rfl|hj
  · exact (hh y).mp hi
  by_contra hn
  obtain ⟨z,hz,hv⟩ := Rings.port p.right y w hn
  have hm := (hh z).mpr hv
  rcases hj with rfl|rfl
  · exact v.1 (edges _) _ hi _ hm hz
  exact v.1 (edges _) _ hm _ hi hz.symm

theorem Transversal.stable [DecidableEq I] (u : Transversal A) (hc : Maps C)
    (e : Slot p (D k) ≃ Name p (D k)) (q : Color p) :
    Keeps (fun R => Chosen (vary A C R k) e q) := by
  intro R S _ hs he hh
  apply hh.spread (u.test hc hs _)
  intro i
  obtain ⟨j,hj,ht⟩ := he i
  exact ⟨j,hj,fun _ => by rw [vary,vary,ht]⟩

theorem reached (y : Color p) : ∃ z, pivot p z 0 = y := by
  refine ⟨0+(y-pivot p 0 0).val*p.q,?_⟩
  rw [pivot_laps,ZMod.natCast_zmod_val,add_sub_cancel]

theorem Transversal.star [Fintype I] (u : Transversal A) :
    (∃ w, ∀ y X, A y X ↔ w ∈ arc p.m y) ∨
    ∃ k, ∃ x : Name p (D k), ∀ y X, A y X ↔ x ∈ (X k).val := by
  classical
  rcases u.detect with ⟨t,w,hh⟩|⟨k,t,e,q,hh⟩
  · refine Or.inl ⟨w,fun y X => ?_⟩
    obtain ⟨R,_,hf,he⟩ := (u.window w).all hh X
    rw [← hf 0 y,extra_mem,he]
  refine Or.inr ⟨k,e (.inl q),fun y X => ?_⟩
  obtain ⟨z,hz⟩ := reached y
  have hv := (u.extra (legal u.wide D t) (t none) z).mp hh
  obtain ⟨R,hr,hf,hm⟩ := (u.stable (pivot_maps p z) e q).all hv X
  have hu := hf.rule (u.test (pivot_maps p z) hr k) 0 (X k)
  rwa [vary,hz,hm,Function.update_eq_self] at hu

end FracDenom.Orbit
