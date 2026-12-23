/-
A full set of cyclic shifts, available on any finite alphabet.
-/
import FracDenom.ControllerCompress

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


structure Rotor (I : Type) where
  shift : I → Equiv.Perm I
  origin : I
  unit : shift origin = Equiv.refl I
  unique : ∀ a b : I, ∃ r, ∀ z, shift z a = b ↔ z=r

omit [Fintype I] in
theorem Rotor.inverse (R : Rotor I) (a b : I) :
    ∃ r, ∀ z, (R.shift z).symm a = b ↔ z=r := by
  obtain ⟨r,h⟩ := R.unique b a
  exact ⟨r,fun z => by rw [Equiv.symm_apply_eq,eq_comm,h z]⟩

theorem rotor (hc : 3 ≤ Fintype.card I) : Nonempty (Rotor I) := by
  let n := Fintype.card I
  let _ : NeZero n := ⟨by unfold n; omega⟩
  let e : I ≃ ZMod n := Fintype.equivOfCardEq (by rw [ZMod.card])
  let S := fun x => e.trans ((Equiv.addRight (e x)).trans e.symm)
  refine ⟨S,e.symm 0,?_,?_⟩
  · ext a
    simp [S]
  intro a b
  refine ⟨e.symm (e b - e a),fun z => ?_⟩
  rw [← e.injective.eq_iff (a:=S z a),← e.injective.eq_iff (a:=z)]
  simp [S,eq_sub_iff_add_eq,add_comm]

end FracDenom.Controller
