/-
A family of common-row conditions cannot have exactly one failure at each active frame.
-/
import FracDenom.ControllerTurn

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


omit [Fintype X] in
theorem blank (D : Rotor I) (hc : 3 ≤ Fintype.card I) (H : I → Frame X I → Prop)
    (rule : ∀ i, (∃ f, H i f) → ∃ M, ∀ f, H i f ↔ SameRow M f)
    (hit : ∀ f, Thick (fun i => H i f)) : ∃ i, ∀ f, ¬H i f := by
  by_contra! e
  choose Z hz using fun i => rule i (e i)
  obtain ⟨f,hf⟩ := e D.origin
  obtain ⟨j,hj⟩ := hit f ⟨D.origin,hf⟩
  have h₁ := (hz D.origin f).mp hf
  have h₂ : ¬SameRow (Z j) f := fun h => (hj j).mp ((hz j f).mpr h) rfl
  obtain ⟨g,S,a,b,_,m,n,q⟩ := pack hc h₁ h₂
  obtain ⟨l,h⟩ := D.unique a b
  let A := fun i k => H i (turn g S (D.shift k))
  have th (i : I) : Thin (A i) := by
    have he : A i = (fun k => SameRow (Z i) (turn g S (D.shift k))) :=
      funext fun k => propext (hz i _)
    rw [he]
    exact thin D _ _ _
  have r : A D.origin D.origin := by
    unfold A
    rw [D.unit,Merger.identity]
    exact (hz _ _).mpr m
  have s : A j l := (hz j _).mpr (q _ ((h l).mpr rfl))
  have u := (rigidity hc A th (fun _ => hit _) ⟨D.origin,r⟩ ⟨j,s⟩ j).mpr s
  unfold A at u
  rw [D.unit,Merger.identity] at u
  exact n ((hz _ _).mp u)

end FracDenom.Controller
