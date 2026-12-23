/-
Add an arbitrary nonnegative vector of weights, including to the all-zero array.
-/
import FracDenom.ControllerRaise

open Finset
namespace FracDenom.Controller


open Witness Merger Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I} {w a b : X}

variable {W H : X → Frame X I → ℕ} {n : ℕ}


theorem Realizes.change (p : Realizes U t W) (e : t=n)
    (h : ∀ y ∈ U, ∀ f, W y f = H y f) : Realizes U n H := by
  subst n
  obtain ⟨Ω,j,F,q,r⟩ := p
  exact ⟨Ω,j,F,q,fun y hy f => (r _ hy _).trans (h y hy f)⟩

theorem Realizes.increase (p : Realizes U t W) (a : X → ℕ) (s : S ⊆ U) :
    Realizes U (t+∑ x ∈ S, a x) (fun y f => W y f + if y ∈ S then a y else 0) := by
  induction S using Finset.induction_on with
  | empty => simpa using p
  | @insert x S hx ih =>
    apply ((ih (insert_subset_iff.mp s).2).more (insert_subset_iff.mp s).1 (a x)).change
    · rw [sum_insert hx]
      omega
    intro y _ f
    by_cases e : y=x
    · simp [e,hx]
    simp [e]

theorem Realizes.fill (p : Realizes U t W) (a : X → ℕ) (e : t + ∑ x ∈ U, a x = n)
    (h : ∀ y ∈ U, ∀ f, W y f + a y = H y f) : Realizes U n H := by
  apply (p.increase a (Subset.refl _)).change e
  intro y hy f
  simpa only [hy,↓reduceIte] using h y hy f

theorem origin (hc : 3 ≤ Fintype.card I) (U : Finset X) :
    Realizes (I:=I) U 0 (fun _ _ => 0) := by
  let Ω := Fin (Fintype.card I-2)
  let F := fun _ : X → I => (∅ : Finset Ω)
  have p : System U 0 F := by
    refine ⟨hc,?_,fun _ => rfl,fun _ _ _ => ?_,fun _ _ _ => rfl⟩
    · simp only [Ω,Fintype.card_fin,mul_zero]; omega
    simp [F]
  refine ⟨Ω,_,F,p,fun y _ f => ?_⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have he : echoes (fun j => F (mix f {y} i j)) = ∅ := by ext; simp [echo_mem,F]
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨i,card_eq_zero.mpr he⟩

end FracDenom.Controller
