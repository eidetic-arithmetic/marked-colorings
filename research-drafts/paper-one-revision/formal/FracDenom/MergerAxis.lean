/-
The reading is independent of the order of the rows and columns.
-/
import FracDenom.MergerFace

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


theorem echoes_perm (G : I → Finset Ω) (σ : Equiv.Perm I) :
    echoes (fun j => G (σ j)) = echoes G := by
  ext a
  rw [echo_mem,echo_mem]
  constructor
  · rintro ⟨i,j,h,e,u⟩
    exact ⟨_,_,σ.injective.ne h,e,u⟩
  rintro ⟨i,j,h,e,u⟩
  exact ⟨_,_,σ.symm.injective.ne h,by simpa using e,by simpa using u⟩

theorem reorder (G : I → I → Finset Ω) (σ τ : Equiv.Perm I) :
    axis (fun i j => G (σ i) (τ j)) = axis G := by
  unfold axis
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨i,h⟩
    exact ⟨σ i,by simpa only [echoes_perm] using h⟩
  rintro ⟨i,h⟩
  exact ⟨σ.symm i,by simpa only [Equiv.apply_symm_apply,echoes_perm] using h⟩

theorem reindex {G H : I → I → Finset Ω} (σ τ : Equiv.Perm I)
    (e : ∀ i j, G i j = H (σ i) (τ j)) : axis G = axis H := by
  rw [show G = fun i j => H (σ i) (τ j) from funext fun i => funext (e i)]
  exact reorder _ _ _

theorem System.localize (p : System U t F)
    (h : ∀ x ∈ U, x ∈ P ↔ x ∈ Q) : face F f P = face F f Q := by
  unfold face
  congr 1
  funext i j
  apply p.same
  intro x hx
  simp [mix,h x hx]

theorem System.full (p : System U t F) (f : Frame X I) (h : U ⊆ S) :
    face F f S = t := by
  have he := (p.read f S).sum
  have e : (fun i j => F (mix f S j i)) = (fun i j => F (mix f ∅ i j)) := by
    funext i j
    apply p.same
    intro x hx
    simp [mix,h hx]
  change face F f S + axis (fun i j => F (mix f S j i)) = t at he
  rw [e] at he
  change face F f S + face F f ∅ = t at he
  simpa only [p.blank f,add_zero] using he

end FracDenom.Merger
