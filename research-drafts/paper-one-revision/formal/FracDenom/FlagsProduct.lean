/-
The chromatic lower bound for a product of Kneser graphs of different sizes.
-/
import FracDenom.FlagsObstruction
import FracDenom.ProductSpace

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}
variable {b : Bool} {p : ℕ → ℕ} {a d D : ℕ} {I : Type} {P : I → Palettes.Layer a d}

def picks (P : I → Palettes.Layer a d) (X : Finset Letter) (b : Bool) (v : Palettes.Point P) :=
  ∀ i, ∀ x ∈ (v i).val, (x.val,b) ∈ X

theorem Run.pick (h : Run X b k p) (hx : Face (m+2*D) X) (ht : 2*D ≤ k+1)
    (hi : ∀ i, (P i).s ≤ D) (hp : ∀ i, m+2*(P i).s ≤ (P i).n) :
    ∃ v, picks P X b v := by
  have hl (i) (j : Fin (P i).s) : 2*j.val < k := by
    have := hi i
    omega
  have hn (i) (j : Fin (P i).s) : p (2*j.val) < (P i).n := by
    have := h.limit hx (hl i j)
    have := hp i
    omega
  let y (i) (j : Fin (P i).s) : Fin (P i).n := ⟨p (2*j.val),hn i j⟩
  have he (i) : Function.Injective (y i) := by
    intro j l h'
    have hv : p (2*j.val) = p (2*l.val) := congrArg Fin.val h'
    apply Fin.ext
    rcases le_total j.val l.val with hu|hu
    · have := h.gap (2*j.val) (2*l.val) (by omega) (hl _ l)
      omega
    have := h.gap (2*l.val) (2*j.val) (by omega) (hl _ j)
    omega
  refine ⟨fun i => ⟨univ.image (y i),by rw [card_image_of_injective _ (he _),card_univ,Fintype.card_fin]⟩,?_⟩
  intro i x hu
  obtain ⟨j,-,rfl⟩ := mem_image.mp hu
  change (p (2*j.val),b) ∈ X
  simpa only [dye_even] using h.hit _ (hl i j)

theorem product [Fintype I] [Nonempty I] (hp : ∀ i, m+2*(P i).s ≤ (P i).n)
    (C : Palettes.Point P → Fin (m+1)) : ∃ u v, Palettes.Apart P u v ∧ C u = C v := by
  classical
  let S := Finset.univ.image (fun i => (P i).s)
  have hs : S.Nonempty := univ_nonempty.image _
  let D := S.max' hs
  have hi (i) : (P i).s ≤ D := le_max' S _ (mem_image_of_mem (fun j => (P j).s) (mem_univ i))
  obtain ⟨i⟩ := ‹Nonempty I›
  by_contra! h
  refine Test.impossible (C := C) (P := picks P) (D := D)
    ⟨(P i).pos.trans_le (hi i),?_,?_,?_⟩
  · intro X b k p hx hu ht
    exact hu.pick hx ht hi hp
  · intro X b v hu j x hx
    simpa [flip] using hu j x hx
  intro X Y b u v hx hy hu hv
  apply h u v
  intro j
  apply Finset.disjoint_left.mpr
  intro x h1 h2
  exact hx.safe _ (hu _ x h1) (hy (hv _ x h2))

end FracDenom.Flags
