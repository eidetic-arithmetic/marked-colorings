/-
Use any system on part of an alphabet, allowing identifications.
Both cost and the number of bits in each term can only decrease.
-/
import FracDenom.BranchCompare

open Finset
namespace FracDenom.Branch

variable {U V : Type} {d t s : ℕ} {p : Test U} {R : Rule U}

def restrictTo (f : U → V) (σ : Fin s → V → Bool) (i : Fin s) := σ i ∘ f

def pull (f : U → V) (p : Test U) : Test V := fun a => p (a ∘ f)

theorem tally_pull (f : U → V) (σ : Fin s → V → Bool) (p : Test U) :
    tally σ (pull f p) = tally (restrictTo f σ) p := rfl

theorem Local.pull (h : Local d p) (f : U → V) : Local d (Branch.pull f p) := by
  classical
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S.image f,card_image_le.trans hs,fun a b hab => he _ _ ?_⟩
  exact fun v hv => hab _ (mem_image_of_mem f hv)

theorem Compiles.pull (h : Compiles d t R) (f : U → V) :
    Compiles d t (fun s σ => R s (restrictTo f σ)) := by
  classical
  obtain ⟨K,hk,hc,he⟩ := h
  let L (T : Term U) : Term V := T.image fun x => (f x.1,x.2)
  have hh (T) : hit (L T) = Branch.pull f (hit T) := by
    ext a
    constructor
    · exact fun h x hx => h _ (mem_image.mpr ⟨x,hx,rfl⟩)
    · intro h x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact h _ hy
  let P : Book V := ⟨K.I,inferInstance,inferInstance,fun i =>
    ⟨(K.row i).n,fun j => L ((K.row i).body j)⟩⟩
  refine ⟨P,fun i j => card_image_le.trans (hk i j),hc,fun s σ => ?_⟩
  refine Iff.trans ?_ (he s (restrictTo f σ))
  simp only [Book.Good,P,Row.Good,hh,tally_pull]

theorem Local.zero (h : Local d p) :
    Compiles d (budget d) (fun _ σ => tally σ p = 0) := by
  refine h.not.every.iff fun s σ => ?_
  rw [← tally_all σ (fun a => ¬p a)]
  have := tally_not σ p
  omega

end FracDenom.Branch
