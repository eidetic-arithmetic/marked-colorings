/-
The symbols at one anchor have names. For each name one may prescribe
the entire subset of other marks on which it must occur.
-/
import FracDenom.Fold

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I Ω : Type} {G : SimpleGraph V} {a : V} {b : I → V}
    {m n s t : ℕ} {w : Fin s → I → Bool}

def Direct.freq {W : Type} (σ : Fin s → W → Bool) (w : W) := (univ.filter fun k => σ k w = true).card

def Spells (f : Fold G Ω s) (a : V) (b : I → V) (w : Fin s → I → Bool) : Prop :=
  ∃ e : Fin s → Ω, Function.Injective e ∧ (∀ j, e j ∈ f.colors a) ∧
    ∀ j i, e j ∈ f.colors (b i) ↔ w j i = true

def WordOccurs (G : SimpleGraph V) (a : V) (b : I → V) (w : Fin s → I → Bool) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (f : Fold G Ω s),
    Fintype.card Ω = n ∧ Spells f a b w

namespace Spells
variable [DecidableEq Ω] {f : Fold G Ω s}

lemma image {e : Fin s → Ω} (hin : Function.Injective e) (ha : ∀ j, e j ∈ f.colors a) :
    univ.image e = f.colors a := by
  apply Finset.eq_of_subset_of_card_le (by
    intro u hu
    obtain ⟨j,-,rfl⟩ := mem_image.mp hu; exact ha j)
  rw [Finset.card_image_of_injective _ hin,card_univ,Fintype.card_fin,f.size]

lemma counts (h : Spells f a b w) (i : I) : f.joint a (b i) = Direct.freq w i := by
  obtain ⟨e,hin,ha,he⟩ := h
  have hx : f.colors a ∩ f.colors (b i) = (univ.filter fun j => w j i = true).image e := by
    ext o
    rw [mem_inter,← image hin ha]
    constructor
    · rintro ⟨ho,hb⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ho
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(he j i).mp hb⟩,rfl⟩
    · intro ho
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ho
      exact ⟨mem_image_of_mem _ (mem_univ _),(he j i).mpr (mem_filter.mp hj).2⟩
  rw [Fold.joint,hx,card_image_of_injective _ hin]; rfl

end Spells

theorem WordOccurs.occurs (h : WordOccurs G a b w n) :
    Occurs G a b s n (Direct.freq w) := by
  obtain ⟨A,j,k,f,hA,hf⟩ := h
  exact ⟨A,j,k,f,hA,hf.counts⟩

theorem WordOccurs.pull {U : Type} {H : SimpleGraph U} (r : U → V)
    (hr : ∀ ⦃u v⦄, H.Adj u v → G.Adj (r u) (r v)) (x : U) (y : I → U)
    (h : WordOccurs G (r x) (fun i => r (y i)) w n) : WordOccurs H x y w n := by
  obtain ⟨A,j,k,f,hA,e,hi,ha,hb⟩ := h
  exact ⟨A,j,k,f.pull r hr,hA,e,hi,ha,hb⟩

theorem WordOccurs.restrict {J : Type} (h : WordOccurs G a b w n) (v : J → I) :
    WordOccurs G a (b ∘ v) (fun j => w j ∘ v) n := by
  obtain ⟨A,j,k,f,hA,e,hi,ha,hb⟩ := h
  exact ⟨A,j,k,f,hA,e,hi,ha,fun t i => hb t (v i)⟩

end FracDenom
