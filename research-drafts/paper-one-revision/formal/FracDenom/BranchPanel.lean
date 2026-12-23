/-
An interface for marked samples and their switches. The same origin
and the same bit lists must work in all positions of the sample.
-/
import FracDenom.BranchFrame
import FracDenom.CanopyPalette

open Finset SimpleGraph
namespace FracDenom.Branch
open Canopy

variable {W U Ω : Type} {s g d : ℕ}

abbrev Rule (W : Type) := ∀ s : ℕ, (Fin s → W → Bool) → Prop

def Silent (A : Set W) (σ : Fin s → W → Bool) := ∀ w ∈ A, ∀ i, σ i w = false

structure Panel (W U : Type) where
  graph : Set W → SimpleGraph U
  root : U
  left : W → U
  right : W → U

namespace Panel

variable (P : Panel W U) {A : Set W}

structure Shows (f : Fold (P.graph A) Ω s) (σ : Fin s → W → Bool) : Prop where
  same : ∀ w, f.colors (P.left w) = f.colors P.root
  bits : ∃ e : Fin s ↪ Ω, univ.map e = f.colors P.root ∧
    ∀ i w, e i ∈ f.colors (P.right w) ↔ σ i w = true

def Sound (R : Rule W) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ} {A : Set W}, Fintype.card Ω = 3*s →
    ∀ f : Fold (P.graph A) Ω s, ∃ σ, R s σ ∧ Silent A σ ∧ P.Shows f σ

def Complete (R : Rule W) :=
  ∀ {s : ℕ} {A : Set W} (σ : Fin s → W → Bool), R s σ → Silent A σ →
    ∃ f : Fold (P.graph A) (Fin s × Fin 3) s, P.Shows f σ

structure Realizes [Fintype U] [DecidableEq U] (R : Rule W) (D g : ℕ) : Prop where
  connected : ∀ A, (P.graph A).Connected
  degree : ∀ A, DegLE (P.graph A) D
  wide : ∀ A, g ≤ (P.graph A).egirth
  lower : ∀ A, 3 ≤ fracChromaticNumber (P.graph A)
  toggle : ∀ A w, P.graph (insert w A) = P.graph A ⊔ edge (P.left w) (P.right w)
  marked : ∀ A w, (P.graph A).Adj (P.left w) (P.right w) ↔ w ∈ A
  apart : ∀ w, P.left w ≠ P.right w
  separate : ∀ w v, P.left w ≠ P.right v
  injective : Function.Injective P.right
  left_injective : Function.Injective P.left
  sound : P.Sound R
  complete : P.Complete R

variable {P} {f : Fold (P.graph A) Ω s} {σ : Fin s → W → Bool}

theorem Shows.read [DecidableEq Ω] (h : P.Shows f σ) (w : W) :
    f.joint (P.left w) (P.right w) = (univ.filter fun i => σ i w = true).card := by
  obtain ⟨e,he,hb⟩ := h.bits
  rw [Fold.joint,h.same,← he,← card_map (f := e) (s := univ.filter fun i => σ i w = true)]
  apply congrArg card
  ext x
  constructor
  · intro hx
    obtain ⟨ha,hc⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,(hb ..).mp hc⟩,rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(hb ..).mpr (mem_filter.mp hi).2⟩

end Panel

namespace Book

variable [DecidableEq W] (K : Book W)

def stage (A : Set W) := K.forest.graph (frame A)

def full := K.stage Set.univ

theorem mono (A : Set W) : K.stage A ≤ K.full := K.forest.mono _ (all_on A)

theorem change_one (A : Set W) (w : W) :
    K.stage (insert w A) = K.stage A ⊔ edge K.head (K.mark w) := by
  rw [stage,stage,more_on,K.forest.plus]
  rfl

theorem contact (A : Set W) (w : W) : (K.stage A).Adj K.head (K.mark w) ↔ w ∈ A := by
  constructor
  · rintro (h|⟨u,hu,e⟩)
    · exact (K.missing w h).elim
    · rcases ((edge_adj ..).mp e).1 with ⟨_,h⟩|⟨h,_⟩
      · have : w = u := by simpa [flag] using h
        exact this.symm ▸ hu
      · exact nomatch h
  · intro hw
    have ne : first W ≠ flag w true := by simp [first,flag]
    exact Or.inr ⟨w,hw,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩⟩

theorem subset (A : Set W) : K.graph ≤ K.stage A :=
  K.forest.mono _ fun _ _ e => Or.inl e

theorem only (A : Set W) {x y : K.Site} (h : (K.stage A).Adj x y) :
    K.graph.Adj x y ∨ ∃ w ∈ A, (edge K.head (K.mark w)).Adj x y := by
  rcases x with x|x <;> rcases y with y|y
  · rcases h with h|⟨w,hw,e⟩
    · exact Or.inl h
    · refine Or.inr ⟨w,hw,?_⟩
      simpa [head,mark,edge_adj] using e
  all_goals exact Or.inl h

end Book
end FracDenom.Branch
