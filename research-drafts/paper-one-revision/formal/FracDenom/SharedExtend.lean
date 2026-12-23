/-
Each active ordered pair tests disjointness of the corresponding
rows, including a diagonal request. With disjoint controls one
choice of the two private outputs passes every possible test.
-/
import FracDenom.SharedLocal

open SimpleGraph Finset
namespace FracDenom.Shared
open Rings Diagram Tables Bouquet

variable {V M Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {p k s : ℕ}

def Pass (T : Finset (M × M)) (X : M → Finset Ω) :=
  ∀ e ∈ T, Disjoint (X e.1) (X e.2)

namespace Gate
variable (A : Gate V p k) (T : Finset (M × M))

theorem lists (hn : p*s ≤ k*Fintype.card Ω)
    (Y : Bool → Finset Ω) (hy : ∀ b, (Y b).card = s)
    (X : M → Option Bool → Finset Ω) (hx : ∀ i t, (X i t).card = s)
    (hs : (∀ i t, X i t = X i none) ∨ Disjoint (Y false) (Y true))
    (hd : ∀ e ∈ T, Disjoint (X e.1 (some false)) (X e.2 (some true))) :
    ∃ f : Fold (A.run T) Ω s, (∀ b, f.colors (.inl b) = Y b) ∧
      ∀ i t, f.colors (A.row i t) = X i t := by
  let Z (i : M) := Sum.elim Y (X i)
  have he (i) : (∀ o, unanimous (membership (Z i) o)) ∨
      Disjoint (Z i (.inl false)) (Z i (.inl true)) := by
    rcases hs with h|h
    · exact Or.inl fun o t => by simp only [membership,Z,Sum.elim_inr,h i t]; rfl
    · exact Or.inr h
  have hz (i) (t : Port) : (Z i t).card = s := by
    cases t with
    | inl b => exact hy b
    | inr t => exact hx i t
  choose f hf using fun i => A.spec.extend hn (Z i) (hz i) (he i)
  obtain ⟨q,hq,hr⟩ := Bouquet.combine A.G A.inj Y hy f (fun i b => hf i (.inl b))
  have hv (i t) : q.colors (A.row i t) = X i t := (hr _ _).trans (hf i (.inr t))
  refine ⟨⟨q.colors,q.size,?_⟩,hq,hv⟩
  rintro x y (e|⟨j,hj,e⟩)
  · exact q.separate e
  have hh : Disjoint (q.colors (A.key j).1) (q.colors (A.key j).2) := by
    simp only [key,hv]; exact hd j hj
  rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hh
  · exact hh.symm

theorem send (hn : p*s ≤ k*Fintype.card Ω)
    (Y : Bool → Finset Ω) (hy : ∀ b, (Y b).card = s)
    (X : M → Finset Ω) (hx : ∀ i, (X i).card = s)
    (hd : Pass T X ∨ Disjoint (Y false) (Y true)) :
    ∃ f : Fold (A.run T) Ω s, (∀ b, f.colors (.inl b) = Y b) ∧
      ∀ i, f.colors (A.row i none) = X i := by
  rcases hd with h|h
  · obtain ⟨f,hf,he⟩ := A.lists T hn Y hy (fun i _ => X i) (fun i _ => hx i)
      (Or.inl (fun _ _ => rfl)) h
    exact ⟨f,hf,fun i => he i none⟩
  · let Z (i : M) (t : Option Bool) := t.elim (X i) Y
    have hz (i t) : (Z i t).card = s := by
      cases t with
      | none => exact hx i
      | some b => exact hy b
    obtain ⟨f,hf,he⟩ := A.lists T hn Y hy Z hz (Or.inr h) (fun _ _ => h)
    exact ⟨f,hf,fun i => he i none⟩

theorem read (hn : p*s = k*Fintype.card Ω) (f : Fold (A.run T) Ω s)
    (he : f.colors (.inl false) = f.colors (.inl true)) :
    Pass T (fun i => f.colors (A.row i none)) := by
  have hv (i t) : f.colors (A.row i t) = f.colors (A.row i none) := by
    let q := f.pull (put A.control i) (fun x y e => Or.inl ⟨i,x,y,e,rfl,rfl⟩)
    have hu : q.colors (A.control false) = q.colors (A.control true) := by
      change f.colors (put _ i _) = f.colors (put _ i _)
      rwa [joint A.inj,joint A.inj]
    ext o
    have hh := Bool.eq_iff_iff.mp (A.spec.check hn q hu o t)
    simp only [membership,decide_eq_true_eq] at hh
    exact hh
  intro e hd
  dsimp only
  rw [← hv _ (some false),← hv _ (some true)]
  exact f.separate (Or.inr ⟨e,hd,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,A.separated _⟩⟩)

end Gate
end FracDenom.Shared
