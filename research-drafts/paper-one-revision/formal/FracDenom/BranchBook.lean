/-
Run all comparisons with one sample. Size is additive in the rows.
-/
import FracDenom.BranchRow
import FracDenom.BranchCharge

open SimpleGraph Finset
namespace FracDenom.Branch
noncomputable section

variable {W Ω : Type} {s d : ℕ}

structure Book (W : Type) where
  I : Type
  fin : Fintype I
  dec : DecidableEq I
  row : I → Row W

attribute [instance] Book.fin Book.dec

namespace Book

variable (K : Book W)

def Good (σ : Fin s → W → Bool) := ∀ i, (K.row i).Good σ
def Small (d : ℕ) := ∀ i, (K.row i).Small d
def cost := ∑ i, (3*(K.row i).n+1)

variable [DecidableEq W]

def forest := Wood.together fun i => (K.row i).wood

theorem bounded (h : K.Small d) : K.forest.Bounded (d+3) :=
  Wood.bounded _ fun i => (K.row i).bounded (h i)

theorem count : Fintype.card K.forest.X = K.cost := by
  rw [forest,Wood.size,cost]
  exact sum_congr rfl fun i _ => (K.row i).count

abbrev Site := K.forest.Site

def graph := K.forest.graph (bank W)

def head : K.Site := Sum.inl (first W)
def mark (w : W) : K.Site := Sum.inl (flag w true)

theorem missing (w : W) : ¬ K.graph.Adj K.head (K.mark w) := absent w true

theorem connected : K.graph.Connected := K.forest.connected _ (linked W)

theorem check [Fintype Ω] [DecidableEq Ω] (hn : Fintype.card Ω = 3*s)
    {f : Fold (bank W) Ω s} {σ : Fin s → W → Bool} (h : Sample f σ) :
    K.forest.Accepts f.colors s ↔ K.Good σ := by
  rw [forest,Wood.separate,Good]
  exact forall_congr' fun i => (K.row i).check hn h

theorem inspect [Fintype Ω] [DecidableEq Ω] (hn : Fintype.card Ω = 3*s)
    (f : Fold K.graph Ω s) :
    ∃ σ : Fin s → W → Bool, K.Good σ ∧ Sample (Wood.restrict f) σ ∧
      ∀ w, f.joint K.head (K.mark w) = (univ.filter fun i => σ i w = true).card := by
  obtain ⟨σ,h⟩ := sample hn (Wood.restrict f)
  exact ⟨σ,(K.check hn h).mp (Wood.accepts f),h,h.count⟩

theorem write {σ : Fin s → W → Bool} (h : K.Good σ) :
    ∃ f : Fold K.graph (Fin s × Fin 3) s, Sample (Wood.restrict f) σ ∧
      ∀ w, f.joint K.head (K.mark w) = (univ.filter fun i => σ i w = true).card := by
  obtain ⟨f,hf⟩ := encode σ
  have hn : Fintype.card (Fin s × Fin 3) = 3*s := by simp [mul_comm]
  obtain ⟨u,hu⟩ := Wood.extend f ((K.check hn hf).mpr h)
  have he : (Wood.restrict u).colors = f.colors := funext fun a => (hu a).symm
  have hs : Sample (Wood.restrict u) σ := by
    unfold Sample
    rw [he]
    exact hf
  exact ⟨u,hs,hs.count⟩

end Book
end
end FracDenom.Branch
