/-
Realization from the lists at the two rails. Neighboring rail
lists must be disjoint. Rung interiors then extend independently.
-/
import FracDenom.LadderLines
import FracDenom.LadderRead

open SimpleGraph Finset
namespace FracDenom.Ladder
open Theta (Port)

variable {D k i j d : ℕ} {Ω : Type} [DecidableEq Ω]

def Line (k m : ℕ) (A B : Finset Ω) (f : ℕ → Finset Ω) : Prop :=
  f 0 = A ∧ f m = B ∧ (∀ i ≤ m, (f i).card = k) ∧
    ∀ i < m, Disjoint (f i) (f (i+1))

variable [Fintype Ω]

omit [DecidableEq Ω] [Fintype Ω] in
theorem assemble (L R : ℕ → Finset Ω)
    (hl : ∀ i ≤ 6*D, ∃ f, Line k (span D i) (L i) (R i) f)
    (hs : ∀ i < 6*D, Disjoint (L i) (L (i+1)) ∧ Disjoint (R i) (R (i+1))) :
    ∃ f : Fold (block D) Ω k, ∀ i ≤ 6*D, f.colors (left D i) = L i ∧
      f.colors (right D i) = R i := by
  classical
  choose! F h using hl
  let C (x : Pin D) := F x.row x.col
  have adj (x y : Pin D) (he : (block D).Adj x y) : Disjoint (C x) (C y) := by
    unfold C
    rcases he with ⟨e,e'|e'⟩|⟨e,⟨a,b⟩|⟨a,b⟩⟩
    · rw [e,← e']
      exact (h _ y.hr).2.2.2 _ (by have := y.hc; omega)
    · rw [← e,← e']
      exact ((h _ x.hr).2.2.2 _ (by have := x.hc; omega)).symm
    · rw [a,b,(h _ x.hr).1,(h _ y.hr).1]
      rcases e with e|e
      · rw [← e]; exact (hs _ (by have := y.hr; omega)).1
      · rw [← e]; exact (hs _ (by have := x.hr; omega)).1.symm
    · rw [a,b,(h _ x.hr).2.1,(h _ y.hr).2.1]
      rcases e with e|e
      · rw [← e]; exact (hs _ (by have := y.hr; omega)).2
      · rw [← e]; exact (hs _ (by have := x.hr; omega)).2.symm
  refine ⟨⟨C,fun x => (h _ x.hr).2.2.1 _ x.hc,adj⟩,?_⟩
  intro i hi
  change F (left D i).row (left D i).col = _ ∧ F (right D i).row (right D i).col = _
  rw [left_row hi,right_row hi,left_col,right_col hi]
  exact ⟨(h i hi).1,(h i hi).2.1⟩

theorem weave (X Y U W : ℕ → Finset Ω) (hn : Fintype.card Ω = 2*k+d)
    (he : ∀ i ≤ 3*D, (X i).card = k ∧ (Y i).card = k ∧ k ≤ (X i ∩ Y i).card+D*d)
    (ho : ∀ i < 3*D, (U i).card = k ∧ (W i).card = k ∧ (U i ∩ W i).card ≤ 2*D*d ∧
      Disjoint (X i) (U i) ∧ Disjoint (U i) (X (i+1)) ∧
      Disjoint (Y i) (W i) ∧ Disjoint (W i) (Y (i+1))) :
    ∃ f : Fold (block D) Ω k, ∀ i ≤ 3*D, f.colors (left D (2*i)) = X i ∧
      f.colors (right D (2*i)) = Y i := by
  let L := fun i => if i%2 = 0 then X (i/2) else U (i/2)
  let R := fun i => if i%2 = 0 then Y (i/2) else W (i/2)
  have ev (i) : L (2*i) = X i ∧ R (2*i) = Y i := by simp [L,R]
  have od (i) : L (2*i+1) = U i ∧ R (2*i+1) = W i := by
    simp [L,R,show (2*i+1)/2 = i by omega]
  have hl (i) (hi : i ≤ 6*D) : ∃ f, Line k (span D i) (L i) (R i) f := by
    rcases (show ∃ j, i = 2*j ∨ i = 2*j+1 from ⟨i/2,by omega⟩) with ⟨j,rfl|rfl⟩
    · rw [short,(ev j).1,(ev j).2]
      obtain ⟨a,b,c⟩ := he j (by omega)
      exact line_data (even_line hn a b c) a
    · rw [long,(od j).1,(od j).2,show 4*D+1 = 2*(2*D)+1 by omega]
      obtain ⟨a,b,c,_⟩ := ho j (by omega)
      exact line_data (odd_line hn a b c) a
  have hs (i) (hi : i < 6*D) : Disjoint (L i) (L (i+1)) ∧ Disjoint (R i) (R (i+1)) := by
    rcases (show ∃ j, i = 2*j ∨ i = 2*j+1 from ⟨i/2,by omega⟩) with ⟨j,rfl|rfl⟩
    · rw [(ev j).1,(ev j).2,(od j).1,(od j).2]
      obtain ⟨_,_,_,a,_,b,_⟩ := ho j (by omega)
      exact ⟨a,b⟩
    · rw [(od j).1,(od j).2,show 2*j+1+1 = 2*(j+1) by omega,(ev _).1,(ev _).2]
      obtain ⟨_,_,_,_,a,_,b⟩ := ho j (by omega)
      exact ⟨a,b⟩
  obtain ⟨f,hf⟩ := assemble L R hl hs
  exact ⟨f,fun i hi => ⟨((hf _ (by omega : 2*i ≤ 6*D)).1.trans (ev i).1),
    ((hf _ (by omega : 2*i ≤ 6*D)).2.trans (ev i).2)⟩⟩

end FracDenom.Ladder
