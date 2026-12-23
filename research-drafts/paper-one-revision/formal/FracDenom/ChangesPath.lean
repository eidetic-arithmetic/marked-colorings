/-
The two slopes in the lower bound are ordinary paths of
lengths two and three. No separate equality gadget is needed.
-/
import FracDenom.ChangesLayers
import FracDenom.LadderLines

open Finset SimpleGraph
namespace FracDenom.Changes
open Swing

variable {s z n m : ℕ}

theorem path_fill (h : 2*s ≤ n) (hz : z ≤ s)
    (hh : ∀ A B : Finset (Fin n), A.card = s → B.card = s → (A ∩ B).card = z →
      Ladder.Trip (Ladder.Link s) m A B) :
    pairCount (pathGraph (m+1)) 0 (Fin.last m) s n z := by
  have hn : 2*s ≤ Fintype.card (Fin n) := by simpa
  obtain ⟨A,_,ha,-,-⟩ := Distant.two_sets hn
  obtain ⟨B,hb,hj⟩ := target_of_size A ha hn hz
  obtain ⟨f,hl,hr,hs,hd⟩ := Ladder.line_data (hh A B ha hb hj) ha
  let u : Fold (pathGraph (m+1)) (Fin n) s := {
    colors i := f i.val
    size i := hs i.val (Nat.le_of_lt_succ i.isLt)
    separate := by
      intro i j he
      rcases pathGraph_adj.mp he with h | h
      · rw [← h]; exact hd _ (by omega)
      · rw [← h]; exact (hd _ (by omega)).symm }
  exact ⟨_,inferInstance,inferInstance,u,Fintype.card_fin _,fun _ => by
    change (f 0 ∩ f m).card = z
    rw [hl,hr,hj]⟩

theorem lower_path :
    Law (pathGraph 3) 0 (Fin.last 2) (fun s z => 3*s-z) := by
  intro s z n
  dsimp only
  constructor
  · rintro ⟨A,i,j,f,hn,he⟩
    have hj : f.joint 0 (Fin.last 2) = z := he ()
    have h1 := f.separate (show (pathGraph 3).Adj 1 0 from by decide)
    have h2 := f.separate (show (pathGraph 3).Adj 1 (Fin.last 2) from by decide)
    have h := card_le_univ (f.colors 1 ∪ (f.colors 0 ∪ f.colors (Fin.last 2)))
    rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h1,h2⟩),f.size,hn] at h
    have hu := card_union_add_card_inter (f.colors 0) (f.colors (Fin.last 2))
    rw [f.size,f.size] at hu
    exact ⟨hj.symm.trans_le (f.joint_le ..),by unfold Fold.joint at hj; omega⟩
  rintro ⟨hz,h⟩
  apply path_fill (by omega) hz
  intro A B ha hb hj
  exact Ladder.even_line (m := 1) (d := n-2*s) (by simp; omega) ha hb (by omega)

theorem upper_path :
    Law (pathGraph 4) 0 (Fin.last 3) (fun s z => 2*s+z) := by
  intro s z n
  dsimp only
  constructor
  · rintro ⟨A,i,j,f,hn,he⟩
    have hj : f.joint 0 (Fin.last 3) = z := he ()
    have h1 := f.separate (show (pathGraph 4).Adj 1 0 from by decide)
    have h2 := f.separate (show (pathGraph 4).Adj 2 (Fin.last 3) from by decide)
    have h3 := f.separate (show (pathGraph 4).Adj 1 2 from by decide)
    have h := card_le_univ ((f.colors 1 ∪ f.colors 2) ∪ (f.colors 0 ∩ f.colors (Fin.last 3)))
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨h1.mono_right inter_subset_left,h2.mono_right inter_subset_right⟩),
      card_union_of_disjoint h3,f.size,f.size,hn] at h
    exact ⟨hj.symm.trans_le (f.joint_le ..),by unfold Fold.joint at hj; omega⟩
  rintro ⟨hz,h⟩
  apply path_fill (by omega) hz
  intro A B ha hb hj
  exact Ladder.odd_line (m := 1) (d := n-2*s) (by simp; omega) ha hb (by omega)

theorem two : Cost (fun s z => 3*s-z) :=
  ⟨_,inferInstance,_,_,_,connected_pathGraph_add_one 2,by decide,lower_path⟩

theorem three : Cost (fun s z => 2*s+z) :=
  ⟨_,inferInstance,_,_,_,connected_pathGraph_add_one 3,by decide,upper_path⟩

end FracDenom.Changes
