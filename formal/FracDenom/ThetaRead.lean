/-
At fold k on 2k+d symbols the two readings in a cell each have
size at least k-d. Both lie in a set of size at most 3d. The
intersection of all four ports is therefore a usable old list.
-/
import FracDenom.ThetaGraph

open Finset SimpleGraph
namespace FracDenom.Theta

variable {V Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {G : SimpleGraph V} {t : Slots V} {k d m : ℕ}

def signal (X : Pin → Finset Ω) := (X 0 ∩ X 1) ∩ (X 3 ∩ X 2)

omit [Fintype Ω] in
theorem signal_le (X : Pin → Finset Ω) (p : Port) : signal X ⊆ X (pin p) := by
  fin_cases p
  · exact inter_subset_left.trans inter_subset_left
  · exact inter_subset_left.trans inter_subset_right
  · exact inter_subset_right.trans inter_subset_right
  · exact inter_subset_right.trans inter_subset_left

def top : block.Walk 0 1 :=
  Walk.cons (show block.Adj 0 6 by decide) (Walk.cons (by decide) Walk.nil)

def bottom : block.Walk 3 2 :=
  Walk.cons (show block.Adj 3 7 by decide) (Walk.cons (by decide) Walk.nil)

def spine : block.Walk 4 5 :=
  Walk.cons (show block.Adj 4 8 by decide)
    (Walk.cons (show block.Adj 8 9 by decide)
      (Walk.cons (show block.Adj 9 10 by decide)
        (Walk.cons (show block.Adj 10 11 by decide)
          (Walk.cons (by decide) Walk.nil))))

theorem block_read (f : Fold block Ω k) (hn : Fintype.card Ω = 2*k+d) :
    k ≤ 4*d ∧ 2*k ≤ (signal f.colors).card + 5*d ∧
    (k = 4*d → (signal f.colors).card = 3*d ∧
      f.colors 0 ∩ f.colors 1 = signal f.colors ∧ f.colors 3 ∩ f.colors 2 = signal f.colors) := by
  have hw (x y : Pin) := Two.necessary (δ := d) (s := k) (G := block) (i := x) (j := y)
    (z := f.joint x y) ⟨Ω,_,_,f,hn,fun _ => rfl⟩
  have ha := (hw 0 1).2.2.1 top (r := 1) rfl
  have hb := (hw 3 2).2.2.1 bottom (r := 1) rfl
  have hc := (hw 4 5).2.2.2 spine (r := 2) rfl
  unfold Fold.joint at ha hb hc
  let A := f.colors 0 ∩ f.colors 1
  let B := f.colors 3 ∩ f.colors 2
  have he : Disjoint (A ∪ B) (f.colors 4 ∪ f.colors 5) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,?_⟩,disjoint_union_right.mpr ⟨?_,?_⟩⟩
    · exact (f.separate (show block.Adj 0 4 by decide)).mono_left inter_subset_left
    · exact (f.separate (show block.Adj 1 5 by decide)).mono_left inter_subset_right
    · exact (f.separate (show block.Adj 3 4 by decide)).mono_left inter_subset_left
    · exact (f.separate (show block.Adj 2 5 by decide)).mono_left inter_subset_right
  have hu := card_le_univ ((A ∪ B) ∪ (f.colors 4 ∪ f.colors 5))
  rw [card_union_of_disjoint he,hn] at hu
  have hv := card_union_add_card_inter (f.colors 4) (f.colors 5)
  rw [f.size,f.size] at hv
  have hs := card_union_add_card_inter A B
  have hx : (signal f.colors).card ≤ A.card := card_le_card inter_subset_left
  have hy : (signal f.colors).card ≤ B.card := card_le_card inter_subset_right
  change (A ∪ B).card + (signal f.colors).card = A.card + B.card at hs
  change k ≤ A.card + 1*d at ha
  change k ≤ B.card + 1*d at hb
  refine ⟨by omega,by omega,fun hk => ⟨by omega,?_,?_⟩⟩
  · exact (eq_of_subset_of_card_le (show signal f.colors ⊆ A from inter_subset_left) (by omega)).symm
  · exact (eq_of_subset_of_card_le (show signal f.colors ⊆ B from inter_subset_right) (by omega)).symm

def read (f : Fold (net G t) Ω k) (v : V) := signal (fun i => f.colors (v,i))

omit [Fintype Ω] in
theorem read_disjoint (f : Fold (net G t) Ω k) {x y : V} (e : G.Adj x y) :
    Disjoint (read f x) (read f y) :=
  (f.separate (point_iff.mpr e)).mono (signal_le (fun i => f.colors (x,i)) (t x y))
    (signal_le (fun i => f.colors (y,i)) (t y x))

theorem extract (f : Fold (net G t) Ω k) (hn : Fintype.card Ω = m) :
    ∃ g : Fold G Ω (12*k-5*m), ∀ v, (read f v).card = 12*k-5*m → g.colors v = read f v := by
  refine Fold.trim (read f) ?_ (fun _ _ => read_disjoint f)
  intro v
  let h := f.pull (Prod.mk v) (fun _ _ e => local_iff.mpr e) (H := block)
  have hm := Two.edge_lower (show block.Adj 0 4 by decide) (s := k) (n := m) ⟨Ω,_,hn,⟨h⟩⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : 2*k ≤ (read f v).card + 5*d := (block_read h hn).2.1
  omega

theorem nine [Nonempty V] (f : Fold (net G t) Ω k) (hn : Fintype.card Ω = m) :
    9*k ≤ 4*m := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let h := f.pull (Prod.mk v) (fun _ _ e => local_iff.mpr e) (H := block)
  have hm := Two.edge_lower (show block.Adj 0 4 by decide) (s := k) (n := m) ⟨Ω,_,hn,⟨h⟩⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  have := (block_read h hn).1
  omega

end FracDenom.Theta
