/-
Reading both sides of a complementary pair at the center.
-/
import FracDenom.FourPairsHub

open Finset
namespace FracDenom.FourPairs

open Triples OpenPaths TripleLoad
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}
variable {C D : Finset I} {o r : I} {w : V}


theorem absent (h : S.card = 3) (k : e ∈ pairs S) : ∃ z ∈ S, z ∉ e ∧ S.erase z = e := by
  obtain ⟨z,g,n,v⟩ := pair_third h (size k) (down k)
  refine ⟨z,g,n,?_⟩
  conv => lhs; rw [v]
  exact erase_insert n

theorem drop (h : T.card = 3) (i : y ∈ T) : T.erase y ∈ pairs T :=
  tri_del (mem_powersetCard.mpr ⟨Subset.rfl,h⟩) i

theorem comp (q : Disjoint S T) (k : z ∈ S) (v : y ∈ T) :
    Disjoint (insert z (T.erase y)) (insert y (S.erase z)) := by
  have w : y ≠ z := by rintro rfl; exact disjoint_left.mp q k v
  have g := Disjoint.mono (erase_subset y T) (erase_subset z S) q.symm
  simp [g,w]

theorem Hub.other_use (p : Hub W M F d i x S T) (k : z ∈ S) (v : y ∈ T) :
    ∃ j ∈ M.erase i, insert y (S.erase z) ∈ F j := by
  have a : y ∉ S := disjoint_right.mp p.sep v
  have b : x ≠ y := fun w => p.root.off (w.symm ▸ v)
  have c := tri_del p.other k
  obtain ⟨w,o⟩ := card_pos.mp (by rw [size c]; decide : 0 < (S.erase z).card)
  exact p.free (tri_add c (down p.root.base v) (by simp [a]))
    (by simp [b,p.out]) ⟨w,mem_insert_of_mem o,(mem_erase.mp o).2⟩

theorem Hub.same (p : Hub W M F d i x S T) (k : z ∈ S) (v : y ∈ T)
    (h : j ∈ M.erase i) (l : o ∈ M.erase i) (n : o ≠ j)
    (g : insert x (S.erase z) ∈ F j)
    (b : r ∈ M.erase i) (w : insert y (S.erase z) ∈ F r) : r = j := by
  have a := p.lock k (drop (size p.root.base) v) h l n g
  refine two_same p.two b h l ?_ n.symm
  rintro rfl
  exact ((p.full _ (mem_erase.mp b).2).meet a w).not_disjoint (comp p.sep k v)

theorem Hub.fill (p : Hub W M F d i x S T) (k : z ∈ S) (v : y ∈ insert x T)
    (h : j ∈ M.erase i) (g : insert x (S.erase z) ∈ F j) : insert y (S.erase z) ∈ F j := by
  rcases mem_insert.mp v with rfl|v
  · exact g
  obtain ⟨o,l,n⟩ := exists_mem_ne (by rw [p.two]; decide : 1 < (M.erase i).card) j
  obtain ⟨r,b,w⟩ := p.other_use k v
  exact p.same k v h l n g b w ▸ w

theorem Hub.opposite (p : Hub W M F d i x S T) (k : z ∈ S) (v : y ∈ T)
    (h : j ∈ M.erase i) (g : insert x (S.erase z) ∈ F j)
    (b : r ∈ M) (w : insert y (S.erase z) ∈ F r) : r = j := by
  have a : r ≠ i := by
    rintro rfl
    have u : x ≠ y := fun e => p.root.off (e.symm ▸ v)
    rcases p.root.rule w with l|⟨l,_⟩
    · obtain ⟨z',m⟩ := card_pos.mp
        (by rw [size (tri_del p.other k)]; decide : 0 < (S.erase z).card)
      exact disjoint_left.mp p.sep (mem_erase.mp m).2 (l ▸ mem_insert_of_mem m)
    simp [p.out,u] at l
  obtain ⟨o,l,n⟩ := exists_mem_ne (by rw [p.two]; decide : 1 < (M.erase i).card) j
  exact p.same k v h l n g (mem_erase.mpr ⟨a,b⟩) w

end FracDenom.FourPairs
