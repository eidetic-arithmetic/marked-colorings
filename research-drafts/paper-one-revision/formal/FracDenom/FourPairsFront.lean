/-
The split obtained by omitting a star center distinct from the distinguished letter.
-/
import FracDenom.FourPairsTest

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
variable {R : Finset I}


theorem Both.one (p : Both W M F d x S T C D) (v : Division (insert x S) T C F x i j) :
    OneSide M F S T j := by
  intro e k z h o m g
  have r := p.sole k h (occ_iff.mpr ⟨m,g⟩)
  have a : e ∈ pairs (insert x S) := mem_powersetCard.mpr
    ⟨(down k).trans (subset_insert ..),size k⟩
  simpa [show x ∉ e from fun u => p.out (down k u)] using (v.rule a h r).mp g

theorem Both.omit (p : Both W M F d x S T C D)
    (v : Division (insert x S) T C F x i j) (l : Division (insert x T) S D F x o r) :
    Reading W M F d S T {j,r} := by
  refine read_one p.toLoad p.left p.right p.sep (p.sub v.right) (p.flip.sub l.right)
    (fun q => disjoint_left.mp p.sep' v.right (q.symm ▸ l.right)) (p.one v) (p.flip.one l) ?_
  rw [p.amount (union_subset (down p.left) (down p.right))]
  simp [p.out,p.outside]

theorem Both.back (p : Both W M F d x S T C D) (h : y ∈ insert x S)
    (k : e ∈ pairs T) :
    (occ M F (insert y e)).card = need d (insert y e) ∧ occ M F (insert y e) ⊆ D := by
  have j : e ∈ pairs (insert x T) := mem_powersetCard.mpr
    ⟨(down k).trans (subset_insert ..),size k⟩
  rcases mem_insert.mp h with rfl|g
  · have l := tri_add j (mem_insert_self ..) (show y ∉ e from fun u => p.outside (down k u))
    rw [p.flip.within l,p.flip.two,need,
      p.amount ((down l).trans (insert_subset p.mark (down p.right)))]
    simp
  exact ⟨p.flip.exact j g,p.flip.sole k g⟩

theorem Both.front (p : Both W M F d x S T C D) (v : Division (insert x S) T C F y i j) :
    Single M F d (insert j D) ((insert x S).erase y) T := by
  intro e k z h
  have l : e ∈ pairs (insert x S) := mem_powersetCard.mpr
    ⟨(down k).trans (erase_subset ..),size k⟩
  have a : y ∉ e := fun b => (mem_erase.mp (down k b)).1 rfl
  refine ⟨p.exact l h,?_⟩
  intro o b
  obtain ⟨g,n⟩ := occ_iff.mp b
  rw [p.join] at g
  rcases mem_union.mp g with s|s
  · have := (v.rule l h s).mp n
    simp [a] at this
    simp [this]
  exact mem_insert_of_mem s

theorem Both.marked_pair (p : Both W M F d x S T C D) (v : Division (insert x S) T C F y i j)
    (h : a ∈ T) (k : e ∈ pairs ((insert x S).erase y)) (l : x ∈ e) (g : f ∈ pairs T) :
    (occ M F (insert a e) ∩ occ M F (insert x f)).card ≤ d x + d a := by
  have l' : e ∈ pairs (insert x S) := mem_powersetCard.mpr
    ⟨(down k).trans (erase_subset ..),size k⟩
  have n : y ∉ e := fun b => (mem_erase.mp (down k b)).1 rfl
  have r : j ∈ occ M F (insert a e) :=
    occ_iff.mpr ⟨p.sub v.right,(v.rule l' h v.right).mpr (by simp [n])⟩
  have q := (p.back (mem_insert_self ..) g).2
  have s : occ M F (insert a e) ∩ occ M F (insert x f) ⊆ (occ M F (insert a e)).erase j := by
    intro o m
    obtain ⟨u,w⟩ := mem_inter.mp m
    exact mem_erase.mpr ⟨fun z => disjoint_left.mp p.sep' v.right (z ▸ q w),u⟩
  apply (card_le_card s).trans
  rw [card_erase_of_mem r,p.exact l' h,need,p.amount (down (p.triple l' h)),p.single]
  simp [l]

end FracDenom.FourPairs
