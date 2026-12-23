/-
Each of the two color pairs has the star and triangle division.
-/
import FracDenom.FourPairsBoth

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


theorem Both.left4 (p : Both W M F d x S T C D) : (insert x S).card = 4 := by
  rw [card_insert_of_notMem p.out,size p.left]

theorem Both.parts (p : Both W M F d x S T C D) : Disjoint (insert x S) T :=
  disjoint_insert_left.mpr ⟨p.outside,p.sep⟩

theorem Both.triple (p : Both W M F d x S T C D) (k : e ∈ pairs (insert x S)) (g : z ∈ T) :
    insert z e ∈ tri W := tri_add (mem_powersetCard.mpr
      ⟨(down k).trans (insert_subset p.mark (down p.left)),size k⟩) (down p.right g)
        (fun a => disjoint_left.mp p.parts (down k a) g)

theorem Both.exact (p : Both W M F d x S T C D) (k : e ∈ pairs (insert x S)) (g : z ∈ T) :
    (occ M F (insert z e)).card = need d (insert z e) := by
  have r := p.triple k g
  have t : insert z e ≠ S := fun l => disjoint_left.mp p.sep (l ▸ mem_insert_self ..) g
  obtain ⟨y,a⟩ := card_pos.mp (by rw [size k]; decide : 0 < e.card)
  have b : insert z e ≠ T := fun l =>
    disjoint_left.mp p.parts (down k a) (l ▸ mem_insert_of_mem a)
  have h : extra M F d (insert z e) ≠ 1 := fun q => ((p.plus r).mp q).elim t b
  have := p.limit r
  have := p.count r
  omega

theorem Both.read (p : Both W M F d x S T C D) (k : e ∈ pairs (insert x S)) (g : z ∈ T) :
    ∃ i ∈ C, insert z e ∈ F i := by
  have b := p.triple k g
  by_cases u : x ∈ e
  · by_contra! h
    have r : occ M F (insert z e) ⊆ D := by
      intro i l
      obtain ⟨v,w⟩ := occ_iff.mp l
      rw [p.join] at v
      exact (mem_union.mp v).resolve_left fun a => h i a w
    have s : occ M F (insert z e) = D := by
      apply eq_of_subset_of_card_le r
      rw [p.flip.two,p.exact k g,need,p.amount (down b)]
      simp [u]
    obtain ⟨y,n,rfl⟩ := second (size k) u
    have y' : y ∈ S := (mem_insert.mp (down k (mem_insert_of_mem
      (mem_singleton_self y)))).resolve_left n.symm
    obtain ⟨a,l,m⟩ := exists_mem_ne (by rw [size p.left]; decide : 1 < S.card) y
    have t := drop (size p.right) g
    obtain ⟨i,h',f⟩ := p.use (tri_add (tri_del p.right g) (down p.left l)
      (show a ∉ T.erase z from fun j => disjoint_left.mp p.sep l (mem_erase.mp j).2))
    have i' := p.flip.sole t l (occ_iff.mpr ⟨h',f⟩)
    rw [← s] at i'
    have d1 : x ∉ T.erase z := by simp [p.outside]
    have d2 : y ∉ T.erase z := fun j => disjoint_left.mp p.sep y' (mem_erase.mp j).2
    have d3 : a ≠ x := fun j => p.out (j ▸ l)
    have d4 : a ≠ z := by rintro rfl; exact disjoint_left.mp p.sep l g
    exact ((p.full i h').meet (occ_iff.mp i').2 f).not_disjoint
      (by simp [d1,d2,d3,d4,m])
  obtain ⟨i,v,h⟩ := p.use b
  have t : e ∈ pairs S := mem_powersetCard.mpr
    ⟨fun _ l => (mem_insert.mp (down k l)).resolve_left (by grind),size k⟩
  exact ⟨i,p.sole t g (occ_iff.mpr ⟨v,h⟩),h⟩

theorem Both.row (p : Both W M F d x S T C D) : Row (insert x S) T C F :=
  ⟨p.left4,size p.right,p.parts,p.two,fun _ h => (p.full _ (p.sub h)).meet,
    fun _ k _ g => p.read k g⟩

end FracDenom.FourPairs
