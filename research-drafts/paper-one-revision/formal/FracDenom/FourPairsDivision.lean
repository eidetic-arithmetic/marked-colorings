/-
A pair and its complement have opposite values. The six pairs split into a star and a triangle.
-/
import FracDenom.FourPairsBinary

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


theorem Row.all (p : Row S T C F) (_n : i ≠ j) (c : C = {i,j}) :
    owned S T F i ∪ owned S T F j = pairs S := by
  apply Subset.antisymm (union_subset (filter_subset ..) (filter_subset ..))
  intro e h
  obtain ⟨z,v⟩ := card_pos.mp (by rw [p.three]; decide : 0 < T.card)
  obtain ⟨o,k,l⟩ := p.use h v
  rw [c,mem_insert,mem_singleton] at k
  have u : e ∈ owned S T F o := mem_filter.mpr ⟨h,z,v,l⟩
  rcases k with rfl|rfl
  · exact mem_union_left _ u
  exact mem_union_right _ u

theorem Row.half (p : Row S T C F) (n : i ≠ j) (c : C = {i,j}) :
    (owned S T F i).card = 3 := by
  have k : i ∈ C := by simp [c]
  have l : j ∈ C := by simp [c]
  have m := congrArg Finset.card (p.all n c)
  rw [card_union_of_disjoint (p.disjoint k l n)] at m
  have a := (p.cluster k).cap (show owned S T F i ⊆ pairs S from filter_subset ..)
  have b := (p.cluster l).cap (show owned S T F j ⊆ pairs S from filter_subset ..)
  have u := EdgeGrid.pairs_card S
  rw [p.four] at u a b
  omega

theorem other_center (s : S.card = 4) (u : P ⊆ pairs S) (t : Q ⊆ pairs S)
    (l : P.card = 3) (b : Cluster P) (d : Disjoint P Q) (r : NoPoint P) :
    ∃ x, Through Q x := by
  obtain ⟨a,c,v,n,m,j,h,k⟩ := adjacent (fun _ g => size (u g)) b (by omega)
  have i : {c,v} ∈ P := by
    by_contra y
    apply r a
    intro e he
    exact (two_meet (size (u he)) j (b he h) (b he k)).resolve_right fun q => y (q ▸ he)
  let D : Finset V := {a,c,v}
  have w : D ∈ tri S := Triples.three (down (u h) (by simp)) (down (u h) (by simp))
    (down (u k) (by simp)) n m j
  have g : pairs D ⊆ P := by
    intro e he
    have y := triangle_pairs he
    simp only [mem_insert,mem_singleton] at y
    rcases y with rfl|rfl|rfl <;> assumption
  obtain ⟨x,x'⟩ := card_pos.mp (show 0 < (S \ D).card by
    rw [card_sdiff_of_subset (down w),s,size w]; decide)
  obtain ⟨y,p⟩ := mem_sdiff.mp x'
  have f := eq_of_subset_of_card_le (insert_subset y (down w))
    (by rw [card_insert_of_notMem p,size w,s])
  refine ⟨x,?_⟩
  intro e he
  by_contra z
  have a' : e ⊆ D := by
    intro v hv
    have := down (t he) hv
    rw [← f] at this
    exact (mem_insert.mp this).resolve_left (by grind)
  exact disjoint_left.mp d (g (mem_powersetCard.mpr ⟨a',size (t he)⟩)) he

structure Division (S T : Finset V) (C : Finset I) (F : I → Finset (Finset V))
    (x : V) (i j : I) : Prop extends Row S T C F where
  index : C = {i,j}
  ne : i ≠ j
  member : x ∈ S
  rule : ∀ ⦃e⦄, e ∈ pairs S → ∀ ⦃z⦄, z ∈ T → ∀ ⦃o⦄, o ∈ C →
    (insert z e ∈ F o ↔ o = if x ∈ e then i else j)

theorem Row.orient (p : Row S T C F) (n : i ≠ j) (c : C = {i,j})
    (a : Through (owned S T F i) x) : Division S T C F x i j := by
  have l := p.half n c
  obtain ⟨e,h⟩ := card_pos.mp (show 0 < (owned S T F i).card by omega)
  have s := down (mem_filter.mp h).1 (a h)
  have w : owned S T F i = EdgeGrid.star S x :=
    eq_of_subset_of_card_le (fun _ k => mem_filter.mpr ⟨(mem_filter.mp k).1,a k⟩)
      (by rw [star_card s,p.four,l])
  refine ⟨p,c,n,s,?_⟩
  intro f k z v o g
  obtain ⟨y,l',m⟩ := p.use k v
  have r : y = if x ∈ f then i else j := by
    split
    next u =>
      have b : f ∈ owned S T F i := w.symm ▸ (mem_filter.mpr ⟨k,u⟩ : f ∈ EdgeGrid.star S x)
      have d : i ∈ C := by simp [c]
      exact p.unique k v v l' d m (p.force d b v)
    next u =>
      rw [c,mem_insert,mem_singleton] at l'
      exact l'.resolve_left fun q => u (a (mem_filter.mpr ⟨k,z,v,q ▸ m⟩))
  rw [← r]
  exact ⟨fun t => p.unique k v v g l' t m,fun u => u.symm ▸ m⟩

theorem Row.divide (p : Row S T C F) : ∃ x i j, Division S T C F x i j := by
  obtain ⟨i,j,n,c⟩ := card_eq_two.mp p.two
  rcases point_or (owned S T F i) with ⟨x,l⟩|l
  · exact ⟨_,_,_,p.orient n c l⟩
  have k : i ∈ C := by simp [c]
  have m : j ∈ C := by simp [c]
  obtain ⟨x,h⟩ := other_center p.four (filter_subset ..) (filter_subset ..)
    (p.half n c) (p.cluster k) (p.disjoint k m n) l
  exact ⟨x,j,i,p.orient n.symm (by rw [c,pair_comm]) h⟩

end FracDenom.FourPairs
