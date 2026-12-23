/-
In the eight-letter equality case no open path survives.
-/
import FracDenom.OpenPathsBound

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}


theorem at_rays (x : V) (S : Finset V) : atLetter (rays x S) x = rays x S := by
  exact filter_true_of_mem fun _ i => by
    obtain ⟨_,_,rfl⟩ := mem_image.mp i
    simp

theorem ray_center (h : e ∈ rays x S) : x ∈ e := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  simp

theorem ray_iff : {x,y} ∈ rays x S ↔ y ∈ S := by
  refine ⟨?_,fun h => ray h _⟩
  intro h
  obtain ⟨z,l,m⟩ := mem_image.mp h
  exact (same_end.mp m) ▸ l

theorem ends (k : {x,y} ∈ G) (h : G ⊆ pairs W) :
    x ∈ W ∧ y ∈ W ∧ x ≠ y :=
  ⟨down (h k) (by simp),down (h k) (by simp),by
    have w := size (h k)
    rintro rfl; simp at w⟩

theorem triangle_pairs : pairs ({x,y,z} : Finset V) ⊆ {{x,y},{y,z},{x,z}} := by
  intro e h
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp (size h)
  have k : a ∈ ({x,y,z} : Finset V) := down h (by simp)
  have t : b ∈ ({x,y,z} : Finset V) := down h (by simp)
  simp only [mem_insert,mem_singleton] at k t ⊢
  rcases k with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl <;>
    first | exact (n rfl).elim | tauto | simp [pair_comm]

theorem open_three (h : G ⊆ pairs W) (a : {x,y} ∈ G) (b : {y,z} ∈ G)
    (n : x ≠ z) (r : {x,z} ∉ G) : {x,y,z} ∈ opened W G := by
  obtain ⟨l,v,s⟩ := ends a h
  obtain ⟨_,j,t⟩ := ends b h
  have u : inside G {x,y,z} = {{x,y},{y,z}} := by
    refine Subset.antisymm ?_ (insert_subset
      (inside_iff.mpr ⟨a,by simp [insert_subset_iff]⟩)
      (singleton_subset_iff.mpr (inside_iff.mpr ⟨b,subset_insert ..⟩)))
    intro e k
    have g := triangle_pairs (inside_pairs h _ k)
    have q := (inside_iff.mp k).1
    simp only [mem_insert,mem_singleton] at g ⊢
    grind
  have d : ({x,y} : Finset V) ≠ {y,z} := by rw [pair_comm x y]; exact mt same_end.mp n
  exact mem_filter.mpr ⟨three l v j s n t,by rw [u,card_pair d]⟩

theorem Allocation.one_owner (p : Allocation W M F E B' G) (w : W.card = 8)
    (a : {x,y} ∈ G) (b : {y,z} ∈ G) (n : x ≠ z) (r : {x,z} ∉ G) :
    ∃ i ∈ M, {x,y} ∈ B' i ∧ {y,z} ∈ B' i ∧
      ∃ u T, Root W (F i) u T ∧ B' i = rays u T ∧ Avoid G T := by
  have h := open_three p.base a b n r
  rw [← (p.exact w).2] at h
  obtain ⟨i,k,t⟩ := mem_biUnion.mp h
  have g := (mem_filter.mp t).2.1
  exact ⟨i,k,g (inside_iff.mpr ⟨a,by simp [insert_subset_iff]⟩),
    g (inside_iff.mpr ⟨b,subset_insert ..⟩),(p.pick i k).owner (p.sub i k) (p.own i k) t⟩

theorem Allocation.only (p : Allocation W M F E B' G) (m : i ∈ M) (n : j ∈ M)
    (a : e ∈ B' i) (b : e ∈ B' j) : i = j := by
  by_contra k
  exact disjoint_left.mp (p.apart m n k) a b

theorem Allocation.no_star (p : Allocation W M F E B' G) (w : W.card = 8)
    (m : i ∈ M) (t : Root W (F i) x T) (q : B' i = rays x T) (d : Avoid G T) :
    False := by
  have l := (p.exact w).1
  have s := p.edge m
  rw [q] at s
  have v : rays x T = atLetter G x := by
    have a := l _ t.center
    refine eq_of_subset_of_card_le ?_ ?_
    · exact fun _ h => at_iff.mpr ⟨s h,ray_center h⟩
    rw [rays_card,size t.base]
    change freq G x ≤ 3
    omega
  obtain ⟨y,f⟩ := card_pos.mp (by rw [size t.base]; decide : 0 < T.card)
  have r := l _ (down t.base f)
  obtain ⟨e,k,n⟩ := exists_mem_ne
    (show 1 < (atLetter G y).card by change 1 < freq G y; omega) ({x,y} : Finset V)
  obtain ⟨b,h⟩ := at_iff.mp k
  obtain ⟨z,j,rfl⟩ := second (size (p.base b)) h
  rw [pair_comm x y] at n
  have a : {x,y} ∈ B' i := by rw [q]; exact ray f _
  have u : {x,z} ∉ G := by
    intro hx
    have g : {x,z} ∈ rays x T := by rw [v]; exact at_iff.mpr ⟨hx,by simp⟩
    exact d b (by simp [insert_subset_iff,f,ray_iff.mp g])
  have c : x ≠ z := fun k => n (same_end.mpr k.symm)
  obtain ⟨o,r',k',z',_⟩ := p.one_owner w (p.edge m a) b c u
  have e' := p.only m r' a k'
  rw [← e',q] at z'
  have r := ray_center z'
  simp [c,show x ≠ y from fun e => t.off (e.symm ▸ f)] at r

theorem Allocation.closed (p : Allocation W M F E B' G) (w : W.card = 8)
    (a : {x,y} ∈ G) (b : {y,z} ∈ G) (n : x ≠ z) : {x,z} ∈ G := by
  by_contra k
  obtain ⟨i,m,_,_,u,T,t,h,d⟩ := p.one_owner w a b n k
  exact p.no_star w m t h d

end FracDenom.OpenPaths
