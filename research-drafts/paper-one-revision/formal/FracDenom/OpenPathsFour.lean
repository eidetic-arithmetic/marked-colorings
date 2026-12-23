/-
All three pairs selected at a color lie in one four-letter clique.
-/
import FracDenom.OpenPathsCliques

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}


structure Four (W : Finset V) (G : Finset (Finset V)) (S : Finset V) : Prop where
  block : S ⊆ W
  order : S.card = 4
  inside : pairs S ⊆ G
  stays : ∀ ⦃a b⦄, a ∈ S → {a,b} ∈ G → b ∈ S

theorem Allocation.four (p : Allocation W M F E B' G) (w : W.card = 8)
    (h : S ⊆ W) (d : S.card = 4) (r : pairs S ⊆ G) : Four W G S := by
  refine ⟨h,d,r,?_⟩
  intro a b k m
  have s : S ⊆ part W G a := by
    intro x l
    rw [in_part p.base]
    exact or_iff_not_imp_left.mpr fun n => r (in_pair k l (Ne.symm n))
  have t := eq_of_subset_of_card_le s ((p.range w (h k)).2.trans d.ge)
  rw [t,in_part p.base]
  exact .inr m

theorem Four.six (q : Four W G S) : (pairs S).card = 6 := by
  have := pairs_card S
  rw [q.order] at this
  omega

theorem Allocation.blocks (p : Allocation W M F E B' G) (w : W.card = 8) :
    ∃ S T, Four W G S ∧ Four W G T ∧ Disjoint S T ∧ G.card = M.card*3 := by
  obtain ⟨S,T,u,v,l,d,s,t⟩ := p.two w
  have a := p.four w (show S ⊆ W by rw [l]; exact subset_union_left) u s
  have b := p.four w (show T ⊆ W by rw [l]; exact subset_union_right) v t
  have e : Disjoint (pairs S) (pairs T) := by
    refine disjoint_left.mpr fun f i j => ?_
    obtain ⟨x,k⟩ := card_pos.mp (show 0 < f.card by rw [size i]; decide)
    exact disjoint_left.mp d (down i k) (down j k)
  have g := card_le_card (union_subset s t)
  rw [card_union_of_disjoint e,a.six,b.six] at g
  exact ⟨S,T,a,b,d,le_antisymm p.limit (by rw [p.number,w]; omega)⟩

theorem Allocation.top (p : Allocation W M F E B' G) (m : G.card = M.card*3)
    (h : i ∈ M) :
    (∃ T, Majority W (F i) T ∧ B' i = pairs T) ∨
    (∃ a T, Root W (F i) a T ∧ B' i = rays a T) := by
  have k := p.pick i h
  have d := p.full_edges m h
  have r := eq_of_subset_of_card_le (p.own i h) (k.cap.trans d.ge)
  rw [r] at d ⊢
  exact Or.resolve_left k fun l => by have := l.1; omega

theorem Four.from_all (q : Four W G S) (p : pairs T ⊆ G) (k : z ∈ T) (n : z ∈ S) :
    T ⊆ S := by
  intro x hx
  by_cases w : x = z
  · exact w.symm ▸ n
  exact q.stays n (p (in_pair k hx (Ne.symm w)))

theorem Four.from_center (q : Four W G S) (p : rays x T ⊆ G)
    (k : z ∈ T) (n : z ∈ S) : x ∈ S ∧ T ⊆ S := by
  have h := q.stays n (b:=x) (by rw [pair_comm]; exact p (ray k _))
  exact ⟨h,fun _ i => q.stays h (p (ray i _))⟩

theorem Four.only_pair (q : Four W G S) (s : G ⊆ pairs W) (p : e ∈ pairs S) (k : z ∉ S)
    (m : f ∈ G) (n : f ⊆ insert z e) : f = e := by
  by_cases w : z ∈ f
  · obtain ⟨b,v,rfl⟩ := second (size (s m)) w
    have g : b ∈ e := (mem_insert.mp (n (by simp))).resolve_left v.symm
    exact (k (q.stays (down p g) (by rwa [pair_comm]))).elim
  exact eq_of_subset_of_card_le (fun _ i => (mem_insert.mp (n i)).resolve_left (by grind))
    (by rw [size p,size (s m)])

end FracDenom.OpenPaths
