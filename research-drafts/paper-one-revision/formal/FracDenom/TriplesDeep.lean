/-
At most ten triples if no pair is a transversal.
-/
import FracDenom.TriplesPeaks
import FracDenom.TriplesSpan

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


variable {d : ℕ}

theorem star_six (h : P ⊆ pairs U) (j : Q ⊆ pairs U) (k : Cross P Q)
    (s : Through P z) (u : ∀ z, freq P z ≤ d) (v : ∀ z, freq Q z ≤ d)
    (a : d ≤ 3) (b : d = 3 → 2 ≤ P.card) (g : P.Nonempty) :
    P.card + Q.card ≤ 6 := by
  have l := (through_card s).trans_le (u z)
  by_cases w : 3 ≤ P.card
  · have := (through_card (by_three h j k.symm s w)).trans_le (v z)
    omega
  by_cases r : 2 ≤ P.card
  · have := by_two h j k.symm s r v
    omega
  obtain ⟨e,m⟩ := g
  have := by_pair (fun _ n => k.symm n m) (size (h m)) v
  omega

theorem Deep.active (p : Family W A) (d : Deep W A) (g : {x,y} ∈ pairs W)
    (b : 2 ≤ (above A {x,y}).card) : (side A x y).Nonempty := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (above A {x,y}).card by omega)
  obtain ⟨j,l⟩ := above_iff.mp hr
  obtain ⟨z,_,n,rfl⟩ := pair_third (size (p.sub j)) (size g) l
  obtain ⟨f,u,v⟩ := d (in_pair (down g (mem_insert_of_mem (mem_singleton_self _)))
    (down (p.sub j) (mem_insert_self ..)) (by grind : y ≠ z))
  obtain ⟨a,k,m⟩ := p.meet j u
  have w := disjoint_right.mp v m
  have a' : x ∈ f := by grind
  exact ⟨_,piece_side (piece_iff.mpr ⟨u,a',disjoint_left.mp v (by simp)⟩)⟩

theorem Deep.sides (p : Family W A) (r : Deep W A) (g : {x,y} ∈ pairs W)
    (d : Peak W A (above A {x,y}).card) (lb : 2 ≤ (above A {x,y}).card) :
    (side A x y).card + (side A y x).card ≤ 6 := by
  have gy : {y,x} ∈ pairs W := by rwa [pair_comm]
  have v : (above A {x,y}).card ≤ 3 := r.peak p g
  have a := p.side_sub x y
  have b := p.side_sub y x
  rw [pair_comm y x] at b
  have u := d.low p (down g (mem_insert_self ..)) y
  have w := d.low p (down gy (mem_insert_self ..)) x
  rcases point_or (side A x y) with ⟨z,l⟩|l
  · exact star_six a b (p.cross ..) l u w v (r.side_three p g) (r.active p g lb)
  rcases point_or (side A y x) with ⟨z,t⟩|t
  · rw [add_comm]
    exact star_six b a (p.cross ..) t w u v (fun j =>
      r.side_three p gy (by rw [pair_comm]; exact j)) (r.active p gy (by rw [pair_comm]; exact lb))
  exact l.six t (p.cross ..) a b

theorem Free.linear (p : Free W A) (d : Peak W A 1) (x : V) : freq A x ≤ 3 := by
  by_cases u : x ∈ W
  · obtain ⟨e,h,n⟩ := p.off x
    have a : atLetter A x ⊆ e.biUnion (fun y => above A {x,y}) := by
      intro f hf
      obtain ⟨g,i⟩ := at_iff.mp hf
      obtain ⟨y,k,l⟩ := p.meet h g
      exact mem_biUnion.mpr ⟨y,k,above_iff.mpr ⟨g,by simp [insert_subset_iff,i,l]⟩⟩
    refine (card_le_card a).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (g:=fun _ => 1) fun y hy =>
      d (in_pair u (down (p.sub h) hy) (by grind))).trans ?_
    rw [sum_const,smul_eq_mul,mul_one,size (p.sub h)]
  have w : atLetter A x = ∅ := eq_empty_of_forall_notMem fun _ h =>
    u (down (p.sub (at_iff.mp h).1) (at_iff.mp h).2)
  simp [freq,w]

theorem Deep.ten (d : Deep W A) (p : Free W A) (l : 2 ≤ W.card) : A.card ≤ 10 := by
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp l
  obtain ⟨e,k,b⟩ := exists_max_image (pairs W) (fun e => (above A e).card)
    ⟨_,in_pair hx hy n⟩
  have m : Peak W A (above A e).card := fun _ g => b _ g
  have t := d.peak p.toFamily k
  by_cases s : (above A e).card ≤ 1
  · obtain ⟨f,u,_⟩ := p.off x
    have a : A ⊆ f.biUnion (atLetter A) := by
      intro g hg
      obtain ⟨v,w,i⟩ := p.meet u hg
      exact mem_biUnion.mpr ⟨v,w,at_iff.mpr ⟨hg,i⟩⟩
    refine (card_le_card a).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (g:=fun _ => 3) fun z _ =>
      p.linear (fun _ h => (m h).trans s) z).trans ?_
    rw [sum_const,smul_eq_mul,size (p.sub u)]
    decide
  obtain ⟨a,c,_,rfl⟩ := card_eq_two.mp (size k)
  have h := d.sides p.toFamily k m (by omega)
  have j := slices A a c
  by_cases z : (above A {a,c}).card = 2
  · have := Peak.off_two (W:=W) (A:=A) (z ▸ m) p.toFamily k z
    omega
  have : (away A {a,c}).card ≤ 1 :=
    card_le_one.mpr fun _ i _ u => p.off_eq k (by omega) i u
  omega

end FracDenom.Triples
