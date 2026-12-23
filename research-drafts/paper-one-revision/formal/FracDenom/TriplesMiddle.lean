/-
The next two sizes and what is left outside the chosen transversal pairs.
-/
import FracDenom.TriplesTop

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


def Avoid (K : Finset (Finset V)) (e : Finset V) := ∀ ⦃f⦄, f ∈ K → ¬ f ⊆ e
noncomputable def leftOver (K A : Finset (Finset V)) := A.filter (Avoid K)

structure Budget (W : Finset V) (A : Finset (Finset V)) (j t : ℕ) : Prop where
  use : ∃ K ⊆ pairs W, K.card = j ∧ (leftOver K A).card ≤ t

structure Middle (W : Finset V) (A : Finset (Finset V)) : Prop where
  total : A.card = 2*W.card-2
  cover : Budget W A 2 3
  rare : ∃ E ⊆ W, E.card = W.card-5 ∧ (∀ z ∈ E, freq A z = 2) ∧
    ∀ z ∈ W, z ∉ E → freq A z = 4 ∨ freq A z = W.card ∨ freq A z = 2*W.card-4

structure Third (W : Finset V) (A : Finset (Finset V)) : Prop where
  total : A.card ≤ W.card+4
  cover : Budget W A 1 6
  special : W.card = 7 → A.card = 11 →
    (∀ z ∈ W, freq A z ≤ 9) ∧ (∃ z ∈ W, freq A z = 1) ∧
      (W.filter (fun z => 3 ∣ freq A z)).card ≤ 3

structure Fork (W : Finset V) (A : Finset (Finset V)) (x y : V) (U : Finset V)
    (z a b : V) : Prop extends Duo W A x y U where
  center : z ∈ U
  l : a ∈ U
  r : b ∈ U
  zl : z ≠ a
  zr : z ≠ b
  lr : a ≠ b
  eq : side A x y = {{z,a},{z,b}}
  other : side A y x = insert {a,b} (star U z)

theorem Duo.fork (p : Duo W A x y U) (s : Through (side A x y) z)
    (k : (side A x y).card = 2) : ∃ a b, Fork W A x y U z a b := by
  obtain ⟨e,f,n,q⟩ := card_eq_two.mp k
  have i : e ∈ side A x y := by simp [q]
  have j : f ∈ side A x y := by simp [q]
  obtain ⟨a,u,rfl⟩ := second (size (p.subset i)) (s i)
  obtain ⟨b,v,rfl⟩ := second (size (p.subset j)) (s j)
  have m := mt same_end.mpr n
  have ha : a ∈ U := down (p.subset i) (by simp)
  have hb : b ∈ U := down (p.subset j) (by simp)
  refine ⟨a,b,p,down (p.subset i) (by simp),ha,hb,u,v,m,q,Subset.antisymm ?_ ?_⟩
  · intro e h
    rcases two_meet (size (p.swap.subset h)) m (p.cross y x h i) (p.cross y x h j) with w|w
    · exact mem_insert_of_mem (mem_filter.mpr ⟨p.swap.subset h,w⟩)
    exact mem_insert.mpr (.inl w)
  refine insert_subset (p.swap.completion (in_pair ha hb m) ?_) (p.along s)
  intro g hg
  rw [q] at hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl <;> simp

variable {w : V}

theorem Fork.card (p : Fork W A x y U z a b) : (side A x y).card = 2 := by
  rw [p.eq,card_pair (mt same_end.mp p.lr)]

theorem Fork.miss (p : Fork W A x y U z a b) : {a,b} ∉ star U z :=
  fun i => (show z ∉ ({a,b} : Finset V) by simp [p.zl,p.zr]) (mem_filter.mp i).2

theorem Fork.total_side (p : Fork W A x y U z a b) : (side A y x).card = U.card := by
  rw [p.other,card_insert_of_notMem p.miss,star_card p.center]
  have := p.big
  omega

theorem Fork.cost (p : Fork W A x y U z a b) : Budget W A 2 3 := by
  have g := (p.mem.mp p.center)
  let K : Finset (Finset V) := {{x,y},{y,z}}
  have n : ({x,y} : Finset V) ≠ {y,z} := by
    intro h
    have : z ∈ ({x,y} : Finset V) := h.symm ▸ (show z ∈ ({y,z} : Finset V) by simp)
    exact (show z ∉ ({x,y} : Finset V) by simp [g.2.1,g.2.2]) this
  refine ⟨K,insert_subset p.pair (singleton_subset_iff.mpr
    (in_pair p.right g.1 g.2.2.symm)),card_pair n,?_⟩
  have s : leftOver K A ⊆ {{x,z,a},{x,z,b},{y,a,b}} := by
    intro e h
    obtain ⟨k,l⟩ := mem_filter.mp h
    rcases p.each k with q|⟨f,i,rfl⟩|⟨f,i,rfl⟩
    · exact (l (mem_insert_self ..) q).elim
    · rw [p.eq] at i
      simp only [mem_insert,mem_singleton] at i
      rcases i with rfl|rfl <;> simp
    rw [p.other] at i
    rcases mem_insert.mp i with rfl|r
    · simp
    exact (l (mem_insert_of_mem (mem_singleton_self _))
      (by simp [insert_subset_iff,(mem_filter.mp r).2])).elim
  refine (card_le_card s).trans ?_
  have t (a b c : Finset V) : ({a,b,c} : Finset (Finset V)).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) 1)
  exact t ..

end FracDenom.Triples
