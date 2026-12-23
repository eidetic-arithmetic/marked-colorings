/-
Star bounds from a single edge off the center, and the two-edge case.
-/
import FracDenom.EdgeGridFour

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}

theorem through_cross (h : ∀ e ∈ A, e.card = 2) (k : Through A a) (p : f.card = 2)
    (l : a ∉ f) (q : ∀ ⦃e⦄, e ∈ A → Meet e f) : A.card ≤ 2 := by
  have d : A ⊆ f.image (fun b => ({a,b} : Finset V)) := by
    intro e he
    obtain ⟨b,u,v⟩ := q he
    exact mem_image.mpr ⟨b,v,(eq_edge (h e he) (k he) u (by grind)).symm⟩
  exact (card_le_card d).trans (card_image_le.trans p.le)

theorem Split.off (k : Split B) (a : V) : ∃ f ∈ B, a ∉ f := by
  obtain ⟨e,h,f,l,d⟩ := k
  by_cases n : a ∈ e
  · exact ⟨f,l,disjoint_left.mp d n⟩
  exact ⟨e,h,n⟩

theorem Split.cluster (k : Split B) (h : ∀ e ∈ A, e.card = 2) (j : ∀ e ∈ B, e.card = 2)
    (p : Cross A B) (s : Cluster A) : A.card ≤ 2 := by
  by_cases n : 1 < A.card
  · obtain ⟨a,b,x,_,_,w,f,g⟩ := adjacent h s n
    obtain ⟨u,hu,i⟩ := k.off a
    have t : Through A a := by
      intro e he
      by_contra z
      have hl := (two_meet (h e he) w (s he f) (s he g)).resolve_left z
      have hr (v) (hv : v ∈ B) :=
        two_meet (j v hv) w (p f hv).symm (p g hv).symm
      obtain ⟨l,sl,r,sr,d⟩ := k
      rcases hr l sl with m|m
      · rcases hr r sr with y|y
        · exact disjoint_left.mp d m y
        rw [← hl] at y
        exact (p he sl).not_disjoint (y ▸ d.symm)
      rw [← hl] at m
      exact (p he sr).not_disjoint (m ▸ d)
    exact through_cross h t (j u hu) i fun _ he => p he hu
  omega

theorem Cluster.no_center (k : Cluster A) (h : ∀ e ∈ A, e.card = 2)
    (p : ∀ x, ¬Through A x) : A.card ≤ 3 :=
  (k.star_or_three h).resolve_left (not_exists.mpr p)

theorem Cluster.cross_two (k : Cluster A) (h : ∀ e ∈ A, e.card = 2)
    (p : 2 < A.card) (q : ∀ x, ¬Through A x)
    (n : f.card = 2) (r : ∀ ⦃e⦄, e ∈ A → Meet e f) : f ∈ A := by
  by_contra w
  have i : Cluster (insert f A) := by
    intro e he g hg
    rcases mem_insert.mp he with u|u <;> rcases mem_insert.mp hg with v|v
    · rw [u,v]
      obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < f.card)
      exact ⟨a,ha,ha⟩
    · rw [u]
      exact (r v).symm
    · rw [v]
      exact r u
    exact k u v
  have lb := i.no_center (by simpa using And.intro n h)
    (fun x z => q x fun _ l => z (mem_insert_of_mem l))
  rw [card_insert_of_notMem w] at lb
  omega

end FracDenom.EdgeGrid
