/-
The edges through one letter in one row and in the whole support.
-/
import FracDenom.EdgeGridBound

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {T U : I → Finset (Finset V)}

noncomputable def atPoint (T : I → Finset (Finset V)) (b : V) (r : I) :=
  (T r).filter (b ∈ ·)

theorem Free.low (p : Free T) (n : r ≠ s) (h : e ∈ T s) (k : b ∉ e) :
    (atPoint T b r).card ≤ 2 :=
  through_cross (a:=b) (fun _ l => p.edge (mem_filter.mp l).1)
    (fun _ l => (mem_filter.mp l).2) (p.edge h) k fun _ l => p.cross n (mem_filter.mp l).1 h

theorem Free.high (p : Free T) (d : 2 < (atPoint T b r).card) (n : r ≠ s) :
    Through (T s) b := fun _ he => by
  by_contra k
  exact d.not_ge (p.low n he k)

theorem Free.concentrate (p : Free T) (d : 2 < (atPoint T b r).card) :
    ∃ e ∈ T r, b ∉ e := by
  obtain ⟨s,e,h,n⟩ := p.letter b
  by_cases y : r = s
  · exact y.symm ▸ (show ∃ e ∈ T s, b ∉ e from ⟨e,h,n⟩)
  exact (n (p.high d y h)).elim

theorem Free.row_unique (p : Free T) (d : 2 < (atPoint T b r).card)
    (k : 2 < (atPoint T x s).card) : r = s := by
  by_contra n
  obtain ⟨l,g,h⟩ := p.concentrate k
  have t : Through (atPoint T x s) b := fun _ q => p.high d n (mem_filter.mp q).1
  by_cases a : b = x
  · subst x
    exact h (p.high d n g)
  have w : atPoint T x s ⊆ {{b,x}} := by
    intro e he
    exact mem_singleton.mpr (eq_edge (p.edge (mem_filter.mp he).1) (t he) (mem_filter.mp he).2 a)
  have j := card_le_card w
  rw [card_singleton] at j
  omega

variable [Fintype V]

theorem Free.degree (p : Free T) (b : V) (r : I) :
    (atPoint T b r).card ≤ Fintype.card V-1 := by
  have h : atPoint T b r ⊆ pairs univ := (filter_subset _ _).trans (p.in_all r)
  exact (through_le h (a:=b) (fun _ he => (mem_filter.mp he).2)).trans (by rw [card_univ])

theorem Free.total_degree [Fintype I] (p : Free T) (b : V) :
    rows (atPoint T b) univ ≤ Fintype.card V-1+2*(Fintype.card I-1) := by
  obtain ⟨s,e,h,k⟩ := p.letter b
  have hi := rows_at 2 (T:=atPoint T b) (mem_univ s)
    (fun _ _ n => p.low n h k)
  rw [card_univ] at hi
  exact hi.trans (Nat.add_le_add_right (p.degree b s) _)

theorem Free.at_eq (p : Free T) (b : V) (r : I) :
    T r ∩ star univ b = atPoint T b r := by
  ext e
  simp only [star,atPoint,mem_filter,mem_inter]
  exact and_congr_right fun k => and_iff_right (p.in_all r k)

end FracDenom.EdgeGrid
