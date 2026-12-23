/-
Active letters and repeated pairs compete for three units of support.
-/
import FracDenom.EdgeGridTrigger

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {T U : I → Finset (Finset V)}

noncomputable def active (T : I → Finset (Finset V)) (Z : Finset V) (r : I) :=
  Z.filter (fun b => 2 < (atPoint T b r).card)

theorem Free.contains (p : Free T) (g : e ∈ T s) (n : r ≠ s) : active T Z r ⊆ e :=
  fun _ hb => p.high (mem_filter.mp hb).2 n g

theorem Free.active_le (p : Free T) (Z : Finset V) (r : I) : (active T Z r).card ≤ 2 := by
  obtain ⟨s,n,e,g⟩ := p.row r
  exact (card_le_card (p.contains g n.symm)).trans (p.edge g).le

theorem Free.active_unique (p : Free T) (d : (active T Z r).Nonempty)
    (k : (active T Z s).Nonempty) : r = s := by
  obtain ⟨_,a⟩ := d
  obtain ⟨_,b⟩ := k
  exact p.row_unique (mem_filter.mp a).2 (mem_filter.mp b).2

theorem Free.force_pair (p : Free T) (a : 2 < (atPoint T x r).card)
    (b : 2 < (atPoint T y r).card) (n : x ≠ y) (g : e ∈ T s) :
    Meet e {x,y} ∧ (s ≠ r → e = {x,y}) := by
  by_cases d : s = r
  · subst s
    obtain ⟨l,w,f,u⟩ := p.row r
    have q := p.cross w.symm g u
    rw [eq_edge (p.edge u) (p.high a w.symm u) (p.high b w.symm u) n] at q
    exact ⟨q,fun z => (z rfl).elim⟩
  have y := eq_edge (p.edge g) (p.high a (Ne.symm d) g) (p.high b (Ne.symm d) g) n
  exact ⟨by rw [y]; simp,fun _ => y⟩

variable [Fintype I]

noncomputable def fixedPairs (T : I → Finset (Finset V)) (Z : Finset V) :=
  (pairs Z).filter (Fixed T)

theorem Free.fixedPairs_le (p : Free T) (Z : Finset V) : (fixedPairs T Z).card ≤ 3 := by
  by_cases h : (fixedPairs T Z).Nonempty
  · obtain ⟨e,g⟩ := h
    have hc := (mem_filter.mp g).2
    unfold Fixed at hc
    obtain ⟨r,_⟩ := card_pos.mp (by omega : 0 < (occ T e).card)
    have q : Cluster (fixedPairs T Z) := by
      intro u hu v hv
      obtain ⟨s,_,l⟩ := (mem_filter.mp hu).2.other r
      exact p.must (mem_filter.mp hv).2 l
    rcases q.star_or_three (fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).2)
      with ⟨b,k⟩|k
    · obtain ⟨l,f,w,n⟩ := p.letter b
      exact (through_cross (a:=b)
        (fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).2) k (p.edge w) n
          (fun _ he => (p.must (mem_filter.mp he).2 w).symm)).trans (by decide)
    exact k
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  decide

theorem Free.three (p : Free T) (Z : Finset V) (r : I) :
    (active T Z r).card + (fixedPairs T Z).card ≤ 3 := by
  have h (e) (he : e ∈ fixedPairs T Z) : active T Z r ⊆ e := by
    obtain ⟨s,n,g⟩ := (mem_filter.mp he).2.other r
    exact p.contains g n.symm
  have b := p.active_le Z r
  by_cases q : (active T Z r).card = 2
  · have k : fixedPairs T Z ⊆ {active T Z r} := by
      intro e he
      exact mem_singleton.mpr (eq_of_subset_of_card_le (h e he)
        (by rw [(mem_powersetCard.mp (mem_filter.mp he).1).2,q])).symm
    have := card_le_card k
    rw [card_singleton] at this
    omega
  by_cases y : (active T Z r).Nonempty
  · obtain ⟨a,l⟩ := y
    obtain ⟨s,e,u,v⟩ := p.letter a
    have k := through_cross (A:=fixedPairs T Z)
      (fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).2)
      (a:=a) (fun e he => h e he l) (p.edge u) v
      (fun _ he => (p.must (mem_filter.mp he).2 u).symm)
    omega
  rw [not_nonempty_iff_eq_empty.mp y,card_empty,zero_add]
  exact p.fixedPairs_le Z

end FracDenom.EdgeGrid
