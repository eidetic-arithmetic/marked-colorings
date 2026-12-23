/-
Two rows on a double palette. Equality travels two steps and fixes a whole row.
-/
import FracDenom.PaletteCoreReserve

open Finset
namespace FracDenom.PaletteCore

open Triples TripleLoad FourPairs SixRoutes
open EdgeGrid (pairs between in_pair second)
open Doubling (Groups)
open scoped Classical
variable {V Ω : Type} {U W T S H Z e f g l : Finset V}
variable {J Q : Finset (Finset V)} {a b x y z w : V} {k : ℕ}
variable {F F' : Finset V → Finset Ω} {P B : V → Finset Ω} {D R N M : Finset Ω} {o : Ω}
variable {L : Ω → Finset (Finset V)} {d : V → ℕ}
variable [Fintype Ω]


omit [Fintype Ω] in
theorem opposite (h : R.card = 2*k) (u : N ⊆ R) (v : M ⊆ R)
    (i : k ≤ N.card) (j : k ≤ M.card) (d : Disjoint N M) :
    N = R \ M ∧ N.card = k := by
  have a : N ⊆ R \ M :=
    fun _ l => mem_sdiff.mpr ⟨u l,disjoint_left.mp d l⟩
  have := card_le_card a
  have := card_sdiff_add_card_eq_card v
  exact ⟨eq_of_subset_of_card_le a (by omega),by omega⟩

omit [Fintype Ω] in
theorem linked_rows (p : Linked J) (h : R.card = 2*k)
    (F G : Finset V → Finset Ω)
    (u : ∀ e ∈ J, F e ⊆ R ∧ k ≤ (F e).card)
    (v : ∀ e ∈ J, G e ⊆ R ∧ k ≤ (G e).card)
    (d : ∀ ⦃e⦄, e ∈ J → ∀ ⦃f⦄, f ∈ J → Disjoint e f → Disjoint (F e) (G f)) :
    ∃ N ⊆ R, N.card = k ∧ ∀ e ∈ J, F e = N := by
  have a (e) (i : e ∈ J) (f) (j : f ∈ J) (w : Disjoint e f) :
      F e = R \ G f ∧ (F e).card = k :=
    opposite h (u e i).1 (v f j).1 (u e i).2 (v f j).2 (d i j w)
  obtain ⟨e,i⟩ := p.start
  obtain ⟨g,l,r⟩ := p.next i
  refine ⟨_,(u e i).1,(a e i g l r).2,fun f j => p.constant F ?_ j i⟩
  intro x m y n z t b c
  exact (a x m y n b).1.trans (a z t y n c.symm).1.symm

theorem Reserve.choose (p : Reserve W k F U J D S P)
    (l : ((W \ U) \ S).card ≤ 2) (q : Linked J) (i : x ∈ (W \ U) \ S) :
    ∃ N ⊆ remainder D S P, N.card = k ∧ ∀ e ∈ J, N ⊆ F (insert x e) := by
  have b := p.room
  by_cases h : ((W \ U) \ S).card ≤ 1
  · have : ((W \ U) \ S).card = 1 :=
      le_antisymm h (card_pos.mpr ⟨_,i⟩)
    rw [this,one_mul] at b
    refine ⟨_,Subset.rfl,b,fun e j => ?_⟩
    have a := p.outside j (mem_sdiff.mp i).1
    rw [← eq_of_subset_of_card_le (p.leftover i j) (by omega)]
    exact sdiff_subset
  have : ((W \ U) \ S).card = 2 := by omega
  rw [this] at b
  obtain ⟨y,m,n⟩ := exists_mem_ne (lt_of_not_ge h) x
  obtain ⟨N,a,r,c⟩ := linked_rows q b
    (fun e => F (insert x e) \ D) (fun e => F (insert y e) \ D)
    (fun _ j => ⟨p.leftover i j,p.outside j (mem_sdiff.mp i).1⟩)
    (fun _ j => ⟨p.leftover m j,p.outside j (mem_sdiff.mp m).1⟩)
    (fun _ j _ l d => Disjoint.mono sdiff_subset sdiff_subset
      (p.apart j l d (mem_sdiff.mp i).1 (mem_sdiff.mp m).1 n.symm))
  exact ⟨N,a,r,fun e j => by rw [← c e j]; exact sdiff_subset⟩

end FracDenom.PaletteCore
