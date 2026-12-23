/-
Assigning the names whose occurrences have a common letter.
-/
import FracDenom.SixRoutesGood
import FracDenom.DoublingGroups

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


structure Data (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω) [Fintype Ω]
    : Prop extends Lists W k F where
  wide : 9 ≤ W.card
  budget : Fintype.card Ω + 4 = W.card*k

theorem Data.pos (p : Data W k F) : 0 < k := by
  have := p.budget
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at this
  omega

noncomputable def support (W : Finset V) (F : Finset V → Finset Ω) (o : Ω) :=
  (tri W).filter (fun e => o ∈ F e)

def Center (W : Finset V) (F : Finset V → Finset Ω) (o : Ω) (x : V) :=
  x ∈ W ∧ ∀ e ∈ tri W, o ∈ F e → x ∈ e

noncomputable def label (W : Finset V) (F : Finset V → Finset Ω) (o : Ω) :=
  if h : ∃ x, Center W F o x then some h.choose else none

structure Labels (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω)
    (P : V → Finset Ω) (M : Finset Ω) [Fintype Ω] : Prop extends Data W k F where
  part : (W : Set V).PairwiseDisjoint P
  rest : M = univ \ W.biUnion P
  through : ∀ ⦃o x⦄, o ∈ P x → Center W F o x
  free : ∀ ⦃o⦄, o ∈ M → Free W (support W F o)

omit [Fintype Ω] in
theorem labelled : label W F o = some x → Center W F o x := by
  unfold label
  split
  next h =>
    intro i
    obtain rfl := Option.some.inj i
    exact h.choose_spec
  simp

theorem Data.unassigned (p : Data W k F) (h : label W F o = none) :
    Free W (support W F o) := by
  have a : ¬∃ x, Center W F o x := by
    unfold label at h
    split at h
    · contradiction
    assumption
  have n : (support W F o).Nonempty := by
    by_contra b
    obtain ⟨x,i⟩ := card_pos.mp (show 0 < W.card from lt_of_lt_of_le (by decide) p.wide)
    exact a ⟨x,i,fun e k j => (b ⟨e,mem_filter.mpr ⟨k,j⟩⟩).elim⟩
  refine ⟨⟨filter_subset ..,?_⟩,?_⟩
  · intro e k f l
    obtain ⟨u,v⟩ := mem_filter.mp k
    obtain ⟨w,s⟩ := mem_filter.mp l
    exact EdgeGrid.meet_iff.mpr fun d => disjoint_left.mp (p.sep u w d) v s
  intro x
  by_contra! z
  obtain ⟨e,i⟩ := n
  exact a ⟨x,down (mem_filter.mp i).1 (z e i),fun f k l => z _ (mem_filter.mpr ⟨k,l⟩)⟩

theorem Data.labels (p : Data W k F) : ∃ P M, Labels W k F P M := by
  let P := fun x => univ.filter (fun o => label W F o = some x)
  refine ⟨P,univ \ W.biUnion P,p,?_,rfl,fun _ _ i => labelled (mem_filter.mp i).2,?_⟩
  · intro x _ y _ n
    exact disjoint_left.mpr fun _ a b =>
      n (Option.some.inj ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  intro o h
  apply p.unassigned
  cases g : label W F o with
  | none => rfl
  | some x =>
    exact ((mem_sdiff.mp h).2
      (mem_biUnion.mpr ⟨x,(labelled g).1,mem_filter.mpr ⟨mem_univ _,g⟩⟩)).elim

end FracDenom.PaletteCore
