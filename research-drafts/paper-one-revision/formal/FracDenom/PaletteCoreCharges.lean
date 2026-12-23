/-
Counting charged and uncharged names on a set of letters.
-/
import FracDenom.PaletteCoreAssign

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


noncomputable def low (W : Finset V) (k : ℕ) (P : V → Finset Ω) :=
  W.filter (fun x => (P x).card < k)

noncomputable def deficit (k : ℕ) (P : V → Finset Ω) (x : V) := k - (P x).card - 1

theorem Labels.out (_q : Labels W k F P M) (h : low W k P ⊆ U)
    (l : x ∈ W \ U) : k ≤ (P x).card := by
  obtain ⟨a,b⟩ := mem_sdiff.mp l
  exact le_of_not_gt fun n => b (h (mem_filter.mpr ⟨a,n⟩))

theorem Labels.attach (q : Labels W k F P M) (h : U ⊆ W) :
    (U.biUnion P).card = ∑ x ∈ U, (P x).card :=
  card_biUnion (fun _ i _ j n => q.part (h i) (h j) n)

theorem Labels.distinct (q : Labels W k F P M) (h : U ⊆ W) :
    Disjoint (U.biUnion P) M := by
  refine disjoint_left.mpr fun o i j => ?_
  obtain ⟨x,k,l⟩ := mem_biUnion.mp i
  rw [q.rest] at j
  exact (mem_sdiff.mp j).2 (mem_biUnion.mpr ⟨x,h k,l⟩)

theorem Labels.avoid (q : Labels W k F P M) (t : T ∈ tri W) (n : x ∉ T) :
    Disjoint (F T) (P x) :=
  disjoint_left.mpr fun _ h g => n ((q.through g).2 _ t h)

theorem Labels.blocks (q : Labels W k F P M) (t : T ∈ tri W) (d : Disjoint T S) :
    Disjoint (F T) (S.biUnion P) := by
  refine disjoint_left.mpr fun _ h l => ?_
  obtain ⟨x,i,j⟩ := mem_biUnion.mp l
  exact disjoint_left.mp (q.avoid t (disjoint_right.mp d i)) h j

theorem Labels.balance (q : Labels W k F P M) (h : U ⊆ W) :
    M.card + (U.biUnion P).card + 4 + ∑ x ∈ W \ U, (P x).card = W.card*k := by
  have s : M.card + (W.biUnion P).card = Fintype.card Ω := by
    rw [q.rest,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  rw [q.attach Subset.rfl,← sum_sdiff h] at s
  rw [q.attach h]
  have := q.budget
  omega

theorem Labels.upper (q : Labels W k F P M) (l : U ⊆ W) (h : low W k P ⊆ U) :
    M.card + (U.biUnion P).card + 4 ≤ U.card*k := by
  have g := sum_le_sum (s:=W \ U) fun _ j => q.out h j
  rw [sum_const,smul_eq_mul] at g
  have b := q.balance l
  rw [← card_sdiff_add_card_eq_card l,add_mul] at b
  omega

theorem Labels.full (q : Labels W k F P M) (l : U ⊆ W) (h : low W k P ⊆ U)
    (v : U.card*k ≤ M.card + (U.biUnion P).card + 4) : Groups (W \ U) k P := by
  have b := q.balance l
  rw [← card_sdiff_add_card_eq_card l,add_mul] at b
  have a := q.upper l h
  refine ⟨fun x hx => ?_,fun _ i _ j n => q.part (mem_sdiff.mp i).1 (mem_sdiff.mp j).1 n⟩
  symm
  refine (sum_eq_sum_iff_of_le (s:=W \ U) (fun _ j => q.out h j)).mp ?_ _ hx
  rw [sum_const,smul_eq_mul]
  omega

theorem Labels.sum_low (q : Labels W k F P M) (h : U ⊆ low W k P) :
    (U.biUnion P).card + U.card + (∑ x ∈ U, deficit k P x) = U.card*k := by
  have g (x) (i : x ∈ U) : (P x).card+1+deficit k P x = k := by
    have := (mem_filter.mp (h i)).2
    unfold deficit; omega
  have w := sum_congr rfl g
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,mul_one,smul_eq_mul] at w
  rw [q.attach (h.trans (filter_subset ..))]
  exact w

end FracDenom.PaletteCore
