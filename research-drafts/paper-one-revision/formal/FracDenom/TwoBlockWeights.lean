/-
A block and its complementary bundle are measured on one square.
-/
import FracDenom.TwoBlockSplit

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}
open Majority Witness
variable {Ω : Type} [Fintype I] [Fintype V] [Fintype Ω]
variable {F : I → Finset V → Finset Ω} {G : I → I → Finset Ω}
variable {t α β h : ℕ} {l : Ω → Option (V ⊕ I)} {P : V → ℕ} {R : I → ℕ}
variable {M N : Finset Ω} {T : Ω → I → Finset (Finset V)} {o o₁ o₂ : Ω} {f : Ω → I}

noncomputable def square (F : I → Finset V → Finset Ω) (A C : I → V) (i j : I) :=
  F j {A i,C j}

noncomputable def value (F : I → Finset V → Finset Ω) (A C : I → V) :=
  axis (square F A C)

noncomputable def back (F : I → Finset V → Finset Ω) (A C : I → V) :=
  axis fun j i => square F A C i j

theorem grid (p : EdgeGrid.Array t F) (g : Split A C) : Median.Grid t (square F A C) :=
  ⟨fun i j => p.lists j _ (card_pair (g.gap i j)),fun h n =>
    p.apart (card_pair (g.gap _ _)) (card_pair (g.gap _ _)) n (g.apart h n)⟩

theorem complement (p : EdgeGrid.Array t F) (g : Split A C) :
    value F A C + back F A C = t := (reading (grid p g) p.size p.names).sum

omit [Fintype V] [Fintype I] [Fintype Ω] in
theorem symmetry (A C : I → V) :
    diag C A = diag A C :=
  funext fun _ => pair_comm ..

omit [Fintype V] in
theorem axis_low (G : I → I → Finset Ω) (i : I) : axis G ≤ (echoes (G i)).card :=
  Nat.sInf_le (Set.mem_range_self i)

omit [Fintype V] in
theorem disjoint_echo (g : Median.Grid t G) (n : i ≠ j) :
    Disjoint (echoes (G i)) (echoes (G j)) := by
  apply disjoint_left.mpr
  intro o ho k
  obtain ⟨a,b,d,ha,hb⟩ := echo_mem.mp ho
  obtain ⟨x,_,_,hx,_⟩ := echo_mem.mp k
  by_cases w : a = x
  · subst x
    exact disjoint_left.mp (g.apart n d.symm) hb hx
  exact disjoint_left.mp (g.apart n w) ha hx

omit [Fintype V] in
theorem axis_bound (g : Median.Grid t G) (Z : I → Finset Ω) (D : Finset Ω)
    (h : ∀ i, echoes (G i) ⊆ Z i ∪ D) :
    Fintype.card I * axis G ≤ (∑ i, (Z i).card) + D.card := by
  have u : univ.biUnion (fun i => echoes (G i)) ⊆ univ.biUnion Z ∪ D := by
    intro o ho
    obtain ⟨i,hk,he⟩ := mem_biUnion.mp ho
    rcases mem_union.mp (h i he) with a|a
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hk,a⟩)
    exact mem_union_right _ a
  have c := card_le_card u
  rw [card_biUnion (fun _ _ _ _ n => disjoint_echo g n)] at c
  have d := sum_le_sum (s:=univ) (fun i _ => axis_low G i)
  rw [sum_const,smul_eq_mul,card_univ] at d
  exact (d.trans c).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_biUnion_le ..) _))

end FracDenom.TwoBlock
