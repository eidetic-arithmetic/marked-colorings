/-
First half of a shear. Extend A,B by the full distance from
the anchor to B, preserving the overlap with the anchor.
-/
import FracDenom.CoinSplit
import FracDenom.CoinEqual

open Finset
namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k m x : ℕ} {X A B D : State Ω k}
    {P R : Finset Ω}

theorem Deal.exterior (h : Deal B D R P) (r : R ⊆ B.val ∩ A.val)
    (p : Disjoint A.val P) : D.val \ A.val = (B.val \ A.val) ∪ P := by
  rw [h.kept]
  ext i
  have u : i ∈ R → i ∈ A.val := fun e => (mem_inter.mp (r e)).2
  have v : i ∈ P → i ∉ A.val := fun e => disjoint_left.mp p.symm e
  simp only [mem_sdiff,mem_union]
  tauto

variable [Fintype Ω]

theorem Mode.long (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (e : Mode m X A B)
    (v : gap X A = gap X B + x) :
    ∃ D, gap X B = gap X D ∧ gap X B = gap B D ∧
      gap A D = gap A B + gap X B ∧ (X.val ∩ (D.val \ A.val)).card = gap A B := by
  have l := e.low
  have h := e.high
  have t := e.len
  have u := gap_add X A
  have w := gap_add X B
  have f := gap_add A B
  have g := Wide.tri X B A
  rw [gap_comm B A] at g
  obtain ⟨R,r,a,i⟩ := take_in (A := X.val) (S := B.val ∩ A.val)
    (a := gap A B-x) (b := gap X B) (by omega) (by rw [e.still]; omega)
    (by rw [e.still,inter_comm,← meet]; omega)
  have o := card_union_add_card_inter A.val B.val
  rw [A.property,B.property,← meet] at o
  obtain ⟨P,p,b,j⟩ := take_in (A := X.val) (S := univ \ (A.val ∪ B.val))
    (a := gap A B-x) (b := gap X B) (by omega) (by rw [e.outside]; omega)
    (by rw [e.outside,card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have d := disjoint_union_left.mp (diff_left p)
  obtain ⟨D,y,z⟩ := deal (A := B) (r.trans inter_subset_left) d.2 a b
  have q := (between_iff ..).mp (y.forward r p)
  rw [gap_comm D B] at q
  have c := y.tally X
  have c₁ := gap_add X D
  refine ⟨D,by omega,z.symm,by omega,?_⟩
  rw [y.exterior r d.1,join_count _ (d.2.mono_left sdiff_subset)]
  have b₁ := e.new
  omega

end FracDenom.Coins
