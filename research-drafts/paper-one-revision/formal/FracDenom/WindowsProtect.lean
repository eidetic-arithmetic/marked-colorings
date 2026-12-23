/-
Impose two budgets for the price of a single missing incidence.
The second budget prevents the peak from repeating.
-/
import FracDenom.StarProject
import FracDenom.FareyLift

open SimpleGraph Finset
namespace FracDenom.Windows
open Rings Splice Swing Interpolation

variable {p k n t s : ℕ} {f : ℕ → ℕ}

theorem protect (d : Stars.Pair p k n t) (hf : Price f)
    (hl : ∀ s, n*s ≤ t*f s) (he : n < f t) :
    ∃ g, Price g ∧ g ≤ f ∧ n < g t ∧ g k ≤ p ∧ g (k+t) ≤ p+n := by
  classical
  have : NeZero n := ⟨(d.small.den.trans d.small.lt).ne'⟩
  have : NeZero p := ⟨(d.large.den.trans d.large.lt).ne'⟩
  obtain ⟨q,_,hq⟩ := Erasure.choose_step hf 0
  let P := Erasure.layer hq (Erasure.none q) hl
  let G := Palettes.graph P
  have hg : ∀ s, foldPrice G s = f s := (Erasure.recognizes hq hl).mp hf
  let N (b : Bool) := if b then p+n else p
  let K (b : Bool) := if b then k+t else k
  have m : Stars.Room N K := by
    intro i
    have hk := d.depth
    have hp := d.space
    have hn := d.small.room
    constructor
    · cases i <;> simp only [K,Bool.false_eq_true,↓reduceIte] <;> omega
    cases i <;> simp only [N,K,Bool.false_eq_true,↓reduceIte] <;> omega
  have l : ∀ i, K i+n ≤ N i := by
    intro i
    have := d.space
    have := d.length
    have := d.small.room
    cases i <;> simp only [N,K,Bool.false_eq_true,↓reduceIte] <;> omega
  have o : ∀ i, Stars.Offers p k (N i) (K i) := by
    rintro (_|_)
    · exact Stars.enlarged d (show n*0 ≤ t*0 by simp)
    exact Stars.enlarged d (show n*t ≤ t*n by rw [Nat.mul_comm])
  let H := tensor G (Stars.product m)
  refine ⟨foldPrice H,⟨_,inferInstance,H,fun _ => rfl⟩,fun s =>
    (Splice.fst _ (foldPrice.has G s)).bound.trans_eq (hg s),?_,
    (Stars.cheaper m G false).bound,(Stars.cheaper m G true).bound⟩
  exact lt_of_not_ge fun hu => he.not_ge ((hg t).symm.trans_le
    ((Stars.products d m l o P).mp (foldPrice.le.mp hu)).bound)

theorem stay (d : Stars.Pair p k n t) :
    ∃ g, Price g ∧ g ≤ Farey.cost n t ∧ g t = n+1 ∧ g k ≤ p ∧ g (k+t) ≤ p+n := by
  have he := Farey.at_fold d.small
  have hu (s : ℕ) : n*s ≤ t*Farey.cost n t s :=
    (rounded d.small.den).mp (Nat.le_add_right ..)
  obtain ⟨g,hg,hl,hb,hk,hs⟩ := protect d (show Price (Farey.cost n t) from Five.transfer d.small)
    hu (by omega)
  exact ⟨g,hg,hl,((hl t).trans_eq he).antisymm hb,hk,hs⟩

end FracDenom.Windows
