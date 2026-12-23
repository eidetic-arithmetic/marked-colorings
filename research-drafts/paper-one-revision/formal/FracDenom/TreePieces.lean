/-
A minimum price splits whenever its fold exceeds the column
bound times the largest local determinant. Neither summand
can pay an excess, since the total is minimal.
-/
import FracDenom.TreeRecord

open Finset SimpleGraph
namespace FracDenom.Tree
open LPBasis Excess

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t k n N : ℕ}

theorem height_pos (t N : ℕ) : 0 < height t N :=
  Nat.sqrt_pos.mpr (by unfold limit; positivity)

theorem height_le_size (t : ℕ) (h : 0 < N) : height t N ≤ size t N :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem tree_pieces [Nonempty V] (h : TreewidthLE G t) :
    PriceSeries.Pieces (foldPrice G) (size t (Fintype.card V)) := by
  obtain ⟨B,rk,par,r,p⟩ := plan h
  intro s hs
  by_cases l : s ≤ size t (Fintype.card V)
  · exact ⟨0,⟨Nat.zero_le _,by simp [(foldPrice.series G).zero]⟩,hs,by omega⟩
  obtain ⟨z,f,e⟩ := p.from_fold (foldPrice.has G s) hs
  obtain ⟨j,w,hj,hb,hjs,hw,u,v⟩ := p.split f (by omega)
  have a := add_le_add (p.price_le hj u) (p.price_le (Nat.sub_pos_of_lt hjs) v)
  rw [total_add hw,e] at a
  have b := (foldPrice.series G).add j (s-j)
  rw [Nat.add_sub_of_le hjs.le] at b
  have g : PriceSeries.Slice (foldPrice G) s j :=
    ⟨hjs.le,le_antisymm b (by exact_mod_cast a)⟩
  have y := hb.trans (height_le_size t Fintype.card_pos)
  exact ⟨s-j,g.flip,by omega,by omega⟩

theorem shifts_from [Nonempty V] (h : TreewidthLE G t) (hk : 0 < k) (ht : TightFold G k) :
    (∀ d, (∃ w, Shifts (foldPrice G) ((k-1)*(size t (Fintype.card V)-1)) d w) ↔
      tightGcd G ∣ d) ∧
    ∀ s, (k-1)*(size t (Fintype.card V)-1) ≤ s → (TightFold G s ↔ tightGcd G ∣ s) := by
  have v := (height_pos _ _).trans_le (height_le_size t (Fintype.card_pos (α := V)))
  exact ⟨foldPrice.least_period hk ht v (tree_pieces h),
    fun _ e => foldPrice.conductor hk ht v (tree_pieces h) e⟩

def start (t N : ℕ) := (height t N - 1)*(size t N - 1)

theorem stable [Nonempty V] (h : TreewidthLE G t) :
    (∀ d, (∃ w, Shifts (foldPrice G) (start t (Fintype.card V)) d w) ↔
      tightGcd G ∣ d) ∧
    ∀ s, start t (Fintype.card V) ≤ s → (TightFold G s ↔ tightGcd G ∣ s) := by
  obtain ⟨k,hk,hb,ht⟩ := tight_fold h
  have he : k ≤ height t (Fintype.card V) := Nat.le_sqrt.mpr (by simpa [limit,sq] using hb)
  have hl : (k-1)*(size t (Fintype.card V)-1) ≤ start t (Fintype.card V) :=
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_right he _)
  obtain ⟨p,q⟩ := shifts_from h hk ht
  refine ⟨fun d => ⟨fun ⟨_,e⟩ => (foldPrice.necessary e).2,?_⟩,fun _ l => q _ (hl.trans l)⟩
  intro v
  obtain ⟨w,e⟩ := (p d).mpr v
  exact ⟨_,e.later hl⟩

end FracDenom.Tree
