/-
For symmetric multiplicities the sum of the constraints
is equivalent to all the constraints.
-/
import FracDenom.StretchMoments

open SimpleGraph Finset
namespace FracDenom.Stretch.Clique

variable {V : Type} [Fintype V] [DecidableEq V] {w : Cuts V} {D : ℕ}

def Symmetric (w : Cuts V) := ∀ A B : Finset V, A.card = B.card → w A = w B

theorem Symmetric.row (h : Symmetric w) (x y : V) : load w x = load w y := by
  simp only [load,sum_filter]
  refine Fintype.sum_equiv (Equiv.swap x y).finsetCongr _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply,← h S _ (card_map ..).symm]
  simp

theorem Symmetric.move (h : Symmetric w) (e : Equiv.Perm V) (x y : V) :
    cost w 1 x y = cost w 1 (e x) (e y) := by
  simp only [cost,sum_filter]
  refine Fintype.sum_equiv e.finsetCongr _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply,← h S _ (card_map ..).symm]
  simp [wrong]

theorem Symmetric.pair (h : Symmetric w) {x y p q : V} (hxy : x ≠ y) (hpq : p ≠ q) :
    cost w 1 x y = cost w 1 p q := by
  let e := Equiv.swap x p
  have he : e x = p := Equiv.swap_apply_left ..
  have hn : p ≠ e y := by rw [← he]; exact e.injective.ne hxy
  rw [h.move e,he,h.move (Equiv.swap (e y) q),Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hn hpq]

theorem diag (w : Cuts V) (x : V) : cost w 1 x x = count w := by
  simp [cost,sum_filter,wrong,count]

def cap (n T D : ℝ) := n*T + n*(n-1)*D

theorem capacity (V : Type) [Fintype V] [DecidableEq V] (T D : ℝ) :
    (∑ x : V, ∑ y : V, if x = y then T else D) = cap (Fintype.card V) T D := by
  have h (x y : V) : (if x = y then T else D) = (if x = y then T-D else 0)+D := by
    split <;> ring
  simp only [h,sum_add_distrib]
  simp [cap]; ring

theorem limit (h : Covers ⊤ D w) :
    energy w ≤ cap (Fintype.card V) (count w) D := by
  rw [← capacity V]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split <;> rename_i he
  · subst y; rw [diag]
  exact_mod_cast h (show (⊤ : SimpleGraph V).Adj x y from he)

theorem Symmetric.suffices (h : Symmetric w) (hn : 1 < Fintype.card V)
    (hb : energy w ≤ cap (Fintype.card V) (count w) D) :
    Covers ⊤ D w := by
  intro x y hxy
  have he : energy w = cap (Fintype.card V) (count w) (cost w 1 x y) := by
    rw [← capacity V]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    split <;> rename_i hp
    · subst q; rw [diag]
    rw [h.pair hp (show x ≠ y from hxy)]
  rw [he,cap,cap,add_le_add_iff_left] at hb
  have hp : (1:ℝ) < Fintype.card V := by exact_mod_cast hn
  exact_mod_cast le_of_mul_le_mul_left hb (by have := sub_pos.mpr hp; positivity)

end FracDenom.Stretch.Clique
