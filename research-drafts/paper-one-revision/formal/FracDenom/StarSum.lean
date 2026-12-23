/-
Enlarge the moving interval by any coloring above the
upper slope. Its extra letters stay fixed on three positions.
-/
import FracDenom.StarArrange

open Finset SimpleGraph
namespace FracDenom.Stars
open Palettes Rings

variable {p k n t m s : ℕ} {Ω V : Type}

variable [NeZero p] [NeZero n]

def Pair.slow (d : Pair p k n t) : circle p k →g circle n t :=
  Farey.descend d.large d.small (by have := d.gap; omega)

theorem Pair.idle (d : Pair p k n t) :
    d.slow 0 = 0 ∧ d.slow 1 = 0 ∧ d.slow 2 = 0 := by
  have hh (i : ℕ) (hi : i ≤ 2) : d.slow (i:ZMod p) = 0 := by
    have hl : i*n < p := (Nat.mul_le_mul_right _ hi).trans_lt d.length
    change ((↑((i:ZMod p).val*n/p : ℕ)) : ZMod n) = 0
    rw [ZMod.val_natCast_of_lt (by have := d.large.three; omega),
      Nat.div_eq_of_lt hl,Nat.cast_zero]
  exact ⟨by simpa using hh 0 (by omega),by simpa using hh 1 (by omega),
    by simpa using hh 2 le_rfl⟩

theorem enlarged (d : Pair p k n t) (hl : n*s ≤ t*m) : Offers p k (p+m) (k+s) := by
  obtain ⟨Ω,i,hc,⟨u⟩⟩ := (circle_fold d.small s).pad ((rounded d.small.den).mpr hl)
  let f := u.pull d.slow (fun _ _ e => d.slow.map_adj e)
  let g := (Windows.intervals d.large).sum f
  have h₁ : f.colors 1 = f.colors 0 := by
    change u.colors (d.slow 1) = u.colors (d.slow 0)
    rw [d.idle.1,d.idle.2.1]
  have h₂ : f.colors 2 = f.colors 0 := by
    change u.colors (d.slow 2) = u.colors (d.slow 0)
    rw [d.idle.1,d.idle.2.2]
  have hp := d.large.lt
  have hk := d.depth
  refine arrange (a := Sum.inl (k:ZMod p)) (b := Sum.inl 0)
    (x := Sum.inl 1) (y := Sum.inl (1+k:ZMod p)) g
    (by rw [Fintype.card_sum,ZMod.card,hc]) ?_ ?_ ?_ ?_
  · dsimp only [g,Fold.sum,Windows.intervals]
    rw [h₁]
    have he := (Farey.slide d.large 0).flip
    rw [zero_add] at he
    simpa using (Windows.sum_step (Z := f.colors 0) he)
  · dsimp only [g,Fold.sum,Windows.intervals]
    rw [h₁,h₂,show (2:ZMod p) = 1+1 by norm_num]
    exact Windows.sum_step (Farey.slide d.large 1)
  · intro e
    have := cast_eq hp (show 1 < p by omega) (by simpa using Sum.inl.inj e)
    omega
  intro e
  have := d.large.room
  have := cast_eq (show 0 < p by omega) (show 1+k < p by omega) (by
    simpa using Sum.inl.inj e)
  omega

end FracDenom.Stars
