/-
The same circle works for a window enlarged by an arbitrary
palette at or above the upper slope. Its extra letters are
kept fixed on the four test positions.
-/
import FracDenom.WindowsOffer

open SimpleGraph Finset
namespace FracDenom.Windows
open Palettes Rings Farey

variable {p k n t m s : ℕ} {Ω V : Type}

theorem sum_step {X Y : Finset Ω} {Z : Finset V} {x y : Ω} (e : Change x y X Y) :
    Change (Sum.inl x) (Sum.inl y) (X.disjSum Z) (Y.disjSum Z) := by
  refine ⟨by simp [e.old],by simp [e.fresh],by simp [e.used],by simp [e.lost],?_⟩
  rintro (o|o) ho ho'
  · simpa using e.keep o (fun h => ho (congrArg Sum.inl h)) (fun h => ho' (congrArg Sum.inl h))
  simp

variable [NeZero p]

def intervals (h : Ratio p k) : Fold (circle p k) (ZMod p) k :=
  ⟨arc k,arc_card h.lt.le,fun _ _ e => disjoint_of_adj e⟩

theorem four (h : Ratio p k) (hk : 3 ≤ k)
    (f : Fold (circle p k) Ω s) (h₀ : ∀ j : ℕ, j ≤ 3 → f.colors j = f.colors 0) :
    Pattern ((intervals h).sum f) (fun i => Sum.inl (i.val:ZMod p))
      (fun i => Sum.inl ((i.val:ZMod p)+k)) := by
  have ht := h.room
  have hi (i : Fin 3) : i.val < p := by omega
  refine ⟨fun i j e => Fin.ext (cast_eq (hi i) (hi j) (add_right_cancel (Sum.inl.inj e))),
    fun i j e => Fin.ext (cast_eq (hi i) (hi j) (Sum.inl.inj e)),?_,?_,?_⟩
  · intro i
    exact inl_mem_disjSum.mpr (mem_arc.mpr ⟨i.val,by omega,zero_add _⟩)
  · intro i he
    obtain ⟨j,hj,hh⟩ := mem_arc.mp
      (show (i.val:ZMod p)+k ∈ arc k (0:ZMod p) from inl_mem_disjSum.mp he)
    rw [zero_add,← Nat.cast_add] at hh
    have := cast_eq (by omega) (by omega) hh
    omega
  intro i
  dsimp only [Fold.sum,intervals]
  have hu : f.colors ((i.val:ZMod p)+1) = f.colors i.val := by
    rw [← Nat.cast_succ,h₀ _ (by omega),h₀ _ (by omega)]
  rw [hu]
  exact sum_step (slide h _)

theorem enlarged [NeZero n] (d : Neighbors p k n t) (hl : n*s ≤ t*m) :
    Offers p k (p+m) (k+s) := by
  obtain ⟨Ω,i,hc,⟨u⟩⟩ := (circle_fold d.small s).pad ((rounded d.small.den).mpr hl)
  let g := descend d.large d.small (by have := d.gap; omega)
  let f := u.pull g (fun _ _ e => g.map_adj e)
  have he (j : ℕ) (hj : j ≤ 3) : f.colors j = f.colors 0 := by
    change u.colors (g j) = u.colors (g 0)
    rw [show g j = 0 from idle d.large d.small (by have := d.gap; omega) d.length j hj,show g 0 = 0 from by
      simpa using (idle d.large d.small (by have := d.gap; omega) d.length 0 (by omega))]
  exact (four d.large (by have := d.depth; omega) f he).offers
    (by rw [Fintype.card_sum,ZMod.card,hc])

end FracDenom.Windows
