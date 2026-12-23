/-
Leaving a cell from an unused tip costs the full spacing, even
after another pair of tips is joined.
-/
import FracDenom.DistantControl

open SimpleGraph
namespace FracDenom.Distant.Mount
open Girth

variable {U V W : Type} [Fintype U] [DecidableEq U] {p k g d : ℕ}
    (B : Mount V W U p k g d) (F : SimpleGraph V) {a b i j : V}

theorem delay (ha : i ≠ a) (hb : i ≠ b) {x y : V × U}
    (w : (B.net F ⊔ edge (B.tip a) (B.tip b)).Walk x y) (hx : i = x.1) (hy : i ≠ y.1)
    (q : B.Q.Walk (B.port none) x.2) : g ≤ q.length + w.length := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons x z y e w ih =>
    rcases e with (e|e)|e
    · have h := ih (hx.trans e.1) hy (q.concat e.2)
      rw [Walk.length_concat] at h
      rw [Walk.length_cons]
      omega
    · have hm := B.far none (some (B.slot x.1 z.1)) (by simp) (q.copy rfl e.2.1)
      rw [Walk.length_copy] at hm
      exact hm.trans (Nat.le_add_right ..)
    · rcases ((edge_adj ..).mp e).1 with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact (ha hx).elim
      · exact (hb hx).elim

theorem far_edge (ha : i ≠ a) (hb : i ≠ b) (h : i ≠ j) :
    Far (B.net F ⊔ edge (B.tip a) (B.tip b)) g (B.tip i) (B.tip j) := by
  intro w
  have hm : g ≤ 0 + w.length := B.delay F ha hb w rfl h .nil
  omega

theorem far_net (h : i ≠ j) : Far (B.net F) g (B.tip i) (B.tip j) := by
  intro w
  simpa using B.far_edge F h h h (w.mapLe le_sup_left)

end FracDenom.Distant.Mount
