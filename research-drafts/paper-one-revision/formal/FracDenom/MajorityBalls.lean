/-
Every free name belongs to its unique ball, indexed by a zero of the varying coordinate.
-/
import FracDenom.MajorityPattern

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

variable (p : Cover 2 P Q R M F) (g : Pattern P Q R M F y z)
include g

theorem Pattern.second : Q y = 0 := by simp [g.qy]

theorem Pattern.third : R z = 0 := by simp [g.rz]

include p

theorem Pattern.ball (ha : a ∈ M) :
    ∃ x ∈ emptyAt P, a ∈ stock M F x y ∧ Around (F a) x y z := by
  obtain ⟨x,hx,j,hj,h₁⟩ := g.left.all a ha
  obtain ⟨k,hk,u,_,h₂⟩ := g.right.all a ha
  have hy : j = y := by
    have h := at_zero.mp hj
    rw [g.qy] at h
    split at h
    · assumption
    contradiction
  have hz : k = z := by
    have h := at_zero.mp hk
    rw [g.rz] at h
    split at h
    · assumption
    contradiction
  have hu : u = x :=
    (p.free a ha).rot.rot.perp (stock_mem.mp h₂).2 (stock_mem.mp h₁).2
  subst j k u
  exact ⟨x,hx,h₁,(p.free a ha).around (stock_mem.mp h₁).2 (stock_mem.mp h₂).2⟩

theorem Pattern.per_zero (hx : x ∈ emptyAt P) :
    ∃! a, a ∈ stock M F x y ∧ Around (F a) x y z := by
  obtain ⟨a,ha⟩ := card_pos.mp (p.stock_pos hx (at_zero.mpr g.second))
  obtain ⟨u,_,hu,hb⟩ := g.ball p (stock_mem.mp ha).1
  have he := (stock_dis p.free hu ha).1
  subst u
  exact ⟨a,⟨ha,hb⟩,fun _ h => g.left.uniq h.1 ha⟩

end FracDenom.Majority
