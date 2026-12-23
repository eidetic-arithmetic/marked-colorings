/-
A single deficient block excludes every positive contribution from an oversized alphabet.
-/
import FracDenom.WholeShield
import FracDenom.BlocksIndex

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger
open Majority
variable {G H : I → I → Finset Ω} {d d' : X} {a' : Ω}
variable {E : Type} [Fintype E] {e : E → K} {D : E → X}
variable (p : Color I t κ m L) (q : Packing κ m g v)

include p q in
theorem zero (s : Bottom (cube L v) t f) (h : g x = g y)
    (n : one (cube L v) x f < one (cube L v) y f)
    (a : Fresh v d) (l : κ d = g u) : one (cube L v) u f = 0 := by
  have b : x ≠ y := fun w => n.ne (by rw [w])
  rw [q.one,q.one] at n
  obtain ⟨σ,c⟩ := Panels.exclude p (q.board f) (q.at_key f h) (q.path f y) (q.apart f b) n
  have ht := (s.low u (turn f {x} σ)).trans (charge p q a l _)
  apply Nat.eq_zero_of_le_zero
  refine ht.trans (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)).le
  intro z w
  obtain ⟨i,j,o,g,k⟩ := echo_mem.mp w
  exact o (c (protects p q h b a l g) (protects p q h b a l k))

variable [Fintype K] [DecidableEq K]

include p q in
theorem necessary (z : Extras κ v e D) (hg : Function.Surjective g) :
    Blocks.Fits m (Blocks.count e) t (Fintype.card I-2) ∨
    Blocks.Fits m (Blocks.count e) (t+1) 0 := by
  obtain ⟨f,s⟩ := bottom (system p q)
  obtain ⟨r,w⟩ := tops (fun x => one (cube L v) x f) hg
  let value (k : K) := one (cube L v) (r k) f
  rcases count_tops p q s w with h|⟨h,x,y,l,n⟩
  · refine .inl ⟨value,h,?_⟩
    rw [Blocks.sum_count]
    have a := budget p q z f (fun j => r (e j)) (fun j => (w.key _).symm)
    exact Nat.le_sub_of_add_le a
  refine .inr ⟨value,h,?_⟩
  rw [Blocks.sum_count]
  exact (sum_eq_zero fun j _ => zero p q s l n (z.fresh j)
    ((z.key j).trans (w.key _).symm)).le

end FracDenom.Whole
