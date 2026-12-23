/-
One frame on a finite set of positions. The lists may ignore positions outside the active set.
-/
import FracDenom.WitnessClassify

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


structure System (U : Finset X) (t : ℕ) (F : (X → I) → Finset Ω) : Prop where
  size : 3 ≤ Fintype.card I
  names : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I
  lists : ∀ v, (F v).card = t
  apart : ∀ ⦃v w⦄, (∀ x ∈ U, v x ≠ w x) → Disjoint (F v) (F w)
  same : ∀ ⦃v w⦄, (∀ x ∈ U, v x = w x) → F v = F w

noncomputable def face (F : (X → I) → Finset Ω) (f : Frame X I) (S : Finset X) :=
  axis (fun i j => F (mix f S i j))

noncomputable def one (F : (X → I) → Finset Ω) (x : X) (f : Frame X I) :=
  face F f {x}

theorem System.read (p : System U t F) (f : Frame X I) (S : Finset X) :
    Reading t (fun i j => F (mix f S i j)) := by
  apply reading _ p.size p.names
  refine ⟨fun _ _ => p.lists _,?_⟩
  intro i j k l h g
  apply p.apart
  intro x _
  by_cases e : x ∈ S <;> simp [mix,e,h,g]

theorem System.blank (p : System U t F) (f : Frame X I) : face F f ∅ = 0 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<3) p.size)
  let i := Classical.arbitrary I
  apply Nat.eq_zero_of_le_zero
  refine (Nat.sInf_le (Set.mem_range_self (i:=i) (f:=fun k =>
    (echoes fun j => F (mix f ∅ k j)).card))).trans ?_
  apply card_eq_zero.mpr _ |>.le
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨j,k,h,hj,hk⟩ := echo_mem.mp ha
  exact Finset.disjoint_left.mp (p.apart (v:=mix f ∅ i j) (w:=mix f ∅ i k)
    (by intro x _; simp [mix,h])) hj hk

variable [Fintype X]

theorem System.sum (p : System U t F) (f : Frame X I) (S : Finset X) :
    face F f S + face F f Sᶜ = t := by
  have he : (fun i j => F (mix f Sᶜ i j)) = (fun i j => F (mix f S j i)) := by
    funext i j
    congr 1
    funext x
    by_cases h : x ∈ S <;> simp [mix,h]
  unfold face
  rw [he]
  exact (p.read f S).sum

end FracDenom.Merger
