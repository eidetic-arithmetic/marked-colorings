/-
Increasing a selected weight separately by any number of units.
-/
import FracDenom.ControllerNecessary

open Finset
namespace FracDenom.Controller


open Witness Merger Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I} {w a b : X}

variable {W H : X → Frame X I → ℕ} {n : ℕ}


def Realizes (U : Finset X) (t : ℕ) (W : X → Frame X I → ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (F : (X → I) → Finset Ω),
    System U t F ∧ ∀ y ∈ U, ∀ f, one F y f = W y f

noncomputable def add (F : (X → I) → Finset Ω) (x : X) (v : X → I) :=
  (F v).disjSum {v x}

theorem promote (p : System U t F) (hx : x ∈ U) : System U (t+1) (add F x) where
  size := p.size
  names := by rw [Fintype.card_sum,mul_add,mul_one]; have := p.names; omega
  lists v := by rw [add,card_disjSum,p.lists,card_singleton]
  apart := by
    intro v w d
    apply disjoint_left.mpr
    rintro (i|i) a b
    · exact disjoint_left.mp (p.apart d) (inl_mem_disjSum.mp a) (inl_mem_disjSum.mp b)
    exact d x hx ((mem_singleton.mp (inr_mem_disjSum.mp a)).symm.trans
      (mem_singleton.mp (inr_mem_disjSum.mp b)))
  same := by
    intro v w d
    rw [add,add,p.same d,d _ hx]

theorem added (p : System U t F) (x y : X) (f : Frame X I) :
    one (add F x) y f = one F y f + if y=x then 1 else 0 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by have := p.size; omega)
  by_cases e : y=x
  · subst y
    simp only [one,face,axis,add,mix,mem_singleton,↓reduceIte,fun U i => echoes_fixed U p.size i]
    exact inf_shift _ (Classical.choice this)
  simp only [one,face,axis,add,mix,mem_singleton,e,Ne.symm e,↓reduceIte,
    fun U => echoes_moving U (f x).injective,add_zero]

theorem Realizes.more (p : Realizes U t W) (hx : x ∈ U) (n : ℕ) :
    Realizes U (t+n) (fun y f => W y f + if y=x then n else 0) := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    obtain ⟨Ω,h,F,q,r⟩ := ih
    refine ⟨_,_,_,promote q hx,fun y hy f => ?_⟩
    rw [added q,r _ hy f]
    dsimp only
    split <;> omega

end FracDenom.Controller
