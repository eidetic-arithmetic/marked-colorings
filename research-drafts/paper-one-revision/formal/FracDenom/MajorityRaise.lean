/-
Adding one entire coordinate raises its weight by one and fixes the other two.
-/
import FracDenom.MajorityAppend

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U : I → Finset Ω} {W : I → I → I → Finset Ω}
variable {x y z a b i j k : I} {t : ℕ} {σ : Equiv.Perm I}

noncomputable def bump (W : I → I → I → Finset Ω) (i j k : I) :=
  (W i j k).disjSum {i}

theorem Cube.bumped (p : Cube t W) : Cube (t+1) (bump W) where
  size := p.size
  names := by rw [Fintype.card_sum,mul_add,mul_one]; have := p.names; omega
  lists i j k := by rw [bump,card_disjSum,p.lists,card_singleton]
  apart := by
    intro i j k l m n h g e
    apply Finset.disjoint_left.mpr
    rintro (a|a) ha hb
    · exact Finset.disjoint_left.mp (p.apart h g e) (inl_mem_disjSum.mp ha) (inl_mem_disjSum.mp hb)
    exact h ((mem_singleton.mp (inr_mem_disjSum.mp ha)).symm.trans
      (mem_singleton.mp (inr_mem_disjSum.mp hb)))

theorem bump_first (p : Cube t W) (σ : Equiv.Perm I) : weight (bump W) σ = weight W σ + 1 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by have := p.size; omega)
  simp only [weight,bump,fun U i => echoes_fixed U p.size i]
  exact inf_shift (fun i => (echoes fun j => W i j (σ j)).card) (Classical.choice this)

theorem bump_second (W : I → I → I → Finset Ω) (σ : Equiv.Perm I) :
    weight (cycle (bump W)) σ = weight (cycle W) σ := by
  simp only [weight,cycle,bump,fun U => echoes_moving U σ.injective]

theorem bump_third (W : I → I → I → Finset Ω) (σ : Equiv.Perm I) :
    weight (cycle (cycle (bump W))) σ = weight (cycle (cycle W)) σ := by
  have hg : Function.Injective fun x : I => x := fun _ _ h => h
  simp only [weight,cycle,bump,fun U => echoes_moving U hg]

theorem Model.raise {f g h : Equiv.Perm I → ℕ} (p : Model t f g h) :
    Model (t+1) (fun σ => f σ+1) g h := by
  obtain ⟨Ω,w,W,p,r⟩ := p
  refine ⟨_,_,_,p.bumped,fun σ => ?_⟩
  rw [bump_first p,bump_second,bump_third,(r σ).1,(r σ).2.1,(r σ).2.2]
  simp

end FracDenom.Majority
