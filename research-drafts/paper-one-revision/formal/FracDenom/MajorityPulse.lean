/-
In each first-direction column the only possible repeated name is the one indexed by that column.
-/
import FracDenom.MajoritySeed

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U : I → Finset Ω} {W : I → I → I → Finset Ω}
variable {x y z a b i j k : I} {t : ℕ} {σ : Equiv.Perm I}

theorem seed_repeat {p : Tokens y z}
    (h : p ∈ echoes fun j => seed y z a b i j (σ j)) :
    p = .inl i ∧ σ y ≠ z := by
  obtain ⟨j,k,hn,hj,hk⟩ := echo_mem.mp h
  rcases p with u|u|u <;> simp only [seed,inl_mem_disjSum,inr_mem_disjSum] at hj hk
  · have h₁ := fill_near hj
    have h₂ := fill_near hk
    unfold Near at h₁ h₂
    have hg := σ.injective.ne hn
    have he : u=i := by grind
    refine ⟨congrArg _ he,fun e => ?_⟩
    have h₃ : y=j := σ.injective (by grind)
    have h₄ : y=k := σ.injective (by grind)
    exact hn (h₃.symm.trans h₄)
  · exact (hn ((normal_index hj).symm.trans (normal_index hk))).elim
  exact (σ.injective.ne hn ((normal_index hj).symm.trans (normal_index hk))).elim

theorem seed_line (y z a b i : I) (σ : Equiv.Perm I) :
    (echoes fun j => seed y z a b i j (σ j)).card = if σ y = z then 0 else 1 := by
  split
  next he =>
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem (fun _ h => (seed_repeat h).2 he)
  next he =>
    apply card_eq_one.mpr
    refine ⟨.inl i,?_⟩
    have hs : σ.symm z ≠ y := fun g => he (by rw [← g,Equiv.apply_symm_apply])
    ext u
    rw [mem_singleton]
    refine ⟨fun h => (seed_repeat h).1,?_⟩
    rintro rfl
    exact echo_mem.mpr ⟨σ.symm z,y,hs,by simp [seed,fill,hs],by simp [seed,fill,he]⟩

theorem seed_weight (y z a b : I) (σ : Equiv.Perm I) :
    weight (seed y z a b) σ = if σ y = z then 0 else 1 := by
  have : Nonempty I := ⟨y⟩
  let f := fun i => (echoes fun j => seed y z a b i j (σ j)).card
  obtain ⟨i,h⟩ := Nat.sInf_mem (show (Set.range f).Nonempty from ⟨_,y,rfl⟩)
  exact h.symm.trans (seed_line ..)

end FracDenom.Majority
