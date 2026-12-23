/-
The ordinary price decides on which side of two a graph sits.
A single positive tight fold then gives a uniform capacity.
-/
import FracDenom.LowEndpoint

open SimpleGraph Finset
namespace FracDenom.Low
open Swing Interpolation

variable {V : Type} {G : SimpleGraph V} {s : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

theorem to_two (hs : 0 < s) (hu : HasFold G s (2*s)) : HasFold G 1 2 := by
  classical
  obtain ⟨Ω,i,he,⟨v⟩⟩ := hu
  let w := v.relabel (Fintype.equivFinOfCardEq he)
  let c : Fin (2*s) := ⟨0,by omega⟩
  let b := fun x => decide (c ∈ w.colors x)
  refine ⟨Bool,inferInstance,Fintype.card_bool,⟨⟨fun x => {b x},fun _ => card_singleton _,?_⟩⟩⟩
  intro x y h
  rw [disjoint_singleton]
  unfold b
  rw [complement rfl w h]
  by_cases e : c ∈ w.colors x <;> simp [e]

theorem strict (hf : Price f) (hp : 3 ≤ f 1) (s : ℕ) (hs : 0 < s) : 2*s < f s := by
  obtain ⟨V,i,G,hg⟩ := hf
  by_contra! hu
  have hh := (to_two hs (foldPrice.le.mp ((hg s).trans_le hu))).bound
  rw [hg] at hh
  omega

theorem exists_scale (hf : Price f) (hp : 3 ≤ f 1) : ∃ k, Scale f k := by
  classical
  obtain ⟨V,i,G,hg⟩ := hf
  have he : f = foldPrice G := (funext hg).symm
  subst f
  have hu : Price (foldPrice G) := ⟨V,i,G,fun _ => rfl⟩
  obtain ⟨q,hq,ht,_⟩ := small_tight_fold G
  refine ⟨q,hu,hq,fun s => ?_⟩
  have hl := (foldPrice.series G).mult_le q s
  rw [mul_comm q s,foldPrice.mult ht,mul_comm s (foldPrice G q)] at hl
  exact (Nat.mul_le_mul_right s (strict hu hp q hq)).trans hl

theorem necessary_first (h : Universal f E) : 3 ≤ f 1 := by
  have := necessary_strict h 1 Nat.one_pos
  omega

theorem necessary_scalar (h : Universal f E) : Scalar f E := by
  refine ⟨h.price,fun t ht => ?_⟩
  obtain ⟨V,i,G,a,q⟩ := h.some {t}
  refine ⟨V,i,G,fun s => ?_⟩
  have hl := q.floor (foldPrice.has G s)
  rw [bump]
  rcases eq_or_ne s t with rfl|he
  · have hu := (q.extra (s := s) (Nat.lt_succ_self _) Empty.elim).has.bound
    have hh : ¬foldPrice G s ≤ f s := by
      intro e
      obtain ⟨_,hx⟩ := (q.fits s).mp (foldPrice.le.mp e)
      exact hx ht (mem_singleton_self _)
    simp; omega
  rw [ite_eq_right he,add_zero]
  exact le_antisymm ((q.fits s).mpr ⟨Empty.elim,fun _ => mt mem_singleton.mp he⟩).bound hl

end FracDenom.Low
