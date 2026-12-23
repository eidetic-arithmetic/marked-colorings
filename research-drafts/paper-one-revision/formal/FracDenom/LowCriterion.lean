/-
The scalar criterion with no prior assumption on the proposed
prices. The ordinary comparison price three is the exact cutoff.
-/
import FracDenom.LowStrict

open SimpleGraph Finset
namespace FracDenom.Low
open Swing Interpolation

variable {I J : Type} {f : ℕ → ℕ} {E : Finset ℕ} {R : Policy f I J}
    {t k : ℕ}

theorem Program.restrict (h : Program f (fun A => onlyAt E (R A))) :
    Realizes f E R := by
  obtain ⟨d,C,B,hc,hb,u⟩ := h
  refine ⟨d,C,B,hc,hb,fun N hn => ?_⟩
  obtain ⟨V,i,G,a,hv,q⟩ := u N hn
  exact ⟨V,i,G,a,hv,q.base,q.optional,q.geometry,fun A =>
    ⟨(q.answer A).floor,(q.answer A).budget,(q.answer A).extra⟩⟩

theorem Scale.realize [Fintype I] [Fintype J] (h : Scale f k)
    (he : ∀ t ∈ E, Price (bump f t)) (R : Policy f I J) :
    Realizes f E R ↔ Coherent E R := by
  refine ⟨Realizes.coherent,fun hr => ?_⟩
  have hu : Offers f (table (fun A => onlyAt E (R A))) := finite h he hr.invariant
  apply Program.restrict
  refine run h hu (fun _ _ e s X hx he => (hr _ he).2 e _ (hx he)) ?_
  intro A X hz
  have ht : Input f k 0 := ⟨h,he _ hz⟩
  exact (Nat.lt_irrefl _ ht.pos_fold).elim

theorem criterion (f : ℕ → ℕ) (E : Finset ℕ) :
    Universal f E ↔ 3 ≤ f 1 ∧ Scalar f E := by
  refine ⟨fun h => ⟨necessary_first h,necessary_scalar h⟩,?_⟩
  rintro ⟨hp,hf,he⟩
  obtain ⟨k,h⟩ := exists_scale hf hp
  exact fun _ _ _ _ R => h.realize he R

theorem Scale.independent (h : Scale f k) (t : ℕ) :
    Price (bump f t) ↔ Erasure.Gap f t :=
  Erasure.independent (a := 2*k+1) (b := k) ⟨h.pos,by omega,by simp⟩ h.slope h.fits t

theorem unrestricted (f : ℕ → ℕ) (E : Finset ℕ) :
    Universal f E ↔ 3 ≤ f 1 ∧ Price f ∧ ∀ t ∈ E, Erasure.Gap f t := by
  rw [criterion]
  refine and_congr_right fun hp => and_congr_right fun hf => ?_
  obtain ⟨k,h⟩ := exists_scale hf hp
  exact forall_congr' fun t => forall_congr' fun _ => h.independent t

end FracDenom.Low
