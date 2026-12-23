/-
Every input star is the inverse image of an output star.
Thus every endomorphism of the distance graph is injective.
-/
import FracDenom.TableInverse

open Finset
namespace FracDenom.Interpolation
variable {Ω : Type} [DecidableEq Ω] {U X Y : Finset Ω} {a t : ℕ}
    {f : Finset Ω → Finset Ω}

theorem centers (h : Preserves U t a f) (hn : t+2^t*t*t < U.card)
    (ht : t+a ≤ U.card) (ha : a ≤ t) :
    ∀ A ∈ U.powersetCard a, ∃ T ∈ U.powersetCard a, inverse U t f T = column U t A := by
  classical
  choose! c hc he using h.back hn ha
  let w (S : Finset Ω) := ((U.powersetCard a).filter fun T => c T = S).card
  have hh (B) (hb : B ∈ U.powersetCard t) : ∑ S ∈ B.powersetCard a, w S = t.choose a := by
    unfold w
    rw [sum_card_fiberwise_eq_card_filter]
    have hs : ((U.powersetCard a).filter fun T => c T ∈ B.powersetCard a) =
        (f B).powersetCard a := by
      ext T
      rw [mem_filter]
      by_cases e : T ∈ U.powersetCard a
      · have hf : T ⊆ f B ↔ c T ⊆ B := by
          have hj : B ∈ inverse U t f T ↔ B ∈ column U t (c T) := by rw [he T e]
          simpa [inverse,column,hb] using hj
        rw [and_iff_right e,mem_powersetCard,mem_powersetCard,
          (mem_powersetCard.mp (hc T e)).2,(mem_powersetCard.mp e).2,hf]
      exact iff_of_false (fun hu => e hu.1) (fun hu =>
        e (powersetCard_mono (mem_powersetCard.mp (h.maps _ hb)).1 hu))
    rw [hs,card_powersetCard,(mem_powersetCard.mp (h.maps _ hb)).2]
  have hw (B) (hb : B ∈ U.powersetCard t) :
      ∑ S ∈ B.powersetCard a, ((w S:ℤ)-1) = 0 := by
    rw [sum_sub_distrib,← Nat.cast_sum,hh B hb,sum_const,card_powersetCard,
      (mem_powersetCard.mp hb).2]
    simp
  intro A hA
  have ho := rank (f := fun S => (w S:ℤ)-1) ha ht hw _ hA
  have hp : 0 < w A := by omega
  obtain ⟨T,hT⟩ := card_pos.mp hp
  obtain ⟨ht,rfl⟩ := mem_filter.mp hT
  exact ⟨T,ht,he _ ht⟩

theorem core (h : Preserves U t a f) (hn : t+2^t*t*t < U.card)
    (ht : t+a ≤ U.card) (ha : a ≤ t) (hp : 0 < a) :
    Set.InjOn f ↑(U.powersetCard t) := by
  intro X hx Y hy hxy
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
  obtain ⟨hu,hv⟩ := mem_powersetCard.mp hy
  apply eq_of_powersetCard_eq (hc.trans hv.symm) hp.ne' (ha.trans_eq hc.symm)
  ext A
  by_cases e : A ∈ U.powersetCard a
  · obtain ⟨T,hT,he⟩ := centers h hn ht ha _ e
    have hh : X ∈ column U t A ↔ Y ∈ column U t A := by
      rw [← he]
      change X ∈ U.powersetCard t at hx
      change Y ∈ U.powersetCard t at hy
      simp [inverse,hx,hy,hxy]
    simp only [mem_column,show X ∈ U.powersetCard t from hx,show Y ∈ U.powersetCard t from hy,
      true_and] at hh
    rw [mem_powersetCard,mem_powersetCard,hh]
  exact iff_of_false (fun he => e (powersetCard_mono hs he)) (fun he => e (powersetCard_mono hu he))

end FracDenom.Interpolation
