/-
All inverse images of stars have the same size. Count the
incidences first by the image points and then by the centers.
-/
import FracDenom.TableFamily

open Finset
namespace FracDenom.Interpolation
variable {Ω : Type} [DecidableEq Ω] {U X Y : Finset Ω} {a t : ℕ}
    {f : Finset Ω → Finset Ω}

structure Preserves (U : Finset Ω) (t a : ℕ) (f : Finset Ω → Finset Ω) : Prop where
  maps : ∀ X ∈ U.powersetCard t, f X ∈ U.powersetCard t
  edges : ∀ X ∈ U.powersetCard t, ∀ Y ∈ U.powersetCard t,
    (X ∩ Y).card < a → (f X ∩ f Y).card < a

def inverse (U : Finset Ω) (t : ℕ) (f : Finset Ω → Finset Ω) (T : Finset Ω) :=
  (U.powersetCard t).filter fun X => T ⊆ f X

theorem incidences (hf : ∀ X ∈ U.powersetCard t, f X ∈ U.powersetCard t) (a : ℕ) :
    ∑ T ∈ U.powersetCard a, (inverse U t f T).card =
      ∑ _X ∈ U.powersetCard t, t.choose a := by
  simp only [inverse,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hf X hx)
  rw [← card_filter,show ((U.powersetCard a).filter fun T => T ⊆ f X) =
    (f X).powersetCard a from ?_,card_powersetCard,hc]
  ext T
  exact mem_filter.trans ⟨fun h => mem_powersetCard.mpr ⟨h.2,(mem_powersetCard.mp h.1).2⟩,
    fun h => ⟨powersetCard_mono hs h,(mem_powersetCard.mp h).1⟩⟩

variable (h : Preserves U t a f) (hn : t+2^t*t*t < U.card) (ha : a ≤ t)

include h in
theorem Preserves.inter {T : Finset Ω} (ht : T ∈ U.powersetCard a) :
    ∀ X ∈ inverse U t f T, ∀ Y ∈ inverse U t f T, a ≤ (X ∩ Y).card := by
  intro X hx Y hy
  obtain ⟨hx,hX⟩ := mem_filter.mp hx
  obtain ⟨hy,hY⟩ := mem_filter.mp hy
  exact le_of_not_gt fun e => (h.edges _ hx _ hy e).not_ge
    ((mem_powersetCard.mp ht).2.ge.trans (card_le_card (subset_inter hX hY)))

include h hn ha in
theorem Preserves.back :
    ∀ T ∈ U.powersetCard a, ∃ A ∈ U.powersetCard a, inverse U t f T = column U t A := by
  have hh (T) (ht : T ∈ U.powersetCard a) :
      (inverse U t f T).card ≤ (column U t T).card :=
    (maximum_size hn ha (filter_subset ..) (h.inter ht)).trans_eq (column_size ht ha).symm
  have he := (sum_eq_sum_iff_of_le hh).mp ((incidences h.maps a).trans
    (incidences (t := t) (U := U) (f := id) (fun _ hx => hx) a).symm)
  intro T ht
  exact center hn ha (filter_subset ..) (h.inter ht) ((he T ht).trans (column_size ht ha)).ge

end FracDenom.Interpolation
