/-
The initial indices, the progression and the last few positive errors exhaust all loose tests.
-/
import FracDenom.StepCountGaps

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def allowance (r c u : ℕ) := if c*u+1 = r then 0 else (u-1)/2

theorem Run.skip (h : Run d a r j c u m l) (v : Slope d a) (hs : Good d a s) (hu : s < u) :
    c*u+1 ≠ r := by
  intro he
  have hm := Nat.mul_lt_mul_of_pos_left h.early h.drop
  have hw := congrArg (· * u) h.eq
  rw [add_mul,mul_right_comm c] at hw
  have hl := h.short
  rw [mul_comm r] at hl
  have hh : a*u < d := by
    apply lt_of_mul_lt_mul_right _ (h.up.trans h.under).le
    rw [mul_right_comm a u,hw,mul_comm d,← he,add_mul,one_mul]
    omega
  exact (hs.rise v).not_ge ((Nat.mul_le_mul_left a hu).trans hh.le)

theorem Run.before (h : Run d a r j c u m l) (v : Slope d a) (w : Loose d a E)
    (hu : ∀ s ∈ E, s < u) : E.card ≤ allowance r c u := by
  rw [← card_range (allowance ..)]
  apply card_le_card_of_injOn (fun t => (t-1)/2)
  · intro s hs
    have he := (w s hs).1
    have := he.gap h.head.1 v (hu s hs)
    have := he.pos
    apply mem_range.mpr
    dsimp only
    rw [allowance,ite_eq_right (h.skip v he (hu s hs))]
    omega
  intro s hs t ht eq
  have h₁ := (w s hs).1
  have h₂ := (w t ht).1
  have := h₁.pos
  have := h₂.pos
  dsimp only at eq
  rcases lt_trichotomy s t with h|h|h
  · have := h₁.gap h₂ v h; omega
  · exact h
  have := h₂.gap h₁ v h; omega

theorem Run.count (h : Run d a r j c u m l) (v : Slope d a) (w : Loose d a E) :
    E.card ≤ m+l+allowance r c u := by
  let A := E.filter (fun t => t < u)
  let F := E.filter (fun t => ¬ t < u)
  let C := F.filter (fun t => err d a t ≤ l)
  let K := F.filter (fun t => ¬ err d a t ≤ l)
  have he : A.card + F.card = E.card := card_filter_add_card_filter_not ..
  have hf : C.card + K.card = F.card := card_filter_add_card_filter_not ..
  have ha : A.card ≤ allowance r c u :=
    h.before v (fun _ hx => w _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  have hc : C.card ≤ l := by
    rw [← show (Icc 1 l).card = l by rw [Nat.card_Icc]; omega]
    apply card_le_card_of_injOn (err d a)
    · intro t ht
      obtain ⟨ht',hl⟩ := mem_filter.mp ht
      obtain ⟨hv,hw⟩ := w t (mem_filter.mp ht').1
      exact mem_Icc.mpr ⟨v.early hv.pos hw,hl⟩
    intro s hs t ht eq
    have hv := (w s (mem_filter.mp (mem_filter.mp hs).1).1).1
    have hw := (w t (mem_filter.mp (mem_filter.mp ht).1).1).1
    rcases le_total s t with hu|hu
    · exact v.distinct hv.pos hw.le hu eq
    exact (v.distinct hw.pos hv.le hu eq.symm).symm
  have hk : K.card ≤ m := by
    let P := (range m).image (fun i => u+i*r)
    refine (card_le_card (show K ⊆ P from ?_)).trans (card_image_le.trans_eq (card_range _))
    intro t ht
    obtain ⟨ht',hl⟩ := mem_filter.mp ht
    obtain ⟨ht'',hu⟩ := mem_filter.mp ht'
    obtain ⟨i,hi,he⟩ := ((h.classify (w t ht'').1).resolve_left hu).resolve_right hl
    exact mem_image.mpr ⟨i,mem_range.mpr hi,he.symm⟩
  omega

end FracDenom.StepCount
