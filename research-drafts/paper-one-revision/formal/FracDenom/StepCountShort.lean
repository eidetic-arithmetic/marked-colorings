/-
Putting the folds into intervals of the combined weight gives a short step.
-/
import FracDenom.StepCountSpacing

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def weight (d a t : ℕ) := d-2*err d a t+t

theorem close_points (v : Slope d a) (w : Loose d a E) (hB : 0 < B) (he : d/B < E.card) :
    ∃ s t, Good d a s ∧ Good d a t ∧ s < t ∧
      (t-s)+2*(err d a s-err d a t) < 2*B := by
  let A := insert d E
  have hh (t) (ht : t ∈ A) : Good d a t := by
    rcases mem_insert.mp ht with rfl|h
    · exact v.last
    exact (w _ h).1
  have hn : d ∉ E := fun h => (w _ h).2.false
  have hc : (range (d/B+1)).card < A.card := by
    rw [card_range,card_insert_of_notMem hn]
    omega
  have hv (t) (ht : t ∈ A) : weight d a t/(2*B) ∈ range (d/B+1) := by
    rw [mem_range,Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm _ (2*B),
      show 2*B*(d/B+1) = 2*(B*(d/B+1)) by ring]
    have hm := Nat.lt_mul_div_succ d hB
    have := (hh t ht).le
    unfold weight
    omega
  have step (s t) (hs : s ∈ A) (ht : t ∈ A) (hl : s < t)
      (hu : weight d a s/(2*B) = weight d a t/(2*B)) :
      t-s+2*(err d a s-err d a t) < 2*B := by
    have ha := Nat.div_add_mod (weight d a s) (2*B)
    have hb := Nat.div_add_mod (weight d a t) (2*B)
    have hm := Nat.mod_lt (weight d a t) (by omega : 0 < 2*B)
    rw [hu] at ha
    have := (hh s hs).half v
    have := (hh t ht).half v
    have := (hh t ht).record _ (hh s hs).pos hl
    unfold weight at ha hb hm
    omega
  obtain ⟨s,hs,t,ht,hst,hu⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun t => weight d a t/(2*B)) (fun t => hv t)
  rcases hst.lt_or_gt with h|h
  · exact ⟨s,t,hh s hs,hh t ht,h,step s t hs ht h hu⟩
  exact ⟨t,s,hh t ht,hh s hs,h,step t s ht hs h hu.symm⟩

end FracDenom.StepCount
