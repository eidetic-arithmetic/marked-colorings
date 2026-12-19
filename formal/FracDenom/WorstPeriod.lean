/-
Any worst request of sufficiently large size contains a full optimal
block from some maximizing letter. Subtracting it gives the recurrence.
-/
import FracDenom.PeakPeriod

open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace FracDenom
namespace Reading
noncomputable section
open Corner
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {a : V} {b : I → V} {s d : ℕ} (r : Reading)

lemma loss (h : FreeMarks G a b) {w : Fin s → I → Bool}
    (hw : r.worst G a b s = r.cost G a b w) (u : I → Bool) :
    ((univ.filter fun i => w i = u).card : ℝ) * (peak G a b - rate G a b u) ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have hle := r.lower h s
  rw [hw] at hle
  have hu := hle.trans (r.cost_bound h w)
  calc
    _ = ∑ j ∈ univ.filter (fun i => w i = u), (peak G a b - rate G a b (w j)) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    _ ≤ ∑ j, (peak G a b - rate G a b (w j)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sub_nonneg.mpr (le_peak _ _ _ _))
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith

theorem many_max (h : FreeMarks G a b) (d : ℕ) :
    ∃ B, ∀ s ≥ B, ∀ w : Fin s → I → Bool, r.worst G a b s = r.cost G a b w →
      ∃ u, rate G a b u = peak G a b ∧ d ≤ (univ.filter fun j => w j = u).card := by
  have cap (u : I → Bool) : ∃ k : ℕ, rate G a b u ≠ peak G a b →
      ((Fintype.card V - 1 : ℕ) : ℝ) < k * (peak G a b - rate G a b u) := by
    by_cases hu : rate G a b u = peak G a b
    · exact ⟨0,fun e => (e hu).elim⟩
    have hp := sub_pos.mpr ((le_peak G a b u).lt_of_ne hu)
    obtain ⟨k,hk⟩ := exists_nat_gt (((Fintype.card V - 1 : ℕ) : ℝ) / (peak G a b - rate G a b u))
    exact ⟨k,fun _ => (div_lt_iff₀ hp).mp hk⟩
  choose k hk using cap
  refine ⟨(∑ u, (k u+d))+1,fun s hs w hw => ?_⟩
  by_contra! hn
  have hc (u) : (univ.filter fun j => w j = u).card ≤ k u + d := by
    by_cases hu : rate G a b u = peak G a b
    · exact (hn u hu).le.trans (Nat.le_add_left _ _)
    have hl := (r.loss h hw u).trans_lt (hk u hu)
    have he := lt_of_mul_lt_mul_right hl (sub_nonneg.mpr (le_peak G a b u))
    exact (show (univ.filter fun j => w j = u).card ≤ k u by exact_mod_cast he.le).trans
      (Nat.le_add_right _ _)
  have hle := sum_le_sum (s := univ) fun u _ => hc u
  rw [sum_card_fiberwise_eq_card_filter] at hle
  simp only [mem_univ,filter_true,card_univ,Fintype.card_fin] at hle
  omega

/-- Each simultaneous tight block gives an eventual period of the error. -/
theorem common_step (h : FreeMarks G a b) (hd : 0 < d) (hc : Common G a b d) :
    ∃ B, ∀ s ≥ B, (r.worst G a b (d+s) : ℝ) = d * peak G a b + r.worst G a b s := by
  obtain ⟨m,hm,hf⟩ := common_size hc
  obtain ⟨B,hB⟩ := r.many_max h d
  have hs (n : ℕ) (hn : B ≤ n) : r.worst G a b (d+n) ≤ m + r.worst G a b n := by
    obtain ⟨w,hw⟩ := r.achieves G a b (d+n)
    obtain ⟨u,hu,hc'⟩ := hB (d+n) (by omega) w hw
    rw [hw]; exact r.replace h hc' (hf u hu)
  obtain ⟨N,hN⟩ := stabilize_linear hd hm (r.lower h) hs
  exact ⟨N,fun n hn => by rw [hN n hn,Nat.cast_add,hm]⟩

def error (G : SimpleGraph V) (a : V) (b : I → V) (s : ℕ) :=
  (r.worst G a b s : ℝ) - s * peak G a b

/-- One period is the lcm of the gcds of the tight scales of the maximizing graphs. -/
theorem periodic (h : FreeMarks G a b) :
    ∃ B, ∀ s ≥ B, r.error G a b (period G a b + s) = r.error G a b s := by
  let D := period G a b
  obtain ⟨N,hN⟩ := common_iff G a b
  let d := (N+1)*D
  have hD : 0 < D := period_pos G a b
  have hd : N+1 ≤ d := Nat.le_mul_of_pos_right _ hD
  have hc : D ∣ d := dvd_mul_left _ _
  obtain ⟨B,hB⟩ := r.common_step h (d := d) (by omega) ((hN d (by omega)).mpr hc)
  obtain ⟨C,hC⟩ := r.common_step h (d := d+D) (by omega)
    ((hN (d+D) (by omega)).mpr (dvd_add hc (dvd_refl D)))
  refine ⟨max B C,fun s hs => ?_⟩
  have h₁ := hB (D+s) (by omega)
  have h₂ := hC s (by omega)
  rw [add_assoc,Nat.cast_add,add_mul] at h₂
  change (r.worst G a b (D+s) : ℝ) - (↑(D+s : ℕ)) * peak G a b = _
  rw [Nat.cast_add,add_mul,error]
  linarith

end
end Reading
end FracDenom
