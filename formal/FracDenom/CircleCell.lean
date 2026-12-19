/-
The affine subdivision of [0,1] into k closed cells. In cell j the
input fraction c/d is read as (j+c/d)/k. Its reduced denominator d
is exactly the period on the grid of physical folds k*t.
-/
import FracDenom.ForcingScale

namespace FracDenom

theorem Base3.forcingSize_mono : Monotone forcingSize := by
  intro a b hab
  let x := Real.log ((a:ℝ)+1)
  let y := Real.log ((b:ℝ)+1)
  have hx : 0 ≤ x := Real.log_nonneg (by simp)
  have hxy : x ≤ y := Real.log_le_log (by positivity) (by gcongr)
  have hx' : 0 < 2+x := by linarith
  have hy' : 0 < 2+y := by linarith
  have he : Real.log (2+y) - Real.log (2+x) ≤ (y-x)/(2+x) := by
    rw [← Real.log_div hy'.ne' hx'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hy' hx')).trans
    field_simp
    linarith
  have he' : x/(2+x) ≤ Real.log (2+x) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hx')
    field_simp
    linarith
  refine add_le_add_right ?_ _
  rw [div_le_div_iff₀ (Real.log_pos (show 1 < 2+x by linarith))
    (Real.log_pos (show 1 < 2+y by linarith))]
  change x * Real.log (2+y) ≤ y * Real.log (2+x)
  have h : x * ((y-x)/(2+x)) = (y-x) * (x/(2+x)) := by ring
  linarith [mul_le_mul_of_nonneg_left he hx,mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hxy)]

namespace Rings

structure Cell (k u v j c d : ℕ) : Prop where
  index : j < k
  positive : 0 < d
  small : c ≤ d
  reduced : c.Coprime d
  divides : d ∣ v
  equation : (j*d+c)*v = k*u*d

variable {k u v j c d : ℕ}

theorem find_cell (hk : 0 < k) (hv : 0 < v) (hu : u ≤ v) :
    ∃ j c d, Cell k u v j c d := by
  rcases hu.eq_or_lt with rfl|hu
  · exact ⟨k-1,1,1,by omega,one_pos,le_rfl,by decide,one_dvd _,by simp [Nat.sub_add_cancel hk]⟩
  let m := k*u % v
  let j := k*u / v
  obtain ⟨g,c,d,hg,hr,hc,hd⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right m hv)
  have h : j*v + m = k*u := Nat.div_add_mod' (k*u) v
  have hl : m < v := Nat.mod_lt _ hv
  have hp : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hd; omega
  refine ⟨j,c,d,(Nat.div_lt_iff_lt_mul hv).mpr (Nat.mul_lt_mul_of_pos_left hu hk),
    hp,le_of_mul_le_mul_right (hc ▸ hd ▸ hl.le) hg,hr,⟨g,hd⟩,?_⟩
  rw [← h,hc,hd]; ring

namespace Cell

variable (e : Cell k u v j c d)
include e

theorem grid (hv : 0 < v) (h : u.Coprime v) (t : ℕ) : d ∣ t ↔ v ∣ k*t := by
  have he : (j*d+c)*t*v = u*(k*t)*d := by
    rw [mul_right_comm,e.equation]; ring
  constructor
  · rintro ⟨s,rfl⟩
    apply h.symm.dvd_of_dvd_mul_left
    refine ⟨(j*d+c)*s, Nat.eq_of_mul_eq_mul_right e.positive ?_⟩
    rw [← he]; ring
  · intro ht
    obtain ⟨s,hs⟩ := ht
    rw [hs,show u*(v*s)*d = (u*s*d)*v by ring] at he
    have he' := Nat.eq_of_mul_eq_mul_right hv he
    apply e.reduced.symm.dvd_of_dvd_mul_left
    rw [Nat.add_mul] at he'
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mp
      (he' ▸ dvd_mul_left _ _)

theorem exchange (t z : ℕ) (hz : z*d = (j*d+c)*t) :
    z*v = u*(k*t) := by
  apply Nat.eq_of_mul_eq_mul_right e.positive
  rw [mul_right_comm,hz,mul_right_comm,e.equation]; ring

end Cell
end Rings
end FracDenom
