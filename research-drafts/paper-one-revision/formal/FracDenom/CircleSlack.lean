/-
The least integer strictly above ps/k has a balanced realization with
one spare input symbol. At this palette size a circle can give its
duplicated position an entire additional symbol before trimming.
-/
import FracDenom.CircleLeft
import FracDenom.CirclePrice

open Finset SimpleGraph
namespace FracDenom.Rings

def extra (p k s : ℕ) := roundUp p k s + if k ∣ s then 1 else 0

variable {p k s t n d : ℕ} (h : Ratio p k)
include h

theorem extra_mul (t : ℕ) : extra p k (k*t) = p*t+1 := by
  simp [extra,rounded_mul h.den]

theorem extra_strict (s : ℕ) : p*s < k*extra p k s := by
  have hl : p*s ≤ k*roundUp p k s := (rounded h.den).mp le_rfl
  unfold extra
  split
  · rw [Nat.mul_succ]
    exact hl.trans_lt (Nat.lt_add_of_pos_right h.den)
  · rename_i e
    rw [add_zero]
    exact hl.lt_of_ne fun he => e (h.reduced.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_right _ _))

theorem double_le (s : ℕ) : 2*s ≤ roundUp p k s := by
  apply le_of_mul_le_mul_left _ h.den
  rw [← mul_assoc,mul_comm k]
  exact (Nat.mul_le_mul_right _ h.room.le).trans ((rounded h.den).mp le_rfl)

variable [NeZero p] {m : ZMod p → ℕ}

theorem extra_balanced (s : ℕ) :
    ∃ m, Balanced p k s (s/k) (extra p k s) 1 m := by
  by_cases hd : k ∣ s
  · obtain ⟨t,rfl⟩ := hd
    rw [extra_mul h,Nat.mul_div_cancel_left _ h.den]
    exact ⟨_,Mechanical.balance h (r := 0) (a := 1) (by have := h.three; omega) (by simp) t⟩
  · have ha := rounded_small h (Nat.mod_lt s h.den)
    have hl : 0 < s%k := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)
    have he : spare (roundUp p k (s%k)) = 1 := by simp [spare,(rounded_pos h hl).ne']
    have r := Mechanical.balance h ha ((rounded h.den).mp le_rfl) (s/k)
    rw [he,← rounded_add h.den,Nat.div_add_mod] at r
    simp only [extra,ite_eq_right hd,add_zero]
    exact ⟨_,r⟩

theorem base_balanced (s : ℕ) :
    ∃ m d, Balanced p k s (s/k) (roundUp p k s) d m := by
  have r := Mechanical.balance h (rounded_small h (Nat.mod_lt s h.den))
    ((rounded h.den).mp le_rfl) (s/k)
  rw [← rounded_add h.den,Nat.div_add_mod] at r
  exact ⟨_,_,r⟩

theorem raw_circle (r : Balanced p k s t n d m) :
    ∃ U : ZMod p → Finset (Fin n), (∀ i, s ≤ (U i).card) ∧
      (∀ ⦃i j⦄, (circle p k).Adj i j → Disjoint (U i) (U j)) ∧
      (p*s < k*n → s < (U 0).card) := by
  obtain ⟨c,_,q⟩ := stock h r
  let R (i : ZMod p) := bins c (arc k i)
  have hr (i) : (R i).card = ∑ j ∈ arc k i, m j := by
    unfold R
    rw [bin_sum,sum_congr rfl (fun j _ => q.size j)]
  have ha (i) : s ≤ (R i).card := (r.enough i).trans_eq (hr i).symm
  have he : ∑ i, (R i).card = k*n := by
    simp_rw [hr,arc,sum_image (arc_inj h.lt.le _)]
    rw [sum_comm]
    have hs (j : ℕ) : ∑ i, m (i + j) = n :=
      (Equiv.sum_comp (Equiv.addRight (j:ZMod p)) m).trans r.total
    simp [hs]
  obtain ⟨z,hz⟩ : ∃ z, p*s < k*n → s < (R z).card := by
    by_cases e : p*s < k*n
    · by_contra! hx
      have := sum_le_sum (s := univ) (fun i _ => (hx i).2)
      rw [he,sum_const,card_univ,ZMod.card,smul_eq_mul] at this
      exact e.not_ge this
    · exact ⟨0,fun hh => (e hh).elim⟩
  refine ⟨fun i => R (z+i),fun i => ha _,?_,by simpa using hz⟩
  intro i j a
  rw [Finset.disjoint_left]
  intro o hi hj
  have hu : c o-z ∈ arc k i := by
    rw [mem_val,sub_sub]
    exact mem_val.mp (mem_bins.mp hi)
  apply Finset.disjoint_left.mp (disjoint_of_adj a) hu
  rw [mem_val,sub_sub]
  exact mem_val.mp (mem_bins.mp hj)

theorem circle_fold (s : ℕ) : HasFold (circle p k) s (roundUp p k s) := by
  obtain ⟨m,d,r⟩ := base_balanced h s
  obtain ⟨U,hu,he,_⟩ := raw_circle h r
  obtain ⟨f,-⟩ := Fold.trim U hu he
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨f⟩⟩

end FracDenom.Rings
