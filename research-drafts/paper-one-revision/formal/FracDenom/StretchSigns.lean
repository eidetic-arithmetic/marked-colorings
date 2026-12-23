/-
The all-ones vector in the rational span of the active sign
vectors, stated by its coefficients. The signs distinguish
the two orientations of each cut.
-/
import FracDenom.StretchLaw

open SimpleGraph Finset
namespace FracDenom.Stretch

variable {V : Type} [Fintype V] [DecidableEq V] {w u v : Cuts V}
    {k d D : ℕ}

def sign (S : Finset V) (x : V) : ℚ := 1 - 2*(if x ∈ S then 1 else 0)

def Spans (w : Cuts V) :=
  ∃ b : Finset V → ℚ, (∀ S, w S = 0 → b S = 0) ∧
    ∀ x, ∑ S, b S * sign S x = 1

theorem signed (w : Cuts V) (x : V) :
    ∑ S, (w S:ℚ)*sign S x = (count w:ℚ) - 2*load w x := by
  simp [sign,mul_sub,sum_sub_distrib,count,load,mul_ite,sum_filter,Finset.mul_sum,mul_comm]

theorem Flat.spans (hw : Flat k d w) (hd : 0 < d) : Spans w := by
  refine ⟨fun S => (w S:ℚ)/d,fun S h => by simp [h],fun x => ?_⟩
  simp only [div_mul_eq_mul_div,← sum_div,signed,hw.size,hw.same]
  push_cast
  field_simp
  ring

omit [DecidableEq V] in
theorem common (b : Finset V → ℚ) :
    ∃ (m : ℕ) (z : Finset V → ℤ), 0 < m ∧ ∀ S, (z S:ℚ) = b S*m := by
  classical
  let m := ∏ S, (b S).den
  have hm : 0 < m := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun S _ => (b S).den_nz)
  have hh (S) : ∃ z : ℤ, (z:ℚ) = b S*m := by
    obtain ⟨q,hq⟩ := (dvd_prod_of_mem (fun T => (b T).den) (mem_univ S))
    refine ⟨(b S).num * q,?_⟩
    unfold m
    rw [hq,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]
    push_cast; rfl
  choose z hz using hh
  exact ⟨m,z,hm,hz⟩

omit [DecidableEq V] in
theorem orient_coeff (w : Cuts V) (b : Finset V → ℚ) (h : ∀ S, w S = 0 → b S = 0)
    (D : ℕ) :
    ∃ (m t : ℕ) (u v : Cuts V), 0 < m ∧ Odd t ∧ u+v = (2*m*t) • w ∧
      ∀ S, (u S:ℚ)-v S = (2*m*D:ℕ)*b S := by
  classical
  obtain ⟨m,z,hm,hz⟩ := common (fun S => b S*D)
  let t := 2*(∑ S, (z S).natAbs)+1
  have ht (S) : (z S).natAbs ≤ m*t*w S := by
    by_cases hS : w S = 0
    · have he : z S = 0 := by
        have hh := hz S
        rw [h S hS,zero_mul,zero_mul] at hh
        exact_mod_cast hh
      simp [he]
    have hh : (z S).natAbs ≤ ∑ T, (z T).natAbs := single_le_sum
      (f := fun T => (z T).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ S)
    have hl : (z S).natAbs ≤ t := by unfold t; omega
    exact (hl.trans (Nat.le_mul_of_pos_left _ hm)).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hS))
  let p (S) := ((m*t*w S:ℕ):ℤ)
  let u (S) := (p S+z S).toNat
  let v (S) := (p S-z S).toNat
  have hu (S) : (u S:ℤ) = p S+z S :=
    Int.toNat_of_nonneg (by have := ht S; unfold p; omega)
  have hv (S) : (v S:ℤ) = p S-z S :=
    Int.toNat_of_nonneg (by have := ht S; unfold p; omega)
  refine ⟨m,t,u,v,hm,⟨_,rfl⟩,?_,fun S => ?_⟩
  · funext S
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hh : (u S:ℤ) + v S = ((2*m*t*w S:ℕ):ℤ) := by
      rw [hu,hv]; unfold p; push_cast; ring
    exact_mod_cast hh
  have hh : (u S:ℤ) - v S = 2*z S := by rw [hu,hv]; ring
  have hh' : (u S:ℚ)-v S = 2*z S := by exact_mod_cast hh
  rw [hh',hz]; push_cast; ring

theorem Spans.orient (hw : Spans w) (D : ℕ) :
    ∃ (m t : ℕ) (u v : Cuts V), 0 < m ∧ Odd t ∧ u+v = (2*m*t) • w ∧
      ∀ x, count (u+reverse v) = 2*load (u+reverse v) x + 2*m*D := by
  obtain ⟨b,hb,hs⟩ := hw
  obtain ⟨m,t,u,v,hm,ht,he,hf⟩ := orient_coeff w b hb D
  refine ⟨m,t,u,v,hm,ht,he,fun x => ?_⟩
  have hx : ∑ S, ((u S:ℚ)-v S)*sign S x = ((2*m*D:ℕ):ℚ) := by
    simp only [hf,mul_assoc,← Finset.mul_sum,hs,mul_one]
  simp only [sub_mul,sum_sub_distrib,signed] at hx
  have h₁ : count (u+reverse v) = count u + count v := by
    simp [count,sum_add_distrib]; exact rev_count v
  have h₂ : load (u+reverse v) x = load u x + load (reverse v) x := by simp [load,sum_add_distrib]
  have h₃ := rev_load v x
  rw [h₁,h₂]
  have h : (count u:ℚ)+count v =
      2*((load u x:ℚ)+load (reverse v) x) + (↑(2*m*D:ℕ):ℚ) := by
    have h₄ : (load v x:ℚ)+load (reverse v) x = count v := by exact_mod_cast h₃
    linarith
  exact_mod_cast h

end FracDenom.Stretch
