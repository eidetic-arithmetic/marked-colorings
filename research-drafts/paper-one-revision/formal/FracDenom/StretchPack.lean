/-
A common multiple can be taken exactly from a large enough
collection of bounded weights. The extra amount is independent
of the common multiple.
-/
import FracDenom.ExcessRay

open Finset
namespace FracDenom.Stretch
namespace Pack

variable {B P : ℕ} {c f : Fin B → ℕ}

def unit (i : Fin B) := i.val+1
def mass (f : Fin B → ℕ) := ∑ i, unit i * f i
def put (f : Fin B → ℕ) (i : Fin B) (t : ℕ) (x : Fin B) :=
  f x + if x = i then t else 0

@[simp] theorem at_self (f : Fin B → ℕ) (i : Fin B) (t : ℕ) :
    put f i t i = f i+t := by simp [put]

theorem at_other (f : Fin B → ℕ) {i x : Fin B} (h : x ≠ i) (t : ℕ) :
    put f i t x = f x := by simp [put,h]

theorem put_mass (f : Fin B → ℕ) (i : Fin B) (t : ℕ) :
    mass (put f i t) = mass f + unit i * t := by
  simp [mass,put,mul_add,sum_add_distrib]

theorem put_le (hf : f ≤ c) (i : Fin B) (t : ℕ) (ht : f i + t ≤ c i) :
    put f i t ≤ c := by
  intro x
  by_cases h : x = i
  · simpa [h]
  rw [at_other _ h]
  exact hf x

theorem max_loss (h : ∀ i, c i ≤ f i+B) : mass c ≤ mass f + B^3 := by
  calc
    _ ≤ ∑ i : Fin B, (unit i*f i + B*B) := by
      apply sum_le_sum
      intro i _
      refine (Nat.mul_le_mul_left _ (h i)).trans ?_
      rw [mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right B i.isLt) _
    _ = _ := by simp [mass,sum_add_distrib,pow_succ,mul_assoc]

theorem pieces (hp : 0 < P) (hd : ∀ i : Fin B, unit i ∣ P)
    (hc : P+B^3 ≤ mass c) :
    ∃ f ≤ c, mass f = P := by
  have hu : ∃ i, B ≤ c i := by
    by_contra! h
    have hh := max_loss (f := 0) (c := c) fun i => by simpa using (h i).le
    rw [show mass (0 : Fin B → ℕ) = 0 by simp [mass]] at hh
    omega
  obtain ⟨i,hi⟩ := hu
  let j := unit i
  have hj : 0 < j := Nat.succ_pos _
  have hb : j ≤ B := i.isLt
  let S := (Fintype.piFinset fun x => range (c x+1)).filter
    fun f => f i = 0 ∧ j ∣ mass f ∧ mass f ≤ P
  have mem (f) : f ∈ S ↔ f ≤ c ∧ f i = 0 ∧ j ∣ mass f ∧ mass f ≤ P := by
    simp [S,Fintype.mem_piFinset,Pi.le_def]
  have hs : S.Nonempty := ⟨0,(mem _).mpr (by simp [mass])⟩
  obtain ⟨f,hf,hm⟩ := S.exists_max_image mass hs
  obtain ⟨ht,hz,hg,hl⟩ := (mem _).mp hf
  have hu : P ≤ mass f + j * c i := by
    by_contra! ha
    have hw : ∀ x, c x ≤ put f i (c i) x + B := by
      intro x
      by_cases h : x = i
      · simp [h,hz]
      rw [at_other _ h]
      by_contra! hx
      have he : unit x*j ≤ j*c i := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (x.isLt.trans_le hi)
      have hh : put f x j ∈ S := by
        rw [mem,put_mass,at_other _ (Ne.symm h)]
        exact ⟨put_le ht _ _ (by omega),hz,dvd_add hg (dvd_mul_left ..),by omega⟩
      have hm' := hm _ hh
      rw [put_mass] at hm'
      exact (not_le_of_gt (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos x.val) hj))) hm'
    have hm' := max_loss hw
    rw [put_mass] at hm'
    change mass c ≤ mass f + j*c i + B^3 at hm'
    omega
  obtain ⟨k,hk⟩ := Nat.dvd_sub (show j ∣ P from hd i) hg
  have he : mass f + j*k = P := by omega
  have hk' : k ≤ c i := Nat.le_of_mul_le_mul_left (by omega : j*k ≤ j*c i) hj
  exact ⟨put f i k,put_le ht i k (by omega),by rw [put_mass]; exact he⟩

end Pack
end FracDenom.Stretch
