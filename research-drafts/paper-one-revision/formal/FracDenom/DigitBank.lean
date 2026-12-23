/- Arithmetic interface for a bank computing k times a common count.
   Leading-zero digits make each bank have exactly r prefix positions. -/
import FracDenom.WalshBank
import FracDenom.PrefixArithmetic
import FracDenom.SmallSums

open Finset
namespace FracDenom.WalshCircuit.DigitBank

variable (h : ℕ)
abbrev r := 2 ^ h
abbrev Var := Fin 3 ⊕ Fin (r h) ⊕ Fin (r h+1) ⊕ Fin (h+1) ⊕ WV h
abbrev Row := Fin (r h) ⊕ Fin (r h) ⊕ Fin (r h) ⊕ Fin (r h) ⊕ Fin h ⊕ Fin 4

abbrev unitV : Var h := Sum.inl 0
abbrev zeroV : Var h := Sum.inl 1
abbrev fullV : Var h := Sum.inl 2
abbrev digitV (i : Fin (r h)) : Var h := Sum.inr (Sum.inl i)
abbrev prefixV (j : Fin (r h+1)) : Var h := Sum.inr (Sum.inr (Sum.inl j))
abbrev doubleV (j : Fin (h+1)) : Var h := Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
abbrev gateV (v : WV h) : Var h := Sum.inr (Sum.inr (Sum.inr (Sum.inr v)))

def pair (a b c d : Var h) : Bool × Fin 2 → Var h
  | (false,0) => a
  | (false,1) => b
  | (true,0) => c
  | (true,1) => d

def eq (a b : Var h) := pair h a (zeroV h) b (zeroV h)

def lastPrev : Fin (r h+1) := ⟨r h-1,by omega⟩

def digitIndex (k : ℕ) (i : Fin (r h)) : Fin (r h) :=
  ⟨Count.digit (r h) k (r h) i,Count.digit_lt (Nat.two_pow_pos h)⟩

/-- Four families of O(r) rows, the O(h) final doubling chain, and four pins. -/
noncomputable def rows (k : ℕ) (pin : Bool) : Row h → Bool × Fin 2 → Var h
  | Sum.inl i => if hi : i.val+1 < r h then
      pair h (digitV h i) (unitV h) (digitV h ⟨i.val+1,hi⟩) (zeroV h)
    else eq h (zeroV h) (zeroV h)
  | Sum.inr (Sum.inl i) => eq h (gateV h (xGate i))
      (if i.val+1 < r h then prefixV h i.castSucc else zeroV h)
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      eq h (gateV h (.row1 (enum i) 2)) (gateV h (.row1 (enum i) 5))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => if i.val+1 < r h then
      pair h (prefixV h i.succ) (gateV h (.row2 (enum i) 5))
        (gateV h (.row2 (enum i) 2)) (digitV h (digitIndex h k i))
    else pair h (prefixV h i.succ) (zeroV h) (doubleV h (Fin.last h)) (digitV h (digitIndex h k i))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =>
      pair h (doubleV h j.castSucc) (doubleV h j.castSucc) (doubleV h j.succ) (zeroV h)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) =>
    ![eq h (digitV h 0) (zeroV h), eq h (prefixV h 0) (zeroV h),
      eq h (doubleV h 0) (prefixV h (lastPrev h)),
      eq h (prefixV h (Fin.last (r h)))
        (if pin then fullV h else prefixV h (Fin.last (r h)))] j

def Holds {K : Type} [Add K] (z : Var h → K) (k : ℕ) (pin : Bool) : Prop :=
  ∀ j, z (rows h k pin j (false,0)) + z (rows h k pin j (false,1)) =
    z (rows h k pin j (true,0)) + z (rows h k pin j (true,1))

lemma pair_read {K : Type} [Add K] (z : Var h → K) (a b c d : Var h) :
    (z (pair h a b c d (false,0)) + z (pair h a b c d (false,1)) =
      z (pair h a b c d (true,0)) + z (pair h a b c d (true,1))) ↔
      z a + z b = z c + z d := Iff.rfl

theorem sound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → WV h → Bool)
    (z : Var h → ℝ) (k : ℕ) (pin : Bool) (hk : k < (r h) ^ (r h))
    (hz : z (zeroV h) = 0)
    (hval : ∀ o, p o ≠ 0 → σ o = val (σ o))
    (hg : ∀ v, z (gateV h v) = Ex p σ (fun τ => ind (τ v)))
    (hr : Holds h z k pin) :
    z (prefixV h (Fin.last (r h))) = k * z (unitV h) := by
  have hd0 := hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))))
  change z (digitV h 0) + z (zeroV h) = z (zeroV h) + z (zeroV h) at hd0
  have hd' : ∀ n (hn : n < r h), z (digitV h ⟨n,hn⟩) = n * z (unitV h) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : (⟨0,hn⟩ : Fin (r h)) = 0 := Fin.ext rfl
      rw [h0]
      simpa [hz] using hd0
    | succ n ih =>
      intro hn
      have hh := hr (Sum.inl ⟨n,by omega⟩)
      simp only [rows,hn,dite_eq_left,pair,hz,add_zero] at hh
      rw [ih (by omega)] at hh
      push_cast
      linarith
  have hd (i : Fin (r h)) : z (digitV h i) = i.val * z (unitV h) := hd' i.val i.isLt
  have hp0 := hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1)))))
  change z (prefixV h 0) + z (zeroV h) = z (zeroV h) + z (zeroV h) at hp0
  have hb0 := hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2)))))
  change z (doubleV h 0) + z (zeroV h) = z (prefixV h (lastPrev h)) + z (zeroV h) at hb0
  have hb : ∀ j : Fin (h+1), z (doubleV h j) = (2 : ℝ) ^ j.val * z (prefixV h (lastPrev h)) := by
    intro j
    induction j using Fin.induction with
    | zero => simpa [hz] using hb0
    | succ j ih =>
      have hh := hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
      change z (doubleV h j.castSucc) + z (doubleV h j.castSucc) =
        z (doubleV h j.succ) + z (zeroV h) at hh
      rw [hz,add_zero,ih] at hh
      rw [← hh,Fin.val_succ,pow_succ]
      simp only [Fin.val_castSucc]
      ring
  have hEq (i : A h) : Ex p σ (fun τ => ind (τ (.row1 i 2))) =
      Ex p σ (fun τ => ind (τ (.row1 i 5))) := by
    have hh := hr (Sum.inr (Sum.inr (Sum.inl (enum.symm i))))
    simp only [rows,eq,pair,hz,add_zero,Equiv.apply_symm_apply,hg] at hh
    exact hh
  have hX (i : Fin (r h)) (hi : i.val+1 < r h) :
    Ex p σ (fun τ => xRead τ (enum i)) = z (prefixV h i.castSucc) := by
    have hh := hr (Sum.inr (Sum.inl i))
    simp only [rows,hi,ite_true,eq,pair,hz,add_zero,hg] at hh
    rw [← hh]
    apply Ex_congr
    intro o ho
    rw [← xGate_val,← hval o ho]
  have hstep (i : Fin (r h)) :
      z (prefixV h i.succ) = (r h : ℝ) * z (prefixV h i.castSucc) +
        (Count.digit (r h) k (r h) i.val : ℝ) * z (unitV h) := by
    have hh := hr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    by_cases hi : i.val+1 < r h
    · simp only [rows,hi,ite_true,pair] at hh
      rw [hd,hg,hg] at hh
      have hb' := bank_sound p σ hval hEq (enum i)
      rw [hX i hi] at hb'
      unfold digitIndex at hh
      push_cast
      linarith
    · simp only [rows,hi,ite_false,pair,hz,add_zero] at hh
      rw [hb,hd] at hh
      have he : i.castSucc = lastPrev h := Fin.ext (by simp [lastPrev]; omega)
      rw [he]
      simpa [r,digitIndex] using hh
  let x : ℕ → ℝ := fun j => if hj : j ≤ r h then z (prefixV h ⟨j,by omega⟩) else 0
  have h0 : x 0 = 0 := by simp [x,hz] at hp0 ⊢; exact hp0
  have hs : ∀ j < r h, x (j+1) = (r h : ℝ)*x j + Count.digit (r h) k (r h) j * z (unitV h) := by
    intro j hj
    simp only [x,dite_eq_left (show j ≤ r h by omega),dite_eq_left (show j+1 ≤ r h by omega)]
    exact hstep ⟨j,hj⟩
  have hh := Count.prefix_sound hk (z (unitV h)) x h0 hs
  simp only [x,dite_eq_left le_rfl] at hh
  exact hh

/-- The intended X histogram, with zero in the last address. -/
noncomputable def want (k t : ℕ) (i : A h) : ℕ :=
  if (enum.symm i).val+1 < r h then Count.digitPrefix (r h) k (r h) (enum.symm i).val * t else 0

lemma want_sum (k t : ℕ) :
    ∑ i, want h k t i =
      (∑ j ∈ Finset.range (r h-1), Count.digitPrefix (r h) k (r h) j) * t := by
  rw [← (enum (h := h)).sum_comp]
  simp only [want,Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j+1 < r h then Count.digitPrefix (r h) k (r h) j * t else 0)]
  have hr : 0 < r h := Nat.two_pow_pos h
  have hR : Finset.range (2^h) = Finset.range (r h-1+1) := by congr 1; change r h = _; omega
  rw [hR,Finset.sum_range_succ]
  simp only [show ¬ r h - 1 + 1 < r h by omega,ite_false,add_zero]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  simp [show j+1 < r h by omega]

theorem want_capacity (k t s : ℕ) (hr : 4 ≤ r h) (hk : k*t ≤ s) :
    (r h+1) * ∑ i, want h k t i ≤ s := by
  rw [want_sum]
  have hp := Count.prefix_sum_bound (r := r h) (k := k) (l := r h) (by omega) (by omega)
  have hmul : r h+1 ≤ r h*(r h-1) := by
    have h3 : 3 ≤ r h-1 := by omega
    have hh := Nat.mul_le_mul_left (r h) h3
    omega
  calc
    _ ≤ (r h*(r h-1)) * ((∑ j ∈ Finset.range (r h-1), Count.digitPrefix (r h) k (r h) j)*t) :=
      Nat.mul_le_mul_right _ hmul
    _ = (r h*(r h-1)*(∑ j ∈ Finset.range (r h-1),Count.digitPrefix (r h) k (r h) j))*t := by ring
    _ ≤ k*t := Nat.mul_le_mul_right _ hp
    _ ≤ s := hk

/-- Integral completeness of one bank, with its own circuit trial list. -/
theorem complete (k t s : ℕ) (pin : Bool) (hr : 4 ≤ r h)
    (hk : k*t ≤ s) (hsmall : k < (r h)^(r h)) (ht : r h*t ≤ s) (hpin : pin = true → k*t = s) :
    ∃ (σ : Fin s → WV h → Bool) (z : Var h → ℕ),
      (∀ i, Signal.Sat3 circuit.lit (σ i)) ∧
      z (zeroV h) = 0 ∧ z (fullV h) = s ∧ z (unitV h) = t ∧
      z (prefixV h (Fin.last (r h))) = k*t ∧
      (∀ v, z v ≤ s) ∧ Holds h z k pin ∧
      ∀ v, z (gateV h v) = (univ.filter fun i => σ i v).card := by
  classical
  obtain ⟨σ,hs,hX,hEq,hD⟩ := bank_realize s (want h k t) (want_capacity h k t s hr hk)
  let P := Count.digitPrefix (r h) k (r h)
  let z : Var h → ℕ
    | Sum.inl i => if i = 0 then t else if i = 1 then 0 else s
    | Sum.inr (Sum.inl i) => i.val * t
    | Sum.inr (Sum.inr (Sum.inl j)) => P j * t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => 2 ^ j.val * P (r h-1) * t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr v))) => (univ.filter fun i => σ i v).card
  have hz : z (zeroV h) = 0 := rfl
  have hf : z (fullV h) = s := rfl
  have hu : z (unitV h) = t := rfl
  have hp (j : Fin (r h+1)) : z (prefixV h j) = P j.val * t := rfl
  have hd (j : Fin (r h)) : z (digitV h j) = j.val * t := rfl
  have hb (j : Fin (h+1)) : z (doubleV h j) = 2 ^ j.val * P (r h-1) * t := rfl
  have hg (v : WV h) : z (gateV h v) = (univ.filter fun i => σ i v).card := rfl
  have hlast : r h * P (r h-1) ≤ k := by
    have hh := Count.prefix_step (r := r h) (k := k) (l := r h) (j := r h-1) (by omega)
    rw [show r h-1+1 = r h by omega,Count.prefix_last] at hh
    exact hh ▸ Nat.le_add_right _ _
  have hG (i : Fin (r h)) : z (gateV h (xGate i)) = want h k t (enum i) := by
    rw [hg,← hX (enum i)]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    have hval := eq_val (hs j)
    have he := xGate_val (σ j) i
    rw [← hval] at he
    unfold xRead at he
    cases h1 : σ j (xGate i) <;> cases h2 : (tX (σ j) && D (σ j) (enum i)) <;>
      simp [h1,h2,ind] at he ⊢
  have hP0 : P 0 = 0 := Count.prefix_zero hsmall
  refine ⟨σ,z,hs,hz,hf,hu,by simp [hp,P,Count.prefix_last],?_,?_,hg⟩
  · intro v
    rcases v with i | i | j | j | v
    · fin_cases i <;> simp [z]
      · exact (Nat.le_mul_of_pos_left t (by omega : 0 < r h)).trans ht
    · exact (Nat.mul_le_mul_right t (Nat.le_of_lt i.isLt)).trans ht
    · exact (Nat.mul_le_mul_right t (Count.prefix_le _ _ _ _)).trans hk
    · have hj : 2 ^ j.val ≤ r h := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.mul_le_mul_right t ((Nat.mul_le_mul_right _ hj).trans hlast)).trans hk
    · exact (Finset.card_le_univ _).trans (by simp)
  · rintro (i | i | i | i | j | j)
    · by_cases hi : i.val+1 < r h
      · simp only [rows,hi,dite_eq_left,pair,hd,hu,hz,add_zero]
        simp [Nat.add_mul]
      · simp [rows,hi,eq,pair,hz]
    · have hh := hG i
      simp only [want,Equiv.symm_apply_apply] at hh
      by_cases hi : i.val+1 < r h <;> simp [rows,hi,eq,pair,hz,hp,hh,P]
    · simp only [rows,eq,pair,hz,add_zero,hg]
      exact hEq (enum i)
    · have hh := Count.prefix_step (r := r h) (k := k) (l := r h) (j := i.val) i.isLt
      have hdigit := congrArg (fun a : ℕ => a*t) hh
      by_cases hi : i.val+1 < r h
      · simp only [rows,hi,ite_true,pair,hp,hd,hg,Fin.val_succ,digitIndex]
        have hdiff := hD (enum i)
        simp only [want,Equiv.symm_apply_apply,hi,ite_true] at hdiff
        unfold P
        rw [Nat.add_mul,Nat.mul_assoc] at hdigit
        change ((univ.filter fun k => σ k (.row2 (enum i) 2)).card : ℤ) -
          (univ.filter fun k => σ k (.row2 (enum i) 5)).card =
          (r h : ℤ) * ((Count.digitPrefix (r h) k (r h) i.val * t : ℕ) : ℤ) at hdiff
        omega
      · simp only [rows,hi,ite_false,pair,hp,hd,hb,hz,add_zero,Fin.val_succ,Fin.val_last,digitIndex]
        have he : i.val = r h-1 := by omega
        unfold P
        rw [← he]
        rw [Nat.add_mul,Nat.mul_assoc] at hdigit
        simpa [Nat.mul_assoc] using hdigit
    · simp only [rows,pair,hb,hz,add_zero,Fin.val_castSucc,Fin.val_succ,pow_succ]
      ring
    · fin_cases j
      · simp [rows,eq,pair,hz,hd]
      · simp [rows,eq,pair,hz,hp,hP0]
      · simp [rows,eq,pair,hz,hb,hp,lastPrev]
      · cases pin <;> simp_all [rows,eq,pair,P,Count.prefix_last]

theorem pin_read (z : Var h → ℝ) (k : ℕ) (hz : z (zeroV h) = 0)
    (hf : z (fullV h) = 1) (hr : Holds h z k true) :
    z (prefixV h (Fin.last (r h))) = 1 := by
  have hh := hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 3)))))
  change z (prefixV h (Fin.last (r h))) + z (zeroV h) =
    z (fullV h) + z (zeroV h) at hh
  simpa [hz,hf] using hh

end FracDenom.WalshCircuit.DigitBank
