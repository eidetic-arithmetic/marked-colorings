/-
An adjustable base-r expansion at linear cost. Leading zeroes are allowed.
An input count zero forces the output to vanish. With a single occurrence
of the input, every scale below r^r can be reached by the output.
-/
import FracDenom.DigitSystem

open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

namespace FracDenom.WalshCircuit.FreeDigits
open DigitBank
noncomputable section
variable (h : ℕ)

abbrev X := Var h ⊕ Fin 4 ⊕ Fin (r h+1) ⊕ Fin (r h) × Fin 3
abbrev R := Row h ⊕ Fin (r h) ⊕ Fin (r h) ⊕ Fin 3
abbrev old (v : Var h) : X h := .inl v
abbrev pulse : X h := .inr (.inl 0)
abbrev out : X h := .inr (.inl 1)
abbrev extra : X h := .inr (.inl 2)
abbrev rest : X h := .inr (.inl 3)
abbrev cap (i : Fin (r h+1)) : X h := .inr (.inr (.inl i))
abbrev gap (i : Fin (r h)) : X h := .inr (.inr (.inr (i,0)))
abbrev free (i : Fin (r h)) : X h := .inr (.inr (.inr (i,1)))
abbrev slack (i : Fin (r h)) : X h := .inr (.inr (.inr (i,2)))
abbrev zero := old h (zeroV h)
abbrev full := old h (fullV h)
abbrev bound := cap h (Fin.last (r h))

def row4 (a b c d : X h) : Bool × Fin 2 → X h
  | (false,0) => a
  | (false,1) => b
  | (true,0) => c
  | (true,1) => d

/-- Change only the digit column of a prefix recurrence. -/
def base : Row h → Bool × Fin 2 → X h
  | .inr (.inr (.inr (.inl i))) =>
    if i.val+1 < r h then
      row4 h (old h (prefixV h i.succ)) (old h (gateV h (.row2 (enum i) 5)))
        (old h (gateV h (.row2 (enum i) 2))) (free h i)
    else
      row4 h (old h (prefixV h i.succ)) (zero h) (old h (doubleV h (Fin.last h))) (free h i)
  | j => old h ∘ rows h 0 false j

def table : R h → Bool × Fin 2 → X h
  | .inl j => base h j
  | .inr (.inl i) => row4 h (cap h i.castSucc) (pulse h) (cap h i.succ) (gap h i)
  | .inr (.inr (.inl i)) => row4 h (free h i) (slack h i) (bound h) (zero h)
  | .inr (.inr (.inr i)) =>
    ![row4 h (cap h 0) (zero h) (zero h) (zero h),
      row4 h (extra h) (rest h) (bound h) (zero h),
      row4 h (out h) (zero h) (old h (prefixV h (Fin.last _))) (extra h)] i

def Eqn {K : Type} [Add K] (z : X h → K) (j : R h) : Prop :=
  z (table h j (false,0)) + z (table h j (false,1)) =
    z (table h j (true,0)) + z (table h j (true,1))

theorem base_iff {K : Type} [Add K] (z : X h → K) (n : ℕ)
    (hd : ∀ i, z (free h i) = z (old h (digitV h (digitIndex h n i)))) :
    (∀ j, Eqn h z (.inl j)) ↔ Holds h (z ∘ old h) n false := by
  apply forall_congr'
  rintro (i|i|i|i|j|j)
  · rfl
  · rfl
  · rfl
  · by_cases hi : i.val+1 < r h <;>
      simp only [Eqn,table,base,hi,ite_true,ite_false,row4,rows,pair,Function.comp_apply,
        hd,zero]
  · rfl
  · rfl

lemma digit_zero (i : Fin (r h)) : digitIndex h 0 i = 0 := by
  ext; simp [digitIndex,Count.digit,Count.digitPrefix]

theorem sound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → WV h → Bool)
    (z : X h → ℝ) (hn : ∀ v, 0 ≤ z v) (hz : z (zero h) = 0)
    (hval : ∀ o, p o ≠ 0 → σ o = val (σ o))
    (hg : ∀ v, z (old h (gateV h v)) = Ex p σ (fun τ => ind (τ v)))
    (hr : ∀ j, Eqn h z j) (hp : z (pulse h) = 0) : z (out h) = 0 := by
  have hc (j : Fin (r h+1)) : z (cap h j) = 0 := by
    induction j using Fin.induction with
    | zero =>
      have he := hr (.inr (.inr (.inr 0)))
      change z (cap h 0) + z (zero h) = z (zero h) + z (zero h) at he
      linarith
    | succ i ih =>
      have he := hr (.inr (.inl i))
      change z (cap h i.castSucc) + z (pulse h) = z (cap h i.succ) + z (gap h i) at he
      linarith [hn (cap h i.succ),hn (gap h i)]
  have hb : z (bound h) = 0 := hc _
  have hd (i : Fin (r h)) : z (free h i) = 0 := by
    have he := hr (.inr (.inr (.inl i)))
    change z (free h i) + z (slack h i) = z (bound h) + z (zero h) at he
    linarith [hn (free h i),hn (slack h i)]
  have h0 := hr (.inl (.inr (.inr (.inr (.inr (.inr 0))))))
  change z (old h (digitV h 0)) + z (zero h) = z (zero h) + z (zero h) at h0
  have hrows := (base_iff h z 0 (by
    intro i; rw [hd,digit_zero]; linarith)).mp (fun j => hr (.inl j))
  have he := DigitBank.sound h p σ (z ∘ old h) 0 false (by
    have hh : 0 < r h := Nat.two_pow_pos h; positivity) hz hval hg hrows
  simp only [Function.comp_apply,Nat.cast_zero,zero_mul] at he
  have h1 := hr (.inr (.inr (.inr 1)))
  have h2 := hr (.inr (.inr (.inr 2)))
  change z (extra h) + z (rest h) = z (bound h) + z (zero h) at h1
  change z (out h) + z (zero h) = z (old h (prefixV h (Fin.last _))) + z (extra h) at h2
  linarith [hn (extra h),hn (rest h)]

/-- The old table of multiples, used to supply the required free digits. -/
lemma multiples {z : Var h → ℕ} {n : ℕ} (hr : Holds h z n false)
    (hz : z (zeroV h) = 0) (i : Fin (r h)) : z (digitV h i) = i.val * z (unitV h) := by
  have h0 := hr (.inr (.inr (.inr (.inr (.inr 0)))))
  change z (digitV h 0) + z (zeroV h) = z (zeroV h) + z (zeroV h) at h0
  have he (j : ℕ) (hj : j < r h) : z (digitV h ⟨j,hj⟩) = j * z (unitV h) := by
    induction j with
    | zero =>
      rw [show (⟨0,hj⟩ : Fin (r h)) = 0 by rfl,Nat.zero_mul]
      omega
    | succ j ih =>
      have hs := hr (.inl ⟨j,by omega⟩)
      simp only [rows,hj,dite_eq_left,pair,hz,add_zero] at hs
      rw [← hs,ih (by omega),Nat.succ_mul]
  exact he i.val i.isLt

def lim (s u i : ℕ) : ℕ := if u = 0 then 0 else min i s

def assignment (z : Var h → ℕ) (s n u f : ℕ) : X h → ℕ
  | .inl x => z x
  | .inr (.inl a) => ![u,z (prefixV h (Fin.last _))+f,f,lim s u (r h)-f] a
  | .inr (.inr (.inl i)) => lim s u i.val
  | .inr (.inr (.inr (i,j))) =>
    ![lim s u i.val + u - lim s u (i.val+1),
      z (digitV h (digitIndex h n i)),lim s u (r h) - z (digitV h (digitIndex h n i))] j

lemma lim_step {s u : ℕ} (hu : u ≤ 1) (i : ℕ) :
    lim s u i ≤ lim s u (i+1) ∧ lim s u (i+1) ≤ lim s u i + u := by
  unfold lim; split <;> omega

lemma assign {s n u f : ℕ} {z : Var h → ℕ}
    (hr : Holds h z n false) (hz : z (zeroV h) = 0)
    (hu : u ≤ 1) (hus : u ≤ s) (ht : z (unitV h) ≤ u) (hb : ∀ x, z x ≤ s)
    (hf : f ≤ lim s u (r h)) (ho : z (prefixV h (Fin.last _)) + f ≤ s) :
    (∀ x, assignment h z s n u f x ≤ s) ∧ (∀ j, Eqn h (assignment h z s n u f) j) := by
  have hl (i) : lim s u i ≤ s := by unfold lim; split <;> omega
  have hd (i : Fin (r h)) : z (digitV h i) ≤ lim s u (r h) := by
    have he := multiples h hr hz i
    have := hb (digitV h i)
    unfold lim
    split
    · next h0 => rw [he,show z (unitV h) = 0 by omega,mul_zero]
    · have h₁ : z (digitV h i) ≤ i.val := by
        rw [he]; simpa using Nat.mul_le_mul_left i.val (ht.trans hu)
      omega
  constructor
  · rintro (x|a|i|⟨i,j⟩)
    · exact hb _
    · fin_cases a
      · exact hus
      · exact ho
      · exact hf.trans (hl _)
      · exact (Nat.sub_le _ _).trans (hl _)
    · exact hl _
    · fin_cases j
      · change lim s u i.val + u - lim s u (i.val+1) ≤ s
        have := lim_step (s := s) hu i.val; omega
      · exact hb _
      · exact (Nat.sub_le _ _).trans (hl _)
  · rintro (j|i|i|j)
    · exact (base_iff h (assignment h z s n u f) n (fun i => rfl)).mpr hr j
    · change lim s u i.val + u = lim s u (i.val+1) +
        (lim s u i.val + u - lim s u (i.val+1))
      have := lim_step (s := s) hu i.val; omega
    · change z (digitV h (digitIndex h n i)) + (lim s u (r h) - z (digitV h (digitIndex h n i))) =
        lim s u (r h) + z (zeroV h)
      rw [hz,add_zero,Nat.add_sub_of_le (hd _)]
    · fin_cases j
      · change lim s u 0 + z (zeroV h) = z (zeroV h) + z (zeroV h)
        simp [lim,hz]
      · change f + (lim s u (r h)-f) = lim s u (r h) + z (zeroV h)
        rw [hz,add_zero,Nat.add_sub_of_le hf]
      · change z (prefixV h (Fin.last _)) + f + z (zeroV h) = z (prefixV h (Fin.last _)) + f
        rw [hz,add_zero]

def Realizes (s u m : ℕ) : Prop :=
  ∃ (σ : Fin s → WV h → Bool) (z : X h → ℕ),
    (∀ i, Signal.Sat3 circuit.lit (σ i)) ∧ z (zero h) = 0 ∧ z (full h) = s ∧
    z (pulse h) = u ∧ z (out h) = m ∧ (∀ x, z x ≤ s) ∧ (∀ j, Eqn h z j) ∧
    ∀ v, z (old h (gateV h v)) = (univ.filter fun i => σ i v).card

theorem realize_aux {s u n t f m : ℕ} (hr : 4 ≤ r h) (hu : u ≤ 1) (hus : u ≤ s)
    (ht : t ≤ u) (hn : n < (r h)^(r h)) (hrs : r h * t ≤ s)
    (hf : f ≤ lim s u (r h)) (he : n*t+f = m) (hm : m ≤ s) : Realizes h s u m := by
  obtain ⟨σ,z,hs,hz,hfull,htz,ho,hb,hrows,hg⟩ :=
    DigitBank.complete h n t s false hr (by omega) hn hrs (by simp)
  obtain ⟨h₁,h₂⟩ := assign h hrows hz hu hus (htz.trans_le ht) hb hf (by omega)
  exact ⟨σ,assignment h z s n u f,hs,hz,hfull,rfl,
    (congrArg (· + f) ho).trans he,h₁,h₂,hg⟩

theorem closed (s : ℕ) (hr : 4 ≤ r h) : Realizes h s 0 0 :=
  realize_aux h (n := 0) (t := 0) (f := 0) hr (by decide) (by omega) le_rfl
    (pow_pos (by omega) _) (by simp) (Nat.zero_le _) rfl (Nat.zero_le _)

theorem opened {s m : ℕ} (hr : 4 ≤ r h) (hs : 1 ≤ s) (hm : m ≤ s)
    (hn : m < (r h)^(r h)) : Realizes h s 1 m := by
  by_cases hbig : r h ≤ s
  · exact realize_aux h (n := m) (t := 1) (f := 0) hr le_rfl hs le_rfl hn
      (by simpa) (Nat.zero_le _) (by simp) hm
  · exact realize_aux h (n := 0) (t := 0) (f := m) hr le_rfl hs (by decide)
      (pow_pos (by omega) _) (by simp) (by simp [lim,hm,show m ≤ r h by omega]) (by simp) hm

end
end FracDenom.WalshCircuit.FreeDigits
