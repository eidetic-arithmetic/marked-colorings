/-
A common multiple of an eventual period and an omitted
progression separates the initial block from the repetitions.
-/
import FracDenom.SwingPattern

namespace FracDenom.Swing

def Repeats (E : Set ℕ) := ∃ q > 0, ∃ t, ∀ s ≥ t, s+q ∈ E ↔ s ∈ E

def Skips (E : Set ℕ) := ∃ a > 0, ∀ s, a ∣ s → s ∉ E

def Regular (E : Set ℕ) := Repeats E ∧ Skips E

variable {E : Set ℕ} {q t s p a : ℕ}

theorem advance (h : ∀ s ≥ t, s+q ∈ E ↔ s ∈ E) (hs : t ≤ s) (n : ℕ) :
    s+q*n ∈ E ↔ s ∈ E := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← add_assoc,h _ (by omega),ih]

theorem block_repeat (h : ∀ s ≥ t, s+q ∈ E ↔ s ∈ E)
    (ht : t ≤ p) (hp : 0 < p) (hd : q ∣ p) (hs : p ≤ s) :
    s ∈ E ↔ p+s%p ∈ E := by
  have hx : p+(s%p)+p*(s/p-1) = s := by
    rw [Nat.mul_sub,mul_one]
    have := Nat.div_add_mod s p
    have := Nat.mul_le_mul_left p ((Nat.le_div_iff_mul_le hp).mpr
      (show 1*p ≤ s by omega))
    omega
  obtain ⟨n,hn⟩ := dvd_mul_of_dvd_left hd (s/p-1)
  have he := advance h (show t ≤ p+s%p by omega) n
  rwa [← hn,hx] at he

theorem to_pattern (h : ∀ s ≥ t, s+q ∈ E ↔ s ∈ E) (ha : ∀ s, a ∣ s → s ∉ E)
    (hp : 0 < p) (ht : t ≤ p) (hq : q ∣ p) (hd : 2*a ∣ p) : Pattern p E := by
  have hh := dvd_trans (dvd_mul_left a 2) hd
  refine ⟨hp,fun s hs => ?_,fun _ => block_repeat h ht hp hq⟩
  have he : ¬a ∣ s%p := fun hx => ha s ((Nat.dvd_mod_iff hh).mp hx) hs
  exact ⟨Nat.pos_of_ne_zero fun e => he (by rw [e]; exact dvd_zero _),Nat.mod_lt s hp,
    fun e => he (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (e.symm ▸ hd))⟩

theorem Regular.pattern (h : Regular E) : ∃ p, Pattern p E := by
  obtain ⟨⟨q,hq,t,he⟩,a,ha,hu⟩ := h
  let p := (2*a*q)*(t+1)
  have hp : 0 < p := by unfold p; positivity
  have ht : t ≤ p := (Nat.le_succ t).trans (Nat.le_mul_of_pos_left _
    (by positivity : 0 < 2*a*q))
  exact ⟨p,to_pattern he hu hp ht (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)⟩

theorem Pattern.regular (h : Pattern p E) : Regular E := by
  refine ⟨⟨p,h.pos,p,fun s hs => ?_⟩,p,h.pos,fun _ hd => h.skip hd⟩
  rw [h.repeats _ (show p ≤ s+p by omega),Nat.add_mod_right]
  exact (h.repeats s hs).symm

theorem small_pattern (h : 0 ∉ E) (he : ∀ s ∈ E, s < p) (hp : 0 < p) :
    Pattern (2*p) E := by
  refine ⟨by omega,fun s hs => ?_,fun s hs => ?_⟩
  · have := he s hs
    have hz : s ≠ 0 := fun e => h (e ▸ hs)
    rw [Nat.mod_eq_of_lt (show s < 2*p by omega)]
    exact ⟨by omega,by omega,by omega⟩
  · exact iff_of_false (fun e => by have := he _ e; omega)
      (fun e => by have := he _ e; omega)

theorem finite (h : E.Finite) (hz : 0 ∉ E) : Regular E := by
  obtain ⟨n,hn⟩ := h.bddAbove
  exact (small_pattern hz (fun s hs => Nat.lt_succ_of_le (hn hs)) (Nat.succ_pos n)).regular

end FracDenom.Swing
