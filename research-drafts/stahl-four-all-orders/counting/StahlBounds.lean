import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic

/- Arithmetic used in the independent counting proof in dossiers/stahl-counts.md.
   Here k is the set size, n the ground-set size, r the remainder and l the
   hypothesized shortfall. All operations, including subtraction, are natural. -/
namespace StahlBounds

def excluded (k r l n : ℕ) : Prop :=
  r * n * (n-1).choose (k-1) + k * (n-2*r) <
    k * (n-2*r) * (n-k-1).choose (k-1) + (2*r+l) * k * (n-1).choose (k-1)

private theorem scaled {k r l n : ℕ}
    (h : r*n*(n-1).descFactorial (k-1) + k*(n-2*r)*(k-1).factorial <
      k*(n-2*r)*(n-k-1).descFactorial (k-1) +
        (2*r+l)*k*(n-1).descFactorial (k-1)) : excluded k r l n := by
  unfold excluded
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at h
  apply (Nat.mul_lt_mul_left (Nat.factorial_pos (k-1))).mp
  convert h using 1 <;> ring

set_option maxHeartbeats 1000000

private theorem three (n : ℕ) (h : 7 ≤ n) : excluded 3 2 1 n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  apply scaled
  simp [Nat.descFactorial_succ, Nat.add_comm 7 a]
  ring_nf
  omega

private theorem four (n : ℕ) (h : 9 ≤ n) : excluded 4 2 1 n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  apply scaled
  simp [Nat.descFactorial_succ, Nat.factorial, Nat.add_comm 9 a]
  ring_nf
  omega

private theorem five (n : ℕ) (h : 11 ≤ n) : excluded 5 2 1 n := by
  by_cases h' : 13 ≤ n
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h'
    apply scaled
    simp [Nat.descFactorial_succ, Nat.factorial, Nat.add_comm 13 a]
    ring_nf
    omega
  · interval_cases n <;> unfold excluded <;> decide

private theorem six (n : ℕ) (h : 13 ≤ n) : excluded 6 2 1 n := by
  by_cases h' : 18 ≤ n
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h'
    apply scaled
    simp [Nat.descFactorial_succ, Nat.factorial, Nat.add_comm 18 a]
    ring_nf
    omega
  · interval_cases n <;> unfold excluded <;> decide

theorem remainder_two (k n : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 6) (hn : 2*k < n) :
    excluded k 2 1 n := by
  interval_cases k
  · exact three n (by omega)
  · exact four n (by omega)
  · exact five n (by omega)
  · exact six n (by omega)

theorem four_tail (n : ℕ) (h : 33 ≤ n) : excluded 4 3 1 n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  apply scaled
  simp [Nat.descFactorial_succ, Nat.factorial, Nat.add_comm 33 a]
  ring_nf
  omega

theorem four_two_short (n : ℕ) (h : 8 < n) (h' : n ≤ 12 ∨ 26 ≤ n) :
    excluded 4 3 2 n := by
  rcases h' with lt | ge
  · interval_cases n <;> unfold excluded <;> decide
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ge
    apply scaled
    simp [Nat.descFactorial_succ, Nat.factorial, Nat.add_comm 26 a]
    ring_nf
    omega

/-- A hypothetical coloring uses m names at fold t and has b nonstar
classes. The input 'capacity' is the incidence count after applying
Erdős–Ko–Rado and Hilton–Milner. The lower bound on b is separate. -/
theorem obstruction {k r l n q t m b : ℕ} (hk : 0 < k) (hn : 2*k < n)
    (fold : t+r=q*k) (palette : m + (2*r+l) = q*n)
    (lower : n-2*r ≤ b)
    (capacity : t * n.choose k + b * (n-k-1).choose (k-1) ≤
      m * (n-1).choose (k-1) + b) :
    ¬ excluded k r l n := by
  intro bad
  unfold excluded at bad
  have balance : n * (n-1).choose (k-1) = n.choose k * k := by
    have w := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk] at w
  have pos : 1 ≤ (n-k-1).choose (k-1) := Nat.choose_pos (by omega)
  have replace : (n-2*r) * (n-k-1).choose (k-1) + b ≤
      b * (n-k-1).choose (k-1) + (n-2*r) := by
    nlinarith only [pos, lower]
  have h1 := Nat.mul_le_mul_left k capacity
  have h2 := Nat.mul_le_mul_left k replace
  have h3 := congrArg (fun u => u * (n * (n-1).choose (k-1))) fold
  have h4 := congrArg (fun u => u * ((n-1).choose (k-1) * k)) palette
  have h5 := congrArg (fun u => t * u) balance
  linarith only [bad, h1, h2, h3, h4, h5]

#print axioms obstruction

#print axioms remainder_two
#print axioms four_tail
#print axioms four_two_short
end StahlBounds
