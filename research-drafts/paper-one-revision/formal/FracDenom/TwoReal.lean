/-
The walk bounds for real fractional colorings retain the excess
at either endpoint. A tight opposite-parity pair spends it all.
-/
import FracDenom.TwoPrice
import FracDenom.JointMass
import FracDenom.DiagramLinks

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {i j k : V} {m r z : ℕ}

/-- The two complementary walks, from the first mark to the second. -/
def Arcs (G : SimpleGraph V) (i j : V) (r z : ℕ) :=
  (∃ p : G.Walk i j, p.length = 2*(r-z)) ∧
    ∃ p : G.Walk i j, p.length = 2*z+1

variable [Fintype V] [DecidableEq V] (f : FracColoring G)

abbrev joint (i j : V) := eventMass f.w {i} {j}

theorem joint_eq (i j : V) : joint f i j =
    ∑ I : Finset V, if i ∈ I ∧ j ∈ I then f.w I else 0 := by
  simp [joint,eventMass,sum_filter,MeetsBoth,Finset.Nonempty]

theorem exchange (i j k : V) :
    joint f i j + joint f j k ≤ cov f.w j + joint f i k := by
  simp only [joint_eq,cov_eq,← sum_add_distrib]
  apply sum_le_sum
  intro I _
  have := f.nonneg I
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> by_cases hk : k ∈ I <;>
    simp [hi,hj,hk] <;> linarith

theorem skip (h : G.Adj i j) (g : G.Adj j k) :
    cov f.w i + cov f.w j + cov f.w k ≤ f.weight + joint f i k := by
  simp only [joint_eq,cov_eq,FracColoring.weight,← sum_add_distrib]
  apply sum_le_sum
  intro I _
  by_cases hh : G.IsIndepSet (I : Set V)
  · have h₁ : i ∈ I → j ∈ I → False := fun a b => hh a b h.ne h
    have h₂ : j ∈ I → k ∈ I → False := fun a b => hh a b g.ne g
    have := f.nonneg I
    by_cases hj : j ∈ I
    · simp [hj,show i ∉ I from fun hi => h₁ hi hj,show k ∉ I from h₂ hj]
    · by_cases hi : i ∈ I <;> by_cases hk : k ∈ I <;> simp [hi,hj,hk,this]
  · simp [f.indep I hh]

theorem even_bound (p : G.Walk i j) (hl : p.length = 2*m) :
    cov f.w i ≤ joint f i j + m*(f.weight-2) := by
  induction m generalizing i with
  | zero =>
    cases p with
    | nil => simp [cov_eq,joint_eq]
    | cons _ _ => simp at hl
  | succ m ih =>
    cases p with
    | nil => simp at hl
    | @cons i x j h q =>
      cases q with
      | nil => simp at hl; omega
      | @cons x y j g p =>
        have hu := ih p (by simp only [Walk.length_cons] at hl; omega)
        have h₁ : 1 ≤ cov f.w x := f.cover x
        have h₂ : 1 ≤ cov f.w y := f.cover y
        push_cast
        linarith [skip f h g,exchange f i y j]

theorem reverse_joint (i j : V) : joint f i j = joint f j i := by
  simp [joint_eq,and_comm]

theorem odd_bound (p : G.Walk i j) (hl : p.length = 2*m+1) :
    joint f i j ≤ m*(f.weight-2) := by
  cases p with
  | nil => simp at hl
  | @cons i k j h q =>
    have h₁ := even_bound f q.reverse (m := m) (by simpa using hl)
    have he : joint f i k = 0 := Diagram.mass_zero f h
    linarith [exchange f i j k]

theorem Arcs.force (hr : 0 < r) (hz : z ≤ r) (h : Arcs G i j r z)
    (hf : f.weight = (2*r+1 : ℝ)/r) :
    f.TightAt i ∧ f.TightAt j ∧ joint f i j = (z : ℝ)/r := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  have h₁ := even_bound f p hp
  have h₂ := even_bound f p.reverse (m := r-z) (by simpa using hp)
  have h₃ := odd_bound f q hq
  rw [reverse_joint f j i] at h₂
  have h₄ : 1 ≤ cov f.w i := f.cover i
  have h₅ : 1 ≤ cov f.w j := f.cover j
  have ht : f.weight-2 = 1/(r:ℝ) := by rw [hf]; field_simp; ring
  have hc : ((r-z:ℕ):ℝ)*(f.weight-2) = 1-z/(r:ℝ) := by
    rw [ht,Nat.cast_sub hz]; field_simp
  rw [hc] at h₁ h₂
  rw [ht,← mul_div_assoc,mul_one] at h₃
  exact ⟨show cov f.w i = 1 by linarith,show cov f.w j = 1 by linarith,by linarith⟩

end FracDenom.Two
