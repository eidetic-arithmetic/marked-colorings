/-
Translate a family of intervals on intersections to signed lengths.
We require only that the displayed subtractions are nonnegative.
-/
import FracDenom.TwoDilation

open Finset SimpleGraph
namespace FracDenom.Two

abbrev Intervals (V : Type) := V → V → ℕ → ℕ → Prop

variable {V Ω U : Type} [Fintype Ω] [DecidableEq Ω] [Fintype U] [DecidableEq U]
    {n q : ℕ} {a : V → ℕ} {I : Intervals V} {G : SimpleGraph V}
    {i j : V} {X : V → Finset Ω}

def Valid (n : ℕ) (a : V → ℕ) (I : Intervals V) :=
  ∀ ⦃i j l u⦄, I i j l u → 2*l ≤ a i+a j ∧ a i+a j ≤ n+2*u

def tests (n : ℕ) (a : V → ℕ) (I : Intervals V) : Tests V :=
  fun i j b w => ∃ l u, I i j l u ∧ w =
    if b then n+2*u-(a i+a j) else a i+a j-2*l

def Fits (a : V → ℕ) (I : Intervals V) (X : V → Finset Ω) :=
  (∀ i, (X i).card = a i) ∧
    ∀ ⦃i j l u⦄, I i j l u → l ≤ (X i ∩ X j).card ∧ (X i ∩ X j).card ≤ u

theorem Valid.parity (h : Valid n a I) : Parity n a (tests n a I) := by
  rintro i j b w ⟨l,u,hi,rfl⟩
  obtain ⟨hl,hu⟩ := h hi
  cases b <;> simp <;> omega

theorem fits (hn : Fintype.card Ω = n) (h : Valid n a I) :
    Fits a I X ↔ Solves n a (tests n a I) X := by
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨hs,?_⟩
    rintro i j b w ⟨l,u,hi,rfl⟩
    obtain ⟨hl,hu⟩ := ht hi
    have e := distance (X i) (X j)
    rw [hs,hs] at e
    cases b <;> simp [cost] <;> omega
  · intro r
    refine ⟨r.size,?_⟩
    intro i j l u hi
    obtain ⟨hl,hu⟩ := h hi
    have e := distance (X i) (X j)
    rw [r.size,r.size] at e
    have hm := (natural (X i) (X j)).le
    have h₁ := r.test (i := i) (j := j) (b := false) ⟨l,u,hi,rfl⟩
    have h₂ := r.test (i := i) (j := j) (b := true) ⟨l,u,hi,rfl⟩
    simp only [cost,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
    omega

def Along (I : Intervals V) (G : SimpleGraph V) :=
  ∀ ⦃i j l u⦄, I i j l u → G.Adj i j ∨ i = j

theorem Along.support (ht : Along I G) : Supported (tests n a I) G := by
  rintro i j b w ⟨l,u,hi,_⟩
  exact ht hi

theorem intervals (hn : Fintype.card Ω = n) (hr : ∀ i, a i ≤ n) (h : Valid n a I)
    (hG : TreewidthLE G 2) (ht : Along I G) :
    (∃ X : V → Finset Ω, Fits a I X) ↔ Consistent n a (tests n a I) := by
  simp_rw [fits hn h]
  exact feasible hn hr h.parity hG ht.support

theorem overlap (hn : Fintype.card Ω = n) (hr : ∀ i, a i ≤ n) (h : Valid n a I)
    (hG : TreewidthLE (G ⊔ edge i j) 2) (ht : Along I G) (z : ℕ) :
    (∃ Y : V → Finset Ω, Fits a I Y ∧ (Y i ∩ Y j).card = z) ↔
      Consistent n a (tests n a I) ∧
        a i+a j ≤ shortest n a (tests n a I) i j false + 2*z ∧
        n+2*z ≤ a i+a j + shortest n a (tests n a I) i j true := by
  simp_rw [fits hn h]
  exact project hn hr h.parity hG ht.support z

def expand (q : ℕ) (I : Intervals V) : Intervals V :=
  fun i j x y => ∃ l u, I i j l u ∧ x = q*l ∧ y = q*u

theorem Valid.expand (h : Valid n a I) (q : ℕ) :
    Valid (q*n) (fun i => q*a i) (Two.expand q I) := by
  rintro i j x y ⟨l,u,hi,rfl,rfl⟩
  obtain ⟨hl,hu⟩ := h hi
  rw [← Nat.mul_add, mul_left_comm 2 q, mul_left_comm 2 q, ← Nat.mul_add]
  exact ⟨Nat.mul_le_mul_left _ hl,Nat.mul_le_mul_left _ hu⟩

theorem integral (hn : Fintype.card Ω = n) (hq : 0 < q) (hm : Fintype.card U = q*n)
    (hr : ∀ i, a i ≤ n) (h : Valid n a I) (hG : TreewidthLE G 2) (ht : Along I G)
    {Y : V → Finset U} (hy : Fits (fun i => q*a i) (expand q I) Y) :
    ∃ X : V → Finset Ω, Fits a I X := by
  simp_rw [fits hn h]
  apply saturation hn hq hm hr h.parity hG ht.support _ ((fits hm (h.expand q)).mp hy)
  rintro i j b w ⟨l,u,hi,rfl⟩
  refine ⟨q*l,q*u,⟨l,u,hi,rfl,rfl⟩,?_⟩
  cases b <;> simp [Nat.mul_add,Nat.mul_sub,mul_left_comm q 2]

end FracDenom.Two
