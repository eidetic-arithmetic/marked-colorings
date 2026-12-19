/-
Three simultaneous budgets at one spare symbol. Inclusion of the
resulting spectra is precisely the coordinatewise order.
-/
import FracDenom.TwoOptimal

open SimpleGraph
namespace FracDenom.Two

abbrev Profile := ℕ → ℕ → ℕ → Prop

structure Parameters where
  r : ℕ
  a : ℕ
  b : ℕ
  pos : 0 < a
  left : a ≤ r
  right : b ≤ r
  sum : r ≤ a+b

namespace Parameters

def size (p : Parameters) := p.r+p.a+p.b+1

def law (p : Parameters) : Profile := fun s n z =>
  2*s ≤ n ∧ z ≤ s ∧ s ≤ p.r*(n-2*s) ∧ s ≤ z+p.a*(n-2*s) ∧ z ≤ p.b*(n-2*s)

variable {p q : Parameters} {N : ℕ}

theorem one (p : Parameters) (s z : ℕ) :
    p.law s (2*s+1) z ↔ z ≤ s ∧ s ≤ p.r ∧ s ≤ z+p.a ∧ z ≤ p.b := by
  simp [law]

theorem low (p : Parameters) : p.law p.r (2*p.r+1) (p.r-p.a) := by
  rw [one]
  have := p.sum
  omega

theorem high (p : Parameters) : p.law p.r (2*p.r+1) p.b := by
  rw [one]
  have := p.right
  have := p.sum
  omega

theorem inclusion : p.law ≤ q.law ↔ p.r ≤ q.r ∧ p.a ≤ q.a ∧ p.b ≤ q.b := by
  constructor
  · intro h
    have h₁ := (q.one _ _).mp (h _ _ _ p.low)
    have h₂ := (q.one _ _).mp (h _ _ _ p.high)
    have := p.left
    omega
  · rintro ⟨hr,ha,hb⟩ s n z ⟨hm,hz,hw,hl,hu⟩
    exact ⟨hm,hz,hw.trans (Nat.mul_le_mul_right _ hr),
      hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _),
      hu.trans (Nat.mul_le_mul_right _ hb)⟩

theorem identify (h : p.law ≤ q.law) (hs : q.size ≤ p.size) : p = q := by
  obtain ⟨hr,ha,hb⟩ := inclusion.mp h
  unfold size at hs
  have h₁ : p.r = q.r := by omega
  have h₂ : p.a = q.a := by omega
  have h₃ : p.b = q.b := by omega
  cases p; cases q; simp_all

theorem unique (h : p.law = q.law) : p = q := by
  rcases le_total p.size q.size with he|he
  · exact (identify h.ge he).symm
  · exact identify h.le he

theorem next (p : Parameters) : ∃ q : Parameters, q.size = p.size+1 ∧ p.law ≤ q.law := by
  obtain ⟨r,a,b,h₁,h₂,h₃,h₄⟩ := p
  by_cases ha : a < r
  · exact ⟨⟨r,a+1,b,by omega,ha,h₃,by omega⟩,by simp [size]; omega,inclusion.mpr (by simp)⟩
  by_cases hb : b < r
  · exact ⟨⟨r,a,b+1,h₁,h₂,hb,by omega⟩,rfl,inclusion.mpr (by simp)⟩
  exact ⟨⟨r+1,a,b,h₁,by omega,by omega,by omega⟩,by simp [size]; omega,inclusion.mpr (by simp)⟩

theorem extend (p : Parameters) (hn : p.size ≤ N) :
    ∃ q : Parameters, q.size = N ∧ p.law ≤ q.law := by
  induction N, hn using Nat.le_induction with
  | base => exact ⟨_,rfl,le_rfl⟩
  | succ k _ ih =>
    obtain ⟨q,rfl,hq⟩ := ih
    obtain ⟨t,ht,he⟩ := q.next
    exact ⟨t,ht,hq.trans he⟩

end Parameters
end FracDenom.Two
