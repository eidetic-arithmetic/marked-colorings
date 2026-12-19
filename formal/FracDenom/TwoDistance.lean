/-
Integral Hamming distance with a sign. Reversing the sign
complements one of the two lists.
-/
import FracDenom.PairSets
import FracDenom.TreeDecomp

open Finset
namespace FracDenom.Two

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {n a b d : ℕ}

def dist (A B : Finset Ω) := (A \ B).card + (B \ A).card

structure Feasible (n a b d : ℕ) : Prop where
  left : a ≤ b+d
  right : b ≤ a+d
  upper : d ≤ a+b
  space : a+b+d ≤ 2*n
  parity : d%2 = (a+b)%2

theorem Feasible.le (h : Feasible n a b d) : d ≤ n := by
  have := h.space
  have := h.upper
  omega

theorem Feasible.overlap (h : Feasible n a b d) :
    ∃ z, z ≤ a ∧ z ≤ b ∧ a+b ≤ n+z ∧ d+2*z = a+b := by
  obtain ⟨hl,hr,hu,hs,hp⟩ := h
  exact ⟨(a+b-d)/2,by omega⟩

def cost (n d : ℕ) (b : Bool) := if b then n-d else d

theorem cost_triangle {x y z : ℕ}
    (hx : x ≤ n) (hy : y ≤ n)
    (h₁ : x ≤ y+z) (h₂ : y ≤ x+z) (h₃ : z ≤ x+y) (h₄ : x+y+z ≤ 2*n)
    (i j : Bool) : cost n z (i ^^ j) ≤ cost n x i + cost n y j := by
  cases i <;> cases j <;> simp [cost] <;> omega

variable (A B C : Finset Ω)

omit [Fintype Ω] in
theorem comm : dist A B = dist B A := Nat.add_comm ..

omit [Fintype Ω] in
@[simp] theorem self : dist A A = 0 := by simp [dist]

omit [Fintype Ω] in
theorem distance : dist A B + 2*(A ∩ B).card = A.card+B.card := by
  have h := card_sdiff_add_card_inter A B
  have k := card_sdiff_add_card_inter B A
  rw [inter_comm B] at k
  unfold dist; omega

theorem natural : Feasible (Fintype.card Ω) A.card B.card (dist A B) := by
  have hh := distance A B
  have ha := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have hb := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
  have hs := card_union_add_card_inter A B
  have hm := card_le_univ (A ∪ B)
  constructor <;> omega

omit [Fintype Ω] in
theorem step : (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  simp only [mem_union,mem_sdiff] at *
  by_cases h : x ∈ B <;> tauto

omit [Fintype Ω] in
theorem triangle : dist A C ≤ dist A B + dist B C := by
  have := step A B C
  have := step C B A
  unfold dist; omega

theorem opposite : dist A B + dist A Bᶜ = Fintype.card Ω := by
  have h := distance A B
  have k := distance A Bᶜ
  rw [show A ∩ Bᶜ = A \ B by ext; simp,card_compl] at k
  have := card_sdiff_add_card_inter A B
  have := card_le_univ B
  omega

theorem perimeter : dist A B + dist B C + dist A C ≤ 2*Fintype.card Ω := by
  have hm := triangle A Bᶜ C
  rw [comm Bᶜ C] at hm
  have := opposite A B
  have hc := opposite C B
  rw [comm C B] at hc
  omega

theorem signed (i j : Bool) :
    cost (Fintype.card Ω) (dist A C) (i ^^ j) ≤
      cost (Fintype.card Ω) (dist A B) i + cost (Fintype.card Ω) (dist B C) j := by
  have h := triangle A C B
  have k := triangle B A C
  rw [comm C B,add_comm] at h
  rw [comm B A] at k
  exact cost_triangle (natural A B).le (natural B C).le
    h k (triangle A B C) (perimeter A B C) i j

end FracDenom.Two
