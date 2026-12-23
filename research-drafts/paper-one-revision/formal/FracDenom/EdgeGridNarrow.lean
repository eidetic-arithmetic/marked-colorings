/-
Excluding a zero row without a large gain, including when there are only three rows.
-/
import FracDenom.EdgeGridRoom

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem Cover.ones (p : Cover 3 P R M T) (z : R r = 0)
    (n : v ≠ b) (k : load P M T {b,v} ≤ 2)
    (g : ∀ o ∈ M, gain (T o) {b,v} r ≤ 1) :
    ∀ o ∈ M, gain (T o) {b,v} r = 1 := by
  have h := p.tight_count (card_pair n.symm) z (by omega)
  have := p.size
  have := p.free_bound
  rw [p.rate_eq] at h
  exact all_max g (by omega)

theorem Cover.narrow (p : Cover 3 P R M T) (z : R r + (big M T b r).card = 0)
    (n : v ≠ b) (k : load P M T {b,v} ≤ 2) :
    ∀ o ∈ M, gain (T o) {b,v} r = 1 := by
  apply p.ones (by omega : R r = 0) n k
  intro o ho
  by_contra! h
  have : 0 < (big M T b r).card :=
    card_pos.mpr ⟨o,mem_filter.mpr ⟨ho,v,n,h⟩⟩
  omega

theorem Cover.narrow_sub (p : Cover 3 P R M T) (z : R r + (big M T b r).card = 0)
    (ho : o ∈ M) : pinned (T o) b ⊆ bad P M T b := by
  intro v hv
  obtain ⟨n,k⟩ := mem_pinned.mp hv
  refine mem_filter.mpr ⟨mem_other.mpr n,?_⟩
  by_contra! l
  have := p.narrow z n l o ho
  rw [(p.free o ho).fixed_zero k r] at this
  contradiction

theorem Cover.double_pin (p : Cover 3 P R M T) (q : P b = 0)
    (z : R r + (big M T b r).card = 0) :
    ∃ o ∈ M, (pinned (T o) b).card = 2 := by
  by_contra! g
  have w := sum_le_sum (s:=M) fun o ho => show (pinned (T o) b).card ≤ 1 by
    have := (p.free o ho).pinned_cap b
    have := g o ho
    omega
  rw [sum_const,smul_eq_mul,mul_one] at w
  have h := p.over q
  have j : (bad P M T b).card = 0 := by omega
  have y := sum_le_sum (s:=M) fun o ho => card_le_card (p.narrow_sub z ho)
  rw [sum_const,smul_eq_mul,j,mul_zero] at y
  obtain ⟨v,n,k⟩ := p.has_tight q
  have a := p.tight_count (card_pair n.symm) (by omega : R r = 0) (by omega)
  have i := p.gain_cap (card_pair n.symm) r
  have hm : M.card = 0 := by omega
  rw [hm,zero_mul] at i
  have := p.rate_pos
  omega

theorem Cover.row_min (p : Cover 3 P R M T) (q : P b = 0) (r : I) :
    1 ≤ R r + (big M T b r).card := by
  by_contra! y
  have z : R r + (big M T b r).card = 0 := by omega
  obtain ⟨o,ho,h⟩ := p.double_pin q z
  obtain ⟨v,n,k⟩ := p.has_tight q
  have hd := card_le_card (p.narrow_sub z ho)
  have g := sum_le_sum (s:=univ.erase r) fun s hs =>
    show 1 ≤ R s + (big M T b s).card by
      by_contra! l
      have u := p.narrow (r:=s) (b:=b) (by omega) n k o ho
      have t := p.narrow z n k o ho
      exact (mem_erase.mp hs).1 ((p.free o ho).twice_unique p.alphabet h v (by omega) (by omega))
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ] at g
  have w := g.trans (sum_le_sum_of_subset (erase_subset r univ))
  have := p.limit q
  have := p.free_bound
  omega

end FracDenom.EdgeGrid
