/-
The remaining star counts and the cell inequalities.
-/
import FracDenom.EdgeGridDegree

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

noncomputable def hits (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (r : I) (e : Finset V) :=
  M.filter (fun o => e ∈ T o r)

structure Cover (h : ℕ) (P : V → ℕ) (R : I → ℕ) (M : Finset Ω)
    (T : Ω → I → Finset (Finset V)) : Prop where
  size : 3 ≤ Fintype.card I
  double : Fintype.card V = 2 * Fintype.card I
  zp : ∃ b, P b = 0
  zr : ∃ r, R r = 0
  total : (∑ b, P b) + (∑ r, R r) + M.card + 2 = Fintype.card I*h + Fintype.card I
  free : ∀ o ∈ M, Free (T o)
  cell : ∀ r e, e.card = 2 → h ≤ (∑ b ∈ e, P b) + R r + (hits M T r e).card

theorem Cover.two (p : Cover h P R M T) (r : I) (n : a ≠ b) :
    h ≤ P a + P b + R r + (hits M T r {a,b}).card := by
  simpa [sum_pair n] using p.cell r _ (card_pair n)

omit [Fintype V] [Fintype I] in
theorem hits_sum (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (r : I) (A : Finset (Finset V)) :
    ∑ e ∈ A, (hits M T r e).card = ∑ o ∈ M, (T o r ∩ A).card := by
  simp only [hits,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← card_filter,filter_mem_eq_inter,inter_comm]

theorem Cover.slice (p : Cover h P R M T) (r : I) (m : A ⊆ pairs univ) :
    A.card*h ≤ (∑ e ∈ A, ∑ b ∈ e, P b) + A.card*R r + ∑ o ∈ M, (T o r ∩ A).card := by
  have g := sum_le_sum (s:=A) fun e he => p.cell r e (mem_powersetCard.mp (m he)).2
  rwa [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    hits_sum] at g

theorem Cover.subrow (p : Cover h P R M T) (r : I) (S : Finset V) :
    (pairs S).card*h ≤ (S.card-1)*(∑ b ∈ S, P b) + (pairs S).card*R r +
      ∑ o ∈ M, (box (T o) S r).card := by
  have g := p.slice (A:=pairs S) r fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩
  rwa [degree_sum] at g

theorem Cover.grid (p : Cover h P R M T) (S : Finset V) (Y : Finset I) :
    Y.card*((pairs S).card*h) ≤ Y.card*((S.card-1)*(∑ b ∈ S, P b)) +
      (pairs S).card*(∑ r ∈ Y, R r) + ∑ o ∈ M, rows (box (T o) S) Y := by
  have g := sum_le_sum (s:=Y) fun r _ => p.subrow r S
  rwa [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    ← mul_sum,sum_comm (s:=Y) (t:=M)] at g

theorem Cover.all_pairs (p : Cover h P R M T) :
    (pairs (univ : Finset V)).card = Fintype.card I*(2*Fintype.card I-1) := by
  have g := pairs_card (univ : Finset V)
  rw [card_univ,p.double,mul_assoc] at g
  omega

theorem Cover.alphabet (p : Cover h P R M T) : 6 ≤ Fintype.card V := by
  rw [p.double]
  have := p.size
  omega

end FracDenom.EdgeGrid
