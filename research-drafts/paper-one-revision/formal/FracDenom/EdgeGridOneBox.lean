/-
The three candidate rectangles and the rigidity of a saturated count.
-/
import FracDenom.EdgeGridOneNumbers

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem Cover.one_box (p : Cover 1 P R M T) :
    ((zeros P).card = 3 ∧ M.card = 1) ∨
    ((zeros P).card = 4 ∧ M.card = 2) ∨
    ((zeros R).card = 2 ∧ M.card = Fintype.card I ∧ zeros P = univ) := by
  obtain ⟨a,b,_⟩ := p.one_range
  have k := sum_le_sum (s:=M) fun o ho => (p.free o ho).rectangle a b
  rw [sum_const,smul_eq_mul] at k
  have w := p.zero_grid
  rw [mul_one] at w
  have hs := p.one_le
  have hj := p.free_bound
  have ht := zeros_le R
  rcases one_numbers a b (pairs_card _) (m:=M.card) (by omega) (by omega) (w.trans k) with
    v|v|⟨v,n⟩
  · exact .inl v
  · exact .inr (.inl v)
  refine .inr (.inr ⟨v,by omega,eq_of_subset_of_card_le (subset_univ _) ?_⟩)
  rw [card_univ,p.double]
  omega

theorem Cover.one_exact (p : Cover 1 P R M T)
    (k : ∑ o ∈ M, rows (box (T o) (zeros P)) (zeros R) ≤
      (zeros R).card*(pairs (zeros P)).card)
    (hr : r ∈ zeros R) (he : e ∈ pairs (zeros P)) : (hits M T r e).card = 1 := by
  let A := pairs (zeros P)
  let Y := zeros R
  have g : ∑ i ∈ Y ×ˢ A, (hits M T i.1 i.2).card =
      ∑ o ∈ M, rows (box (T o) (zeros P)) (zeros R) := by
    rw [sum_product]
    simp only [hits_sum]
    rw [sum_comm]
    rfl
  have w (i : I × Finset V) (hi : i ∈ Y ×ˢ A) :
      1 ≤ (hits M T i.1 i.2).card :=
    p.zero_edge (mem_product.mp hi).2 (mem_product.mp hi).1
  symm
  refine (sum_eq_sum_iff_of_le w).mp (le_antisymm (sum_le_sum w) ?_)
    (r,e) (mem_product.mpr ⟨hr,he⟩)
  rw [g,sum_const,smul_eq_mul,mul_one,card_product]
  exact k

theorem Cover.two_rows (p : Cover 1 P R M T) (w : (zeros R).card = 2)
    (m : M.card = Fintype.card I) (z : zeros P = univ) :
    (∀ o ∈ M, rows (T o) (zeros R) = 2*Fintype.card V-2) ∧
    ∀ r ∈ zeros R, ∀ e : Finset V, e.card = 2 → (hits M T r e).card = 1 := by
  have d : 3 ≤ (univ : Finset V).card := by rw [card_univ]; have := p.alphabet; omega
  have g (o) (ho : o ∈ M) : rows (T o) (zeros R) ≤ 2*Fintype.card V-2 := by
    have h := (p.free o ho).rectangle d w.ge
    rw [(p.free o ho).whole,w,card_univ] at h
    have := p.alphabet
    omega
  have l : (zeros R).card*(pairs (zeros P)).card = M.card*(2*Fintype.card V-2) := by
    rw [z,w,m,p.all_pairs,p.double,show 2*(2*Fintype.card I)-2 =
      2*(2*Fintype.card I-1) by have := p.size; omega]
    ring
  have a : (∑ o ∈ M, rows (box (T o) (zeros P)) (zeros R)) = ∑ o ∈ M, rows (T o) (zeros R) :=
    sum_congr rfl fun o ho => by rw [z,(p.free o ho).whole]
  have b := p.zero_grid
  rw [mul_one,l,a] at b
  refine ⟨all_max g b,fun r hr e he => p.one_exact ?_ hr ?_⟩
  · rw [a,l]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum g
  rw [z]
  exact mem_powersetCard.mpr ⟨subset_univ _,he⟩

end FracDenom.EdgeGrid
