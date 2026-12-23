/-
The weighted cross argument on a row with no residual star.
-/
import FracDenom.EdgeGridWeight

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem Cover.rest (p : Cover h P R M T) (k : e.card = 2) :
    (pairs (univ \ e)).card = (Fintype.card I-1)*rate V := by
  have w := pairs_card (univ \ e)
  have q := p.size
  rw [rest_card k,p.double,show 2*Fintype.card I - 2 = 2*(Fintype.card I-1) by omega,
    mul_assoc] at w
  have d : rate V = 2*(Fintype.card I-1)-1 := by unfold rate; rw [p.double]; omega
  rw [d]
  omega

theorem Cover.rate_eq (p : Cover h P R M T) : rate V = 2*Fintype.card I-3 := by
  rw [rate,p.double]

theorem Cover.cost (p : Cover h P R M T) (k : e.card = 2) (z : R r = 0) :
    (Fintype.card I-1)*rate V*h ≤ rate V*(∑ b ∈ univ \ e, P b) +
      ∑ o ∈ M, (away (T o) e r).card := by
  have g := p.subrow r (univ \ e)
  rw [p.rest k,rest_card k,z,mul_zero,add_zero,
    show Fintype.card V-2-1 = rate V by unfold rate; omega] at g
  exact g

theorem weight_arith {c d h P F R m n k u w X : ℕ}
    (hc : 3 ≤ c) (e : F+P+R+m+2 = c*h+c)
    (a : c*h ≤ c*P+R+n)
    (b : (c-1)*d*h ≤ d*F+u)
    (g : d*n+u ≤ m*d+k*((c-1)*d)+X)
    (l : P+k+1+w ≤ h) :
    d + d*(c-1)*w ≤ X := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [show 3+j-1 = 2+j by omega] at b g ⊢
  have h1 := congrArg (d * ·) e
  have h2 := Nat.mul_le_mul_left d a
  have h3 := Nat.mul_le_mul_left (d*(2+j)) l
  linarith only [b,g,h1,h2,h3]

theorem Cover.weighted_cross (p : Cover h P R M T) (k : e.card = 2) (z : R r = 0) {w : ℕ}
    (l : load P M T e+1+w ≤ h) :
    rate V + rate V*(Fintype.card I-1)*w ≤ ∑ o ∈ M, gain (T o) e r := by
  have hb := p.total
  rw [← sum_sdiff (subset_univ e)] at hb
  exact weight_arith p.size hb (p.column k) (p.cost k z) (p.weight e r) l

theorem Cover.gain_cap (p : Cover h P R M T) (k : e.card = 2) (r : I) :
    ∑ o ∈ M, gain (T o) e r ≤ M.card * rate V := by
  have g := sum_le_sum (s:=M) fun o ho => (p.free o ho).gain_le p.alphabet k r
  rwa [sum_const,smul_eq_mul] at g

end FracDenom.EdgeGrid
