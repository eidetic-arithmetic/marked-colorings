/-
Sum the edge bounds around a letter of minimum price.
-/
import FracDenom.EdgeGridFloor

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem sum_pinned (T : Ω → I → Finset (Finset V)) (M : Finset Ω) (b : V) :
    ∑ v ∈ other b, (stock M T {b,v}).card = ∑ o ∈ M, (pinned (T o) b).card := by
  simp only [stock,pinned,card_filter]
  rw [sum_comm]

theorem sum_load (T : Ω → I → Finset (Finset V)) (M : Finset Ω) (q : P b = 0) :
    ∑ v ∈ other b, load P M T {b,v} = (∑ v, P v) + ∑ o ∈ M, (pinned (T o) b).card := by
  simp only [load,sum_add_distrib,sum_pinned]
  rw [← star_sum q,star_image (mem_univ b),sum_image (fun _ _ _ _ => same_end.mp)]
  rfl

theorem Cover.layers (p : Cover h P R M T) : h ≤ 3 := by
  obtain ⟨b,q⟩ := p.zp
  have hb := sum_le_sum (s:=other b) fun v hv => p.floor (card_pair (mem_other.mp hv).symm)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one,other_card,
    p.double,sum_load T M q] at hb
  have hc := sum_le_sum (s:=M) fun o ho => (p.free o ho).pinned_cap b
  rw [sum_const,smul_eq_mul] at hc
  have hs := p.size
  have ht := p.total
  have hn := p.star_bound
  have hm := p.free_bound
  by_contra! w
  have ha : 4 ≤ h := w
  have hp := Nat.mul_le_mul_left (Fintype.card I-1) ha
  have h1 : (Fintype.card I-1)*h + h = Fintype.card I*h := by
    rw [← add_one_mul,Nat.sub_add_cancel (show 1 ≤ Fintype.card I by omega)]
  have h2 : (2*Fintype.card I-1)*h + h = 2*(Fintype.card I*h) := by
    rw [← add_one_mul,Nat.sub_add_cancel (show 1 ≤ 2*Fintype.card I by omega),mul_assoc]
  omega

noncomputable def bad (P : V → ℕ) (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (b : V) :=
  (other b).filter fun v => 2 < load P M T {b,v}

theorem Cover.over (p : Cover 3 P R M T) (q : P b = 0) :
    M.card + (∑ r, R r) + (bad P M T b).card ≤ ∑ o ∈ M, (pinned (T o) b).card := by
  have g := sum_le_sum (s:=other b) fun v hv => show
      2 + (if 2 < load P M T {b,v} then 1 else 0) ≤ load P M T {b,v} from by
    have := p.floor (card_pair (mem_other.mp hv).symm)
    split <;> omega
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,other_card,p.double,
    sum_load T M q] at g
  have := p.total
  have := p.size
  unfold bad
  omega

end FracDenom.EdgeGrid
