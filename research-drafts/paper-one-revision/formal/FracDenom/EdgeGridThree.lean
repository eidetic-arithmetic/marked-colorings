/-
Three layers are impossible. Every repeated edge neutralizes its own name.
-/
import FracDenom.EdgeGridNarrow

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem Cover.exact_rows (p : Cover 3 P R M T) (q : P b = 0) :
    (∑ r, (R r + (big M T b r).card)) = Fintype.card I ∧
    (bad P M T b).card = 0 ∧ ∀ r, R r + (big M T b r).card = 1 := by
  have g := sum_le_sum (s:=univ) fun r _ => p.row_min q r
  have u := p.limit q
  have k := p.free_bound
  rw [sum_const,smul_eq_mul,mul_one,card_univ] at g
  refine ⟨by omega,by omega,fun r => ?_⟩
  symm
  refine (sum_eq_sum_iff_of_le (s:=univ) (fun s _ => p.row_min q s)).mp ?_ r (mem_univ _)
  rw [sum_const,smul_eq_mul,mul_one,card_univ]
  omega

theorem Cover.every_pin (p : Cover 3 P R M T) (q : P b = 0)
    (ho : o ∈ M) : (pinned (T o) b).Nonempty := by
  have g := (p.exact_rows q).1
  rw [sum_add_distrib,sum_big] at g
  have h := p.over q
  have k := p.free_bound
  have hb := all_max (M:=M) (n:=2)
    (f:=fun o => (pinned (T o) b).card + (broad (T o) b).card)
    (fun l hl => (p.free l hl).room p.alphabet b)
    (by rw [sum_add_distrib]; omega) o ho
  have := (p.free o ho).broad_le p.alphabet b
  exact card_pos.mp (by omega)

theorem Cover.no_three (p : Cover 3 P R M T) : False := by
  obtain ⟨b,q⟩ := p.zp
  obtain ⟨r,z⟩ := p.zr
  obtain ⟨_,d,h⟩ := p.exact_rows q
  have hr := h r
  obtain ⟨o,l⟩ := card_eq_one.mp (show (big M T b r).card = 1 by omega)
  have ho : o ∈ M := (mem_filter.mp (show o ∈ big M T b r by simp [l])).1
  obtain ⟨v,hv⟩ := p.every_pin q ho
  obtain ⟨n,u⟩ := mem_pinned.mp hv
  have k : load P M T {b,v} ≤ 2 := by
    by_contra! w
    have : 0 < (bad P M T b).card := card_pos.mpr
      ⟨v,mem_filter.mpr ⟨mem_other.mpr n,w⟩⟩
    omega
  have t := (p.free o ho).fixed_zero u r
  have j (a) (ha : a ∈ M) : gain (T a) {b,v} r ≤ 1 := by
    by_contra! f
    have ha' : a ∈ big M T b r := mem_filter.mpr ⟨ha,v,n,f⟩
    rw [l,mem_singleton] at ha'
    subst a
    omega
  have := p.ones z n k j o ho
  omega

theorem Cover.ceiling (p : Cover h P R M T) : h ≤ 2 := by
  have := p.layers
  by_contra! g
  obtain rfl : h = 3 := by omega
  exact p.no_three

end FracDenom.EdgeGrid
