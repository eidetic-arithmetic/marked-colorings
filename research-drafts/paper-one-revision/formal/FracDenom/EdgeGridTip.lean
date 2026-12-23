/-
The special pair and the remaining letter force the second support.
-/
import FracDenom.EdgeGridShapes

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}

theorem Cover.fixed_tip (p : Cover 2 P R M T) (m : M = {u₁,u₂})
    (g : Ball (T u₁) a b r) (i : e ∈ pairs (zeros P)) (w : e ≠ {a,b}) :
    Fixed (T u₂) e := by
  have := p.zero_pair i
  obtain ⟨o,ho⟩ := card_pos.mp (by omega : 0 < (stock M T e).card)
  obtain ⟨l,n⟩ := mem_filter.mp ho
  rw [m,mem_insert,mem_singleton] at l
  rcases l with rfl|rfl
  · obtain ⟨s,k,h⟩ := n.other r
    exact (w ((g h).2 k)).elim
  exact n

theorem Cover.tip (p : Cover 2 P R M T) (m : M = {u₁,u₂}) (j : u₁ ≠ u₂)
    (g : Ball (T u₁) a b r) (y : R r = 0) (n : a ≠ b) (q : a ≠ d) (t : b ≠ d)
    (h : zeros P = {a,b,d}) (l : 2 < (atPoint (T u₂) d r).card) : Tip (T u₂) a b d r := by
  have i : a ∈ zeros P := by simp [h]
  have k : b ∈ zeros P := by simp [h]
  have v : d ∈ zeros P := by simp [h]
  have f := p.fixed_tip m g (in_pair v i q.symm)
    (by intro z; have := z ▸ (show d ∈ ({d,a} : Finset V) by simp); simp [q.symm,t.symm] at this)
  have w := p.fixed_tip m g (in_pair v k t.symm)
    (by intro z; have := z ▸ (show d ∈ ({d,b} : Finset V) by simp); simp [q.symm,t.symm] at this)
  have z : {a,b} ∈ T u₂ r := by
    have h1 := p.zero_edge (in_pair i k n) (mem_zeros.mpr y)
    have h2 := eq_of_subset_of_card_le (show hits M T r {a,b} ⊆ M from filter_subset ..)
      ((by rw [m,card_pair j] : M.card ≤ 2).trans h1)
    have h3 : u₂ ∈ hits M T r {a,b} := by rw [h2,m]; simp
    exact (mem_filter.mp h3).2
  have u := p.free u₂ (by simp [m])
  intro s e he
  refine ⟨two_meet (u.edge he) n (u.must f he) (u.must w he),fun x => ?_⟩
  have o := u.high l x.symm he
  rcases meet_pair.mp (u.cross x he z) with ha|hb
  · exact .inl (eq_edge (u.edge he) ha o q)
  exact .inr (eq_edge (u.edge he) hb o t)

theorem Cover.find_two (p : Cover 2 P R M T) (k : (zeros P).card = 3) (m : M.card = 2)
    (y : R r = 0) : ∃ o ∈ M, (active (T o) (zeros P) r).card = 2 := by
  by_contra! h
  let U := crew M T (zeros P) r
  have g := (card_le_card (p.every (mem_zeros.mpr y))).trans (card_biUnion_le ..)
  have u := sum_le_sum (s:=U) fun o ho => show (active (T o) (zeros P) r).card ≤ 1 by
    have j : o ∈ M := (mem_filter.mp ho).1
    have := h o j
    have := (p.free o j).active_le (zeros P) r
    omega
  rw [sum_const,smul_eq_mul,mul_one] at u
  have v : U.card ≤ M.card := card_filter_le ..
  exact (show M.card < (zeros P).card by omega).not_ge ((g.trans u).trans v)

end FracDenom.EdgeGrid
