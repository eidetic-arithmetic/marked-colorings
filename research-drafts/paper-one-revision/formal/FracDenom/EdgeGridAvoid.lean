/-
Pairs avoiding one comparison edge for every free name.
-/
import FracDenom.EdgeGridZero

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

omit [Fintype V] [Fintype I] in
theorem Free.comparison {U : I → Finset (Finset V)} (p : Free U) (r : I) :
    ∃ f : Finset V, f.card = 2 ∧ ∀ ⦃e⦄, e ∈ U r → Meet e f := by
  obtain ⟨s,n,f,l⟩ := p.row r
  exact ⟨f,p.edge l,fun _ k => p.cross n.symm k l⟩

theorem Cover.avoid (p : Cover h P R M T) (n : 0 < h) : (zeros P).card ≤ 2*M.card+1 := by
  obtain ⟨r,hr⟩ := p.zr
  have u (o : Ω) : ∃ f : Finset V, o ∈ M → f.card = 2 ∧ ∀ ⦃e⦄, e ∈ T o r → Meet e f := by
    by_cases q : o ∈ M
    · obtain ⟨f,k⟩ := (p.free o q).comparison r
      exact ⟨f,fun _ => k⟩
    exact ⟨∅,fun h => (q h).elim⟩
  choose f hf using u
  let A := M.biUnion f
  have hs : A.card ≤ 2*M.card := by
    apply (card_biUnion_le ..).trans
    have g := sum_congr (s₁:=M) rfl fun o ho => (hf o ho).1
    rw [g,sum_const,smul_eq_mul,mul_comm]
  by_contra! k
  have hl : 1 < (zeros P \ A).card := by
    have := le_card_sdiff A (zeros P)
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (zeros P \ A).card by omega)
  obtain ⟨b,hb,d⟩ := exists_mem_ne hl a
  obtain ⟨x,l⟩ := mem_sdiff.mp ha
  obtain ⟨y,m⟩ := mem_sdiff.mp hb
  have g := p.zero_edge (in_pair x y d.symm) (mem_zeros.mpr hr)
  obtain ⟨o,ho⟩ := card_pos.mp (n.trans_le g)
  obtain ⟨w,t⟩ := mem_filter.mp ho
  rcases pair_meet.mp ((hf o w).2 t) with z|z
  · exact l (mem_biUnion.mpr ⟨o,w,z⟩)
  exact m (mem_biUnion.mpr ⟨o,w,z⟩)

theorem Cover.one_le (p : Cover 1 P R M T) :
    M.card + (∑ r, R r) + 2 ≤ (zeros P).card := by
  have g := zeros_le P
  rw [p.double] at g
  have := p.total
  omega

theorem Cover.one_range (p : Cover 1 P R M T) :
    3 ≤ (zeros P).card ∧ 2 ≤ (zeros R).card ∧ 1 ≤ M.card := by
  have := p.one_le
  have := p.avoid (by decide)
  have := zeros_le R
  have := p.free_bound
  have h := card_le_univ (zeros P)
  rw [p.double] at h
  omega

end FracDenom.EdgeGrid
