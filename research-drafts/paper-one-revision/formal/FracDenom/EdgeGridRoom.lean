/-
Repeated edges and rows with large gain spend the same two units.
-/
import FracDenom.EdgeGridWide

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

noncomputable def broad (U : I → Finset (Finset V)) (b : V) :=
  univ.filter (Wide U b)

noncomputable def big (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (b : V) (r : I) :=
  M.filter (fun o => Wide (T o) b r)

theorem sum_big (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (b : V) :
    ∑ r, (big M T b r).card = ∑ o ∈ M, (broad (T o) b).card := by
  simp only [big,broad,card_filter]
  rw [sum_comm]

theorem Free.broad_le {U : I → Finset (Finset V)} (p : Free U) (n : 6 ≤ Fintype.card V)
    (b : V) : (broad U b).card ≤ 1 :=
  card_le_one.mpr fun _ h _ k => p.unique n (mem_filter.mp h).2 (mem_filter.mp k).2

theorem Free.room {U : I → Finset (Finset V)} (p : Free U) (n : 6 ≤ Fintype.card V)
    (b : V) : (pinned U b).card + (broad U b).card ≤ 2 := by
  by_cases z : (pinned U b).card = 2
  · have h : broad U b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun r k => p.thin z r (mem_filter.mp k).2
    rw [z,h,card_empty]
  have := p.pinned_cap b
  have := p.broad_le n b
  omega

theorem Cover.room (p : Cover 3 P R M T) (b : V) :
    (∑ o ∈ M, (pinned (T o) b).card) + ∑ r, (big M T b r).card ≤ M.card*2 := by
  have k := sum_le_sum (s:=M) fun o ho => (p.free o ho).room p.alphabet b
  rw [sum_add_distrib,sum_const,smul_eq_mul] at k
  rwa [sum_big]

theorem Cover.limit (p : Cover 3 P R M T) (q : P b = 0) :
    (∑ r, (R r + (big M T b r).card)) + (bad P M T b).card ≤ M.card := by
  rw [sum_add_distrib]
  have := p.over q
  have := p.room b
  omega

theorem Cover.has_tight (p : Cover 3 P R M T) (q : P b = 0) :
    ∃ v, v ≠ b ∧ load P M T {b,v} ≤ 2 := by
  have h := p.limit q
  have h1 := p.free_bound
  have h2 := p.size
  have d : ¬other b ⊆ bad P M T b := by
    intro hs
    have k := card_le_card hs
    rw [other_card,p.double] at k
    omega
  obtain ⟨v,g,k⟩ := not_subset.mp d
  exact ⟨v,mem_other.mp g,le_of_not_gt fun l => k (mem_filter.mpr ⟨g,l⟩)⟩

end FracDenom.EdgeGrid
