/-
The tight table and a cutoff give exact named tests. One positive
tight fold before the cutoff settles all minimum palette sizes.
-/
import FracDenom.GuardTable
import FracDenom.FoldPrice
import FracDenom.Synchrony

open Finset SimpleGraph
namespace FracDenom.Guard.Runs
open Branch

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {F : Table} {Q d g s z v u : ℕ} (h : Runs G x y F Q d g)
include h

theorem valid : HasFold G s (3*s) ↔ ∃ z, F s z := by
  classical
  constructor
  · rintro ⟨Ω,i,hn,⟨f⟩⟩
    exact ⟨f.joint x y,(h.tight ..).mp ⟨Ω,i,inferInstance,f,hn,fun _ => rfl⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨Ω,i,_,f,hn,_⟩ := (h.tight ..).mpr hz
    exact ⟨Ω,i,hn,⟨f⟩⟩

theorem fixed (hv : ∃ z, F v z) (hc : ∀ s z, F s z → v*z = u*s) :
    Fixed G x y u v d g := by
  refine ⟨h.distinct,h.missing,h.connected,h.degree,h.wide,h.lower,h.valid.mpr hv,?_⟩
  intro Ω _ _ s hn f
  exact hc s _ ((h.tight ..).mp ⟨Ω,inferInstance,inferInstance,f,hn,fun _ => rfl⟩)

theorem low (s : ℕ) : 3*s ≤ foldPrice G s := by
  have he := (mul_le_mul_of_nonneg_right h.lower (Nat.cast_nonneg s)).trans (foldPrice.lower G s)
  exact_mod_cast he

theorem named [Fintype Ω] [DecidableEq Ω] {A B : Finset Ω} (hs : 0 < s) (hu : s ≤ Q)
    (ha : A.card = s) (hb : B.card = s) :
    PairSets G x y s A B ↔ 3*s ≤ Fintype.card Ω ∧
      (Fintype.card Ω = 3*s → F s (A ∩ B).card) := by
  rw [PairSets.iff ha hb]
  constructor
  · intro hp
    have he : HasFold G s (Fintype.card Ω) := by
      obtain ⟨Z,i,_,f,hn,_⟩ := hp
      exact ⟨Z,i,hn,⟨f⟩⟩
    exact ⟨(h.low s).trans he.bound,fun e => (h.tight ..).mp (e ▸ hp)⟩
  · rintro ⟨hl,hz⟩
    rcases hl.eq_or_lt with e|e
    · rw [← e]; exact (h.tight ..).mpr (hz e.symm)
    · exact Occurs.pad (h.spare s hs hu _ ((card_le_card inter_subset_left).trans_eq ha)) e

theorem one (hs : 0 < s) (hu : s ≤ Q) (hz : ¬ F s 0) :
    foldPrice (G ⊔ edge x y) s = 3*s+1 := by
  apply le_antisymm ((pairCount.join_iff h.distinct).mp (h.spare s hs hu _ (Nat.zero_le _))).bound
  exact Nat.lt_of_not_ge fun e => hz ((h.tight ..).mp
    ((pairCount.join_iff h.distinct).mpr (foldPrice.le.mp e)))

theorem upper (hv : 0 < v) (hu : v ≤ Q) (he : ∃ z, F v z) (s : ℕ) :
    foldPrice G s ≤ 3*s+1 := by
  have hr := Nat.mod_lt s hv
  have hp : HasFold G (s%v) (3*(s%v)+1) := by
    by_cases hz : s%v = 0
    · rw [hz]; exact HasFold.zero ..
    · obtain ⟨Ω,i,_,f,hn,_⟩ := h.spare _ (Nat.pos_of_ne_zero hz) (hr.le.trans hu) _ (Nat.zero_le _)
      exact ⟨Ω,i,hn,⟨f⟩⟩
  have hb := hp.add ((h.valid.mpr he).mul (s/v))
  rw [mul_comm (s/v) v,Nat.mod_add_div] at hb
  apply hb.bound.trans_eq
  rw [add_right_comm,mul_left_comm (s/v),mul_comm (s/v),← mul_add,Nat.mod_add_div]

theorem prices (hv : 0 < v) (hu : v ≤ Q) (he : ∃ z, F v z) (s : ℕ) [Decidable (∃ z, F s z)] :
    foldPrice G s = if ∃ z, F s z then 3*s else 3*s+1 := by
  split
  · exact le_antisymm (h.valid.mpr ‹_›).bound (h.low s)
  · exact le_antisymm (h.upper hv hu he s)
      (Nat.lt_of_not_ge fun e => ‹¬ ∃ z, F s z› (h.valid.mp (foldPrice.le.mp e)))

end FracDenom.Guard.Runs
