/-
All choices of the closed edges and all palette sizes.
Any one unrestricted coordinate removes the parity obstruction
from the entire remaining vector.
-/
import FracDenom.ParityGraph
import FracDenom.PeakPeriod

open Finset SimpleGraph
namespace FracDenom.Parity
open Diagram

variable {V : Type} {j s n r D g : ℕ} {G : SimpleGraph V} {e : Fin j → V × V}
    {S T : AddSubmonoid ℕ} {A : Finset (Fin j)} {z : Fin j → ℕ} {k : Fin j}

abbrev closed (A : Finset (Fin j)) (z : Fin j → ℕ) := ∀ i ∈ A, z i = 0

theorem selected (he : Optional G e) :
    Shows (Diagram.select G e A) e s n z ↔ Shows G e s n z ∧ closed A z := by
  constructor
  · rintro ⟨Ω,i,d,f,hc,hf⟩
    refine ⟨⟨Ω,i,d,f.pull id (fun _ _ h => Or.inl h),hc,hf⟩,fun k hk => ?_⟩
    rw [← hf]
    exact f.joint_zero.mpr (f.separate (Or.inr ⟨k,hk,(edge_adj ..).mpr
      ⟨Or.inl ⟨rfl,rfl⟩,disjoint_ends he k⟩⟩))
  · rintro ⟨⟨Ω,i,d,f,hc,hf⟩,hz⟩
    have hh : ∀ ⦃a b⦄, (Diagram.select G e A).Adj a b → Disjoint (f.colors a) (f.colors b) := by
      rintro a b (h|⟨k,hk,h⟩)
      · exact f.separate h
      have he := f.joint_zero.mp ((hf k).trans (hz k hk))
      rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact he
      · exact he.symm
    exact ⟨Ω,i,d,⟨f.colors,f.size,hh⟩,hc,hf⟩

theorem Shows.pad (h : Shows G e s n z) (hu : n ≤ r) : Shows G e s r z := by
  obtain ⟨Ω,i,d,f,rfl,hf⟩ := h
  let u : Fold G (Fin (r-Fintype.card Ω)) 0 := ⟨fun _ => ∅,by simp,by simp⟩
  refine ⟨_,inferInstance,inferInstance,f.sum u,by simp [Nat.add_sub_of_le hu],fun k => ?_⟩
  change (f.sum u).joint _ _ = _
  rw [Fold.sum_joint,hf]
  simp [u,Fold.joint]

theorem has_iff (e : Fin j → V × V) : HasFold G s n ↔ ∃ z, Shows G e s n z := by
  classical
  constructor
  · rintro ⟨Ω,i,hn,⟨f⟩⟩
    exact ⟨_,Ω,i,inferInstance,f,hn,fun _ => rfl⟩
  · rintro ⟨_,Ω,i,_,f,hn,_⟩
    exact ⟨Ω,i,hn,⟨f⟩⟩

lemma zero_closed : closed A (0 : Fin j → ℕ) := fun _ _ => rfl

lemma zero_table (h : table S T s (0 : Fin j → ℕ)) : s ∈ T := by
  rcases h.2.2 with he | he
  · exact he
  by_cases hs : s = 0
  · exact hs.symm ▸ T.zero_mem
  simp [Flexible,Ne.symm hs] at he

lemma alter (hs : s ∈ S) (hz : ∀ i, z i ≤ s) (hk : z k = 0) :
    ∃ w, table S T s w ∧ ∀ i, i ≠ k → w i = z i := by
  by_cases he : s ∈ T ∨ Flexible s z
  · exact ⟨z,⟨hz,hs,he⟩,fun _ _ => rfl⟩
  have hu : s ≠ 0 := fun e => he (Or.inl (e.symm ▸ T.zero_mem))
  let w (i) := if i = k then s else z i
  have hw : (univ.filter fun i => w i = s) = insert k (univ.filter fun i => z i = s) := by
    ext i
    by_cases hi : i = k <;> simp [hi,w]
  have hm : k ∉ (univ.filter fun i => z i = s) := by simp [hk,hu.symm]
  have h₁ : (univ.filter fun i => z i = s).card % 2 ≠ 1 := fun eq =>
    he (Or.inr (Or.inr eq))
  refine ⟨w,⟨fun i => ?_,hs,Or.inr (Or.inr ?_)⟩,fun i hi => ite_eq_right hi⟩
  · unfold w; split <;> first | exact le_rfl | exact hz i
  rw [hw,card_insert_of_notMem hm]
  omega

variable [Fintype V] [DecidableEq V]

namespace Installed

variable (h : Installed S T D g G e)
include h

theorem answers :
    Shows (Diagram.select G e A) e s n z ↔ 3*s ≤ n ∧ (∀ i, z i ≤ s) ∧
      closed A z ∧ (n = 3*s → table S T s z) := by
  rw [selected h.switches]
  constructor
  · rintro ⟨hf,hc⟩
    have hb : HasFold G s n := (has_iff e).mpr ⟨_,hf⟩
    have hl : 3*s ≤ foldPrice G s := by exact_mod_cast
      (mul_le_mul_of_nonneg_right h.lower (Nat.cast_nonneg s)).trans (foldPrice.lower G s)
    refine ⟨hl.trans hb.bound,?_,hc,fun he => (h.exact _ _).mp (he ▸ hf)⟩
    obtain ⟨Ω,i,j,f,_,hh⟩ := hf
    exact fun k => (hh k).symm.trans_le (f.joint_le ..)
  · rintro ⟨hn,hz,hc,he⟩
    refine ⟨?_,hc⟩
    rcases hn.eq_or_lt with ha | ha
    · rw [← ha]; exact (h.exact _ _).mpr (he ha.symm)
    · exact (h.spare s z hz).pad ha

theorem project (ha : k ∉ A) (hz : ∀ i, z i ≤ s) (hc : closed A z) :
    (∃ w, Shows (Diagram.select G e A) e s n w ∧ ∀ i, i ≠ k → w i = z i) ↔
      3*s ≤ n ∧ (n = 3*s → s ∈ S) := by
  constructor
  · rintro ⟨w,hw,-⟩
    obtain ⟨ht,_,_,he⟩ := h.answers.mp hw
    exact ⟨ht,fun e => (he e).2.1⟩
  · rintro ⟨hn,he⟩
    by_cases ht : n = 3*s
    · let u (i) := if i = k then 0 else z i
      have hu (i) : u i ≤ s := by unfold u; split <;> first | exact Nat.zero_le _ | exact hz _
      obtain ⟨w,hw,h₁⟩ := alter (T := T) (k := k) (he ht) hu (by simp [u])
      have hh (i) (hi : i ≠ k) : w i = z i := (h₁ i hi).trans (ite_eq_right hi)
      exact ⟨w,h.answers.mpr ⟨hn,hw.1,fun i hi => (hh i (by rintro rfl; contradiction)).trans
        (hc i hi),fun _ => hw⟩,hh⟩
    exact ⟨z,h.answers.mpr ⟨hn,hz,hc,fun e => (ht e).elim⟩,fun _ _ => rfl⟩

end Installed
end FracDenom.Parity
