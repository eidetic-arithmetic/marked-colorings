/-
Testing connectivity after a vertex deletion only on the
old vertices. One interrupted route contributes two pieces.
-/
import FracDenom.RoadGraph
import FracDenom.EarOutput

open SimpleGraph
namespace FracDenom.Roads

variable {V E : Type} {R : Roads V E} {P : R.Site → Prop}
    {z x : R.Site} {e : E} {i j : ℕ}

def Stable (R : Roads V E) (z : R.Site) (P : R.Site → Prop) :=
  ∀ x y, x ≠ z → y ≠ z → R.graph.Adj x y → (P x ↔ P y)

variable (h : R.Stable z P)
include h

theorem Stable.along (hi : i ≤ j) (hj : j ≤ R.len e)
    (hz : ∀ a, i ≤ a → a ≤ j → R.pt e a ≠ z) : P (R.pt e i) ↔ P (R.pt e j) := by
  induction j,hi using Nat.le_induction with
  | base => exact Iff.rfl
  | succ j hij ih =>
    have hh := ih (by omega) (fun a ha hu => hz a ha (by omega))
    exact hh.trans (h _ _ (hz _ hij (by omega)) (hz _ (by omega) le_rfl) (R.link hj))

theorem Stable.ends (h₁ : Sum.inl (R.src e) ≠ z) (h₂ : Sum.inl (R.dst e) ≠ z)
    (h₃ : ∀ k, Sum.inr ⟨e,k⟩ ≠ z) : P (.inl (R.src e)) ↔ P (.inl (R.dst e)) := by
  rw [← R.start,← R.finish]
  apply h.along (Nat.zero_le _) le_rfl
  intro j _ hj
  by_cases he : j = 0
  · subst j; rwa [R.start]
  by_cases ht : j = R.len e
  · subst j; rwa [R.finish]
  have hu : j ≤ R.num e := by unfold len at *;omega
  rw [pt,Ear.at_interior (by omega) hu]
  exact h₃ _

theorem Stable.piece (hx : x ≠ z) :
    ∃ v : V, Sum.inl v ≠ z ∧ (P x ↔ P (.inl v)) := by
  cases x with
  | inl v => exact ⟨v,hx,Iff.rfl⟩
  | inr u =>
    obtain ⟨e,k⟩ := u
    have hk : k.val+1 ≤ R.len e := (show k.val+1 ≤ R.num e from k.isLt).trans (Nat.le_succ _)
    rw [← R.interior e k] at hx ⊢
    by_cases he : ∀ a, 0 ≤ a → a ≤ k.val+1 → R.pt e a ≠ z
    · refine ⟨R.src e,?_,?_⟩
      · rw [← R.start]; exact he _ le_rfl (by omega)
      rw [← R.start]; exact (h.along (by omega) hk he).symm
    push Not at he
    obtain ⟨a,_,ha,he⟩ := he
    have hh (i) (hi : k.val+1 ≤ i) (hu : i ≤ R.len e) : R.pt e i ≠ z := by
      intro hy
      have := R.unique hu (ha.trans hk) (hy.trans he.symm)
      exact hx (by rw [show k.val+1 = a by omega,he])
    refine ⟨R.dst e,?_,?_⟩
    · rw [← R.finish]; exact hh _ hk le_rfl
    rw [← R.finish]; exact h.along hk le_rfl hh

theorem Stable.conclude
    (ho : ∀ u v : V, Sum.inl u ≠ z → Sum.inl v ≠ z → (P (.inl u) ↔ P (.inl v))) :
    ∀ x y, x ≠ z → y ≠ z → (P x ↔ P y) := by
  intro x y hx hy
  obtain ⟨u,hu,ha⟩ := h.piece hx
  obtain ⟨v,hv,hb⟩ := h.piece hy
  exact ha.trans ((ho _ _ hu hv).trans hb.symm)

end FracDenom.Roads
