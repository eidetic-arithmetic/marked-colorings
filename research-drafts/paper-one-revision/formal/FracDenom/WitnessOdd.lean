/-
If one row holds every mark and the third pile is odd, all other rows reach the new maximum.
-/
import FracDenom.WitnessTest

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


theorem Light.parity_rule (p : Light L W m f i j k) :
    Parity W m (marks W f) ((pile (marks W f) f k).card % 2) := by
  intro g
  by_cases e : pile (marks W f) f k = ∅
  · apply p.scores
    intro r
    exact p.read (by simp [e])
  by_cases b : Together (marks W f) g
  · obtain ⟨r,h⟩ := b
    obtain ⟨s,hs,he⟩ := p.twice g r
    have hz : pile (marks W f) g s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs (exclusive (h (held_sub _ _ hx)) hx)
    have hk : (pile (marks W f) f k).card = 1 :=
      le_antisymm p.small (card_pos.mpr (nonempty_iff_ne_empty.mpr e))
    have ht : ¬Balanced (marks W f) ((pile (marks W f) f k).card % 2) g := by
      intro u
      have := u s
      simp [hz,hk] at this
    have hn : ¬ support (marks W f) ⊆ held (marks W f) (row g s) := by
      obtain ⟨x,hx⟩ := p.first
      intro u
      have hy : x ∈ pile (marks W f) g s := u (held_sub _ _ hx)
      simp [hz] at hy
    have q : Score m (L (row g s)) (pile (marks W f) g s).card
        ((pile (marks W f) f k).card % 2) := p.test hn
    rw [ite_eq_right ht]
    simpa [Score,hz,hk,he] using q
  apply p.scores
  intro r
  exact p.test (fun hx => b ⟨r,hx⟩)

def Outcome (W : Frame X I → ℕ) (m : ℕ) (A : X → Option I) :=
  Cluster W m A ∨ (Fintype.card I = 3 ∧ ∃ e, Parity W m A e)

theorem Low.outcome (p : Low L W m f) : ∃ A, Outcome W m A := by
  by_cases h : ∃ g, Low L W m g ∧ Spread (marks W g) g
  · obtain ⟨g,q,a⟩ := h
    obtain ⟨u,i,j,k,b,_⟩ := q.light a
    exact ⟨_,.inr ⟨q.three a,_,b.parity_rule⟩⟩
  exact ⟨_,.inl (p.cluster (fun g q a => h ⟨g,q,a⟩))⟩

end FracDenom.Witness
