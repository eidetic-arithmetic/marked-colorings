/-
Every point missing at least one mark admits a two-row test.
-/
import FracDenom.WitnessTrade

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


theorem Light.test (p : Light L W m f i j k) (h : ¬support (marks W f) ⊆ held (marks W f) v) :
    Score m (L v) (held (marks W f) v).card ((pile (marks W f) f k).card % 2) := by
  by_cases d : Disjoint (pile (marks W f) f k) (held (marks W f) v)
  · exact p.read d
  obtain ⟨x,hx,ax⟩ := not_disjoint_iff.mp d
  obtain ⟨y,hy,ay⟩ := not_subset.mp h
  rcases slots (f:=f) hy (only_three (p.three p.spread) p.dif p.left p.right) with e|e|e
  · exact p.trade hx e ay
  · exact p.symm.trade hx e ay
  exact (ay ((card_le_one_iff.mp p.small hx e) ▸ ax)).elim

def Balanced (A : X → Option I) (e : ℕ) (g : Frame X I) :=
  ∀ r, (pile A g r).card % 2 = e

def Parity (W : Frame X I → ℕ) (m : ℕ) (A : X → Option I) (e : ℕ) :=
  ∀ g, W g = m + if Balanced A e g then 0 else 1

theorem Rule.scores (p : Rule L W m) (e : ℕ)
    (b : ∀ r, Score m (L (row g r)) (pile A g r).card e) :
    W g = m + if Balanced A e g then 0 else 1 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<3) p.size)
  have lo := p.least g
  obtain ⟨r,_,he⟩ := p.twice g (Classical.arbitrary I)
  have h := b r
  unfold Score at h
  split
  next ha =>
    rw [ite_eq_right (not_not.mpr (ha r))] at h
    omega
  next ha =>
    unfold Balanced at ha
    push Not at ha
    obtain ⟨s,hs⟩ := ha
    have hv := b s
    unfold Score at hv
    rw [ite_eq_left hs] at hv
    have := p.bounded g s
    split at h <;> omega

end FracDenom.Witness
