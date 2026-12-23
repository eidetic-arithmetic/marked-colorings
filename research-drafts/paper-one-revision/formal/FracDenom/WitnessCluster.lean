/-
The common-row rule when no minimum distributes marked letters between two rows.
-/
import FracDenom.WitnessSplit

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


def Cluster (W : Frame X I → ℕ) (m : ℕ) (A : X → Option I) :=
  ∀ g, W g = m + if Together A g then 0 else 1

theorem Low.cluster (p : Low L W m f)
    (n : ∀ g, Low L W m g → ¬Spread (marks W g) g) :
    Cluster W m (marks W f) := by
  obtain ⟨i,c⟩ := p.grouped (n f p)
  obtain ⟨j,h,_⟩ := third p.size i i
  intro g
  have all (r : I) :
      if (pile (marks W f) g r).Nonempty ∧ ¬support (marks W f) ⊆ pile (marks W f) g r
      then L (row g r) = m+1 else L (row g r) ≤ m :=
    p.gather n c h.symm _
  have lower := p.least g
  obtain ⟨r,_,he⟩ := p.twice g i
  have hr := all r
  split
  next t =>
    obtain ⟨k,hk⟩ := t
    have nh : ¬((pile (marks W f) g r).Nonempty ∧
        ¬support (marks W f) ⊆ pile (marks W f) g r) := by
      rintro ⟨⟨x,hx⟩,hn⟩
      have ekr := exclusive (hk (held_sub _ _ hx)) hx
      exact hn (ekr ▸ hk)
    rw [ite_eq_right nh] at hr
    omega
  next nt =>
    have hs : (support (marks W f)).Nonempty := by
      by_contra hn
      exact nt ⟨i,fun x hx => (hn ⟨x,hx⟩).elim⟩
    obtain ⟨x,hx⟩ := hs
    obtain ⟨k,hk⟩ := in_pile g hx
    have ha := all k
    rw [ite_eq_left (show (pile (marks W f) g k).Nonempty ∧
        ¬support (marks W f) ⊆ pile (marks W f) g k from ⟨⟨x,hk⟩,fun u => nt ⟨k,u⟩⟩)] at ha
    have := p.bounded g k
    split at hr <;> omega

end FracDenom.Witness
