/- Renaming and the action on a pair of lists. -/
import FracDenom.TableFrame

open Finset
namespace FracDenom.Interpolation
variable {n t r g d e m l : ℕ} {f : ℕ → ℕ}

abbrev Twice (n t : ℕ) := Palette n t × Bool

def permute (p : Equiv.Perm (Fin n)) (X : Palette n t) : Palette n t :=
  ⟨X.val.map p.toEmbedding,by simp⟩

theorem transitive (X Y : Palette n t) : ∃ p : Equiv.Perm (Fin n), permute p X = Y := by
  obtain ⟨p,hp,_⟩ := PairSets.transport rfl X.property X.property Y.property Y.property (by simp)
  exact ⟨p,Subtype.ext hp⟩

theorem permute_apart (p : Equiv.Perm (Fin n)) (hr : r ≤ t) {X Y : Palette n t}
    (h : Apart r X Y) : Apart r (permute p X) (permute p Y) := by
  rw [apart_iff hr] at h ⊢
  simpa only [permute,← map_inter,card_map] using h

end FracDenom.Interpolation
