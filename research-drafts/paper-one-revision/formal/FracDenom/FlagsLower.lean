/-
Two-name descent transfers the chromatic obstruction to every positive fold.
-/
import FracDenom.FlagsProduct
import FracDenom.DescentPrices

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}
variable {b : Bool} {p : ℕ → ℕ} {a d D : ℕ} {I : Type} {P : I → Palettes.Layer a d}

theorem descend {V : Type} {G : SimpleGraph V} (hs : 0 < s)
    (h : HasFold G s (m+2*s-1)) : HasFold G 1 (m+1) := by
  induction s,hs using Nat.le_induction with
  | base => rwa [show m+2*1-1 = m+1 by omega] at h
  | succ s hs ih =>
    rw [show m+2*(s+1)-1 = m+2*s-1+2 by omega] at h
    exact ih (Descent.lower (by omega) h)

variable [Fintype I] [Nonempty I]

theorem no_one (h : ∀ i, m+2*(P i).s ≤ (P i).n) :
    ¬ HasFold (Palettes.graph P) 1 (m+1) := by
  classical
  rintro ⟨Ω,j,he,⟨F⟩⟩
  let G := F.relabel (Fintype.equivFinOfCardEq he)
  choose C hc using fun i => card_eq_one.mp (G.size i)
  obtain ⟨u,v,hv,hu⟩ := product h C
  exact disjoint_left.mp (G.separate hv)
    (show C u ∈ G.colors u by simp [hc]) (by rw [hu,hc]; simp)

theorem lower (h : ∀ i, m+2*(P i).s ≤ (P i).n) (hs : 0 < s)
    (hf : HasFold (Palettes.graph P) s k) : m+2*s ≤ k := by
  by_contra! he
  exact no_one h (descend hs (hf.pad (by omega)))

theorem exclude (h : ∀ i, n+2*(P i).s < (P i).n+2*s) (hs : 0 < s) (hu : 2*s ≤ n) :
    ¬ HasFold (Palettes.graph P) s n := by
  intro hf
  have := lower (P := P) (m := n-2*s+1) (fun i => by have := h i; omega) hs hf
  omega

end FracDenom.Flags
