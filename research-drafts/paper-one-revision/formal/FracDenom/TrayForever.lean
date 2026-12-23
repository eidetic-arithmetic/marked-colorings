/-
For count vectors the number of corners does not multiply the
permanence threshold. At a large fold one entire corner can
always be subtracted, using the same threshold on every coordinate.
-/
import FracDenom.TrayProject
import FracDenom.Corner

open SimpleGraph
namespace FracDenom.Tray

variable {V J : Type} {G : SimpleGraph V} {x : V} {y : J → V}
    {L M s : ℕ}

def Extremes (G : SimpleGraph V) (x : V) (y : J → V) (M : ℕ) :=
  ∀ u : J → Bool, ∃ d, 0 < d ∧ d ≤ M ∧ Occurs G x y d (3*d) (Corner.counts u d)

theorem subtract (h : Extremes G x y M) (hm : M ≤ L) (ht : 2*M ≤ L+2)
    (hf : OpenBox G x y L) (Q : ℕ) : OpenBox G x y Q := by
  intro s hs _
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro z hz
    by_cases hl : s ≤ L
    · exact hf s hs hl z hz
    let u (j : J) := decide (M ≤ z j)
    obtain ⟨d,hd,hb,he⟩ := h u
    have hh (j) : Corner.counts u d j ≤ z j ∧ z j ≤ Corner.counts u d j + (s-d) := by
      have := hz j
      simp only [Corner.counts,u,decide_eq_true_eq]
      split <;> omega
    have hg := ih (s-d) (by omega) (by omega) (by omega) (z-Corner.counts u d)
      (fun j => by rw [Pi.sub_apply]; have := hh j; omega)
    have hw := he.add hg
    have hw' : Corner.counts u d + (z-Corner.counts u d) = z :=
      funext fun j => Nat.add_sub_of_le (hh j).1
    rwa [Nat.add_sub_of_le (by omega : d ≤ s),show 3*d+(3*(s-d)+1)=3*s+1 by omega,hw'] at hw

variable [Fintype V] [DecidableEq V]

theorem bounded (hχ : fracChromaticNumber G = 3)
    (hf : OpenBox G x y L) (hl : LPBasis.rayBound (Fintype.card V) < L) :
    Extremes G x y (LPBasis.rayBound (Fintype.card V)) := by
  intro u
  have hp := Nat.zero_lt_of_lt hl
  have hw := hf.free hp
  have he : Corner.rate G x y u = 3 := by
    refine le_antisymm ?_ (hχ ▸ Corner.le_rate hw u)
    by_contra! hr
    have hh := (Corner.occurs_iff hw u L (3*L+1)).mp (hf L hp le_rfl _ (Corner.counts_le u L))
    have hb := gap_bound hp hr (HasFold.one_upper hp hh)
    exact hl.not_ge (Nat.le_sqrt.mpr (by rw [← sq]; exact hb))
  obtain ⟨d,n,hd,ho,hn,hb⟩ := Corner.tight_block hw u
  rw [he] at hn
  obtain rfl : n = 3*d := by exact_mod_cast hn
  exact ⟨d,hd,Nat.le_sqrt.mpr (by rw [← sq]; exact hb),ho⟩

def cutoff (N : ℕ) := max (LPBasis.rayBound N+1) (2*LPBasis.rayBound N-2)

theorem forever (hχ : fracChromaticNumber G = 3) :
    (∀ Q, OpenBox G x y Q) ↔ OpenBox G x y (cutoff (Fintype.card V)) := by
  refine ⟨fun h => h _,fun h => ?_⟩
  have hl : LPBasis.rayBound (Fintype.card V) < cutoff (Fintype.card V) := by unfold cutoff; omega
  exact subtract (bounded hχ h hl) hl.le (by unfold cutoff; omega) h

end FracDenom.Tray
