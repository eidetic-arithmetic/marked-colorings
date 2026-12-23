/-
A list of further intervals can be tested independently. Their
counts are private. The two visible vertices have distinct copy
vertices, so they both have tight coverage at the optimum.
-/
import FracDenom.CeilWindow
import FracDenom.PetalWindow

open SimpleGraph
namespace FracDenom.Rounded
open Balance Excess Halves Petal

def Fits (L : List Band) (m : ℕ) := ∀ D ∈ L, D.fits m

def budget : List Band → ℕ
  | [] => 0
  | D :: L => 61+180*D.bits + budget L

def checks (L : List Band) : Rule := ⟨fun _ m _ _ _ => Fits L m⟩

variable {D : Band} {L : List Band} {m : ℕ}

theorem fits_cons : Fits (D :: L) m ↔ D.fits m ∧ Fits L m := by simp [Fits]

theorem checks_rule (L : List Band) : Sketch (checks L) (budget L) := by
  induction L with
  | nil =>
    refine Scheme.edit ?_ blank
    intro Ω _ _ k m hn hk X Y Z
    simp [idle,checks,Fits]
  | cons D L ih =>
    refine Scheme.grow ?_ (Scheme.edit ?_ (D.sketch.turn.node ih blank))
    · rw [budget]; omega
    intro Ω _ _ k m hn hk X Y Z
    constructor
    · rintro ⟨U,e,f,_⟩
      exact fits_cons.mpr ⟨⟨_,e⟩,f⟩
    intro h
    obtain ⟨⟨z,hz⟩,g⟩ := fits_cons.mp h
    obtain ⟨U,u⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω)
      ((Band.cap hz).trans_eq hk.symm) X
    exact ⟨U,(u.symm ▸ hz : D.atScale m (meet X U)),g,trivial⟩

def showBand (D : Band) (L : List Band) : Rule :=
  ⟨@fun _ _ k _ m X Y W => meet Y W = k ∧ D.atScale m (meet X Y) ∧ Fits L m⟩

theorem show_rule (D : Band) (L : List Band) : Sketch (showBand D L) (budget (D :: L)+1) := by
  have h := (D.sketch.node (checks_rule L) blank).second (t := .low 3) (by decide)
  refine Scheme.grow ?_ (Scheme.edit ?_ h)
  · rw [budget]; omega
  intro Ω _ _ k m hn hk X Y W
  constructor
  · rintro ⟨g,U,e,f,_⟩
    have v := meet_le Y W
    change 3*m ≤ meet Y W at g
    exact ⟨by omega,e,f⟩
  rintro ⟨g,e,f⟩
  exact ⟨show 3*m = meet Y W by omega,X,e,f,trivial⟩

def cost (L : List Band) := 238 + 175*budget L

theorem installed (D : Band) (L : List Band) {N : ℕ} (h : cost (D :: L) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b c w : Fin N), Host 1 (showBand D L) G a b c w := by
  apply (show_rule D L).host
  unfold cost at h
  simp [faceCost,unitFee]
  omega

end FracDenom.Rounded
