/-
Binary synthesis. A double is followed by at most one unit step per digit.
-/
import FracDenom.AmplifierBlocks
import FracDenom.AmplifierAction

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
open PlanarEmbed Theta
variable {w D : ℕ}

variable {N N' c h : ℕ}

def Fits (w D q N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a b : V),
    Fintype.card V ≤ N ∧ Frame G a b w D ∧ Rows G a b q

namespace Fits

theorem weaken (p : Fits w D q N) (h : N ≤ N') : Fits w D q N' := by
  obtain ⟨V,i,G,a,b,k,e⟩ := p
  exact ⟨V,i,G,a,b,k.trans h,e⟩

theorem insert (p : Fits w D q N) (z : Block H x y w D) (k : Carries H x y q r) :
    Fits w D r (N+n) := by
  obtain ⟨V,i,G,a,b,l,h,u⟩ := p
  exact ⟨Plus V n,inferInstance,_,_,_,by rw [Fintype.card_sum,Fintype.card_fin]; omega,
    h.insert z,u.insert h.ne k⟩

theorem add (hw : 3 ≤ w) (hD : 4 ≤ D) (p : Fits w D q N) :
    Fits w D (q+1) (N+3) := p.insert (single_block hw hD) (single_rows q)

theorem simple (hw : 3 ≤ w) (hD : 4 ≤ D) (hq : 0 < q) :
    Fits w D q (4+3*(q-1)) := by
  induction q, hq using Nat.le_induction with
  | base => exact ⟨Fin 4,inferInstance,_,_,_,by decide,start_frame hw (by omega),start_rows⟩
  | succ q hq ih => exact (ih.add hw hD).weaken (by omega)

theorem binary (hw : 3 ≤ w) (hD : 4 ≤ D)
    (z : Block H x y w D) (k : ∀ t, Carries H x y t (2*t+c))
    (hc : 3*c ≤ 2*(n+3)) (hn : 3 ≤ n)
    (hq : 0 < q) (hu : q < 2^(h+1)) : Fits w D q (4+(n+3)*h) := by
  induction h generalizing q with
  | zero =>
    rw [pow_one] at hu
    exact (simple hw hD hq).weaken (by omega)
  | succ h ih =>
    by_cases he : q < c+2
    · apply (simple hw hD hq).weaken
      cases h with
      | zero => norm_num at hu ⊢; omega
      | succ h => rw [Nat.mul_succ,Nat.mul_succ]; omega
    let m := (q-c)/2
    rw [pow_succ] at hu
    have hm := (ih (q := m) (by unfold m; omega) (by unfold m; omega)).insert z (k m)
    rw [Nat.mul_succ]
    rcases show q = 2*m+c ∨ q = 2*m+c+1 by unfold m; omega with hq|hq
    · rw [hq]; exact hm.weaken (by omega)
    · rw [hq]; exact (hm.add hw hD).weaken (by omega)

end Fits

theorem narrow (hq : 0 < q) : Fits 3 5 q (4+14*Nat.log 2 q) :=
  Fits.binary (by decide) (by decide) short_block short_rows (by decide) (by decide)
    hq (Nat.lt_pow_succ_log_self (by decide) q)

theorem sparse (hq : 0 < q) : Fits 4 4 q (4+21*Nat.log 2 q) :=
  Fits.binary (by decide) (by decide) branched_block branch_rows (by decide) (by decide)
    hq (Nat.lt_pow_succ_log_self (by decide) q)

end FracDenom.Amplifier
