/-
A first distinguishing test at superexponential order, on exactly N
vertices. The added edge and the probe are disjoint.
-/
import FracDenom.DelayedEdge
import FracDenom.BridgePad
import FracDenom.MassAsymptotic

open SimpleGraph
namespace FracDenom
open Base3 Direct WalshCircuit.DigitBank

theorem Direct.RangeForces.delayed_at {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a y : V} {L : ℕ}
    (h : RangeForces G a y 1 1 L) (hL : 0 < L) (N : ℕ) (hN : Fintype.card V + 15 ≤ N) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H J : SimpleGraph U) (x b p q : U)
      (k : ℕ), Fintype.card U = N ∧ L < k ∧ DelayedEdge H J x b p q k := by
  obtain ⟨W,e,d,K,i,r,hr,hn,hc,ht,hj,ha,hy⟩ :=
    Bridge.pad h.connected h.triangles h.left.le h.distinct h.joined (N-10) (by omega)
  have hs : Synchrony K (i a) (i y) :=
    ⟨hr.injective.ne h.distinct,ht _,ht _,fun s z =>
      (pairCount.retract i r hr).trans (h.tight_count s z)⟩
  obtain ⟨k,hk,hD⟩ := Switch.delay hs (DegLE.mono le_sup_left hj) hc ht ha
    (hy.trans h.right.le) hL (fun t hp he => (pairCount.retract i r hr).mpr
      (h.box t hp he (fun _ => 0) (fun _ => Nat.zero_le _)))
  refine ⟨_,_,_,_,_,_,_,_,_,_,?_,hk,hD⟩
  rw [Fintype.card_sum, Fintype.card_fin, hn]; omega

/-- Even at identical real and tight integral faces, the necessary order
of a marked test has log of order N log N. -/
theorem delayed_edge (N : ℕ) (hN : (4 * 1200000)^2 ≤ N) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H J : SimpleGraph U) (a b p q : U)
      (k : ℕ), Fintype.card U = N ∧ DelayedEdge H J a b p q k ∧
        (N : ℝ) * Real.log N / 9600000 ≤ Real.log ((k-1 : ℕ) : ℝ) := by
  have hl : Real.log 2 ≤ Real.log (2 + Real.log 2) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))
  have hp : 0 < Real.log (2 + Real.log 2) :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hl
  have hb : forcingSize 1 ≤ 2 := by
    norm_num [forcingSize]
    linarith [(div_le_one hp).mpr hl]
  obtain ⟨h,h₁,h₂⟩ := scale_aff 1200000 0 N (by decide) (by norm_num at *; omega)
  simp only [add_zero] at h₁ h₂
  have hr : 30000 ≤ r h := by unfold r; norm_num at hN; omega
  obtain ⟨V,j,m,G,x,y,hG,hcard⟩ := Direct.scale_forcing 1 1 h (by decide) le_rfl (by omega)
  have hu : (1200000 : ℝ) * r h ≤ N := by exact_mod_cast h₁
  have hw : (30000 : ℝ) ≤ r h := by exact_mod_cast hr
  have hn : (Fintype.card V : ℝ) + 15 ≤ N := by linarith
  have hL : 0 < (r h)^(r h-1) := pow_pos (by omega) _
  obtain ⟨U,i,l,H,J,a,b,p,q,k,he,hk,hD⟩ := hG.delayed_at hL N (by exact_mod_cast hn)
  refine ⟨U,i,l,H,J,a,b,p,q,k,he,hD,?_⟩
  have hm : Real.log (↑((r h)^(r h-1)) : ℝ) ≤ Real.log ((k-1:ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hL) (by exact_mod_cast Nat.le_sub_one_of_lt hk)
  apply le_trans _ hm
  simpa only [r,Nat.cast_pow,Nat.cast_ofNat,show (8:ℝ) * 1200000 = 9600000 by norm_num] using
    log_predecessor (C := 1200000) (by norm_num) hN h₂

end FracDenom
