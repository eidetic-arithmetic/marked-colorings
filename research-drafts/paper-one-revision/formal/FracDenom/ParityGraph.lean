/-
Only three replacement blocks. Reserve one thousandth of the
order for the original graph. The matching can be just as long.
-/
import FracDenom.ParityTail
import FracDenom.ParityCost
import FracDenom.ParityDifference

open SimpleGraph Finset
namespace FracDenom.Parity
open Canopy Base3

variable {V : Type} {s j d g N q : ℕ} {G : SimpleGraph V} {x y : V}
    {S T : AddSubmonoid ℕ}

def girth (N : ℕ) := Nat.log (1000*90902^4) N

def Built (S T : AddSubmonoid ℕ) (j N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (e : Fin j → V × V), Fintype.card V = N ∧ Installed S T 181793 (girth N) G e

theorem limit_eq : degree 3 (90903+3) = 181791 := by decide

theorem room (hn : 1 ≤ N/1000) :
    girth N ≤ Tray.girth (N/1000) ∧ (181791+1)^girth N ≤ N/1000 := by
  have he : (90902^4)^girth N ≤ N/1000 := by
    by_cases hz : girth N = 0
    · rwa [hz,pow_zero]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
    have h := Nat.pow_log_le_self (1000*90902^4) (by omega : N ≠ 0)
    change (1000*90902^4)^girth N ≤ N at h
    rw [mul_pow] at h
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow hz 1000)).trans h
  exact ⟨Nat.le_log_of_pow_le (by decide) he,
    (Nat.pow_le_pow_left (by decide : 181791+1 ≤ 90902^4) _).trans he⟩

theorem cost [Fintype V] (G : SimpleGraph V) (U : Finset V) (hu : U.card ≤ 3) (g D : ℕ) :
    charge G U 3 g D ≤ 217 * Fintype.card V + 216*(D+1)^g := by
  have hv : ∑ v ∈ U, (G.neighborSet v).ncard ≤ 3 * Fintype.card V := by
    have hh := sum_le_sum (s := U) (fun v _ => (Set.ncard_le_card (G.neighborSet v)).trans_eq
      (Nat.card_eq_fintype_card (α := V)))
    rw [sum_const,smul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hu)
  have hm := Nat.mul_le_mul_right ((D+1)^g) hu
  unfold charge
  omega

theorem grow [Fintype V] [DecidableEq V]
    (h : Signal S T 90903 (Tray.girth (N/1000)) G x y)
    (hv : Fintype.card V = N/1000) (hj : j ≤ N/1000) (hn : 2 ≤ N/1000) :
    Built S T j N := by
  obtain ⟨hg,hp⟩ := room (show 1 ≤ N/1000 by omega)
  have he := h 0
  have hg' : (girth N:ℕ∞) ≤ Tray.girth (N/1000) := by exact_mod_cast hg
  have hb := base (hg'.trans (he.wide.trans (egirth_anti le_sup_left)))
    (DegLE.mono le_sup_left he.degree) he.distinct j
  obtain ⟨B,J,K⟩ := Canopy.build (show Rings.Ratio 3 1 from ⟨by decide,by decide,by decide⟩) hb
  have hu : (major x y j).card ≤ 3 := by
    unfold major
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  have hc := K.order.trans (cost _ _ hu _ _)
  rw [limit_eq,card_vertex,hv] at hc
  have hs : Fintype.card (Hub B) ≤ N := by omega
  have hi := install K (by simp [major]) (switches G x y j)
    (connected he.connected x y j) (display h j)
  let m := N - Fintype.card (Hub B)
  rw [limit_eq] at hi
  refine ⟨Branch.Long (Hub B) m,inferInstance,inferInstance,_,_,?_,hi.more (home B none) m⟩
  rw [Branch.add_order,Nat.add_sub_of_le hs]

theorem one (hd : 0 < d) (hq : 0 < q) (hu : d ≤ q+1)
    (hn : 14000000000000000 * forcingSize q + 1000*j ≤ (N:ℝ)) :
    Built (coins d q) (rest d q) j N := by
  have h₁ : 1000*j ≤ N := by exact_mod_cast (show 1000*(j:ℝ) ≤ N by
    linarith [forcingSize_ge_one q])
  have h₂ : 13000000000000 * forcingSize q ≤ ((N/1000:ℕ):ℝ) := by
    have hl : (N:ℝ) < 1000*((N/1000:ℕ):ℝ)+1000 := by
      exact_mod_cast (show N < 1000*(N/1000)+1000 by omega)
    linarith [forcingSize_ge_one q,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨V,i,k,G,x,y,hv,h⟩ := five_signal hd hq hu h₂
  have h₃ : (2:ℝ) ≤ ((N/1000:ℕ):ℝ) := by linarith [forcingSize_ge_one q]
  exact grow h hv (by omega) (by exact_mod_cast h₃)

end FracDenom.Parity
