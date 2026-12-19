/-
At every reduced ratio p/k above two, and at every sufficiently large
vertex count, a finite last gap of logarithm of order N log N. The
least onset is exact for all shifts of the physical price sequence.
-/
import FracDenom.CirclePad
import FracDenom.GridGap
import FracDenom.LargePeriod

open SimpleGraph
namespace FracDenom.Rings
open Base3

variable {p k q : ℕ} (h : Ratio p k)
include h

theorem consecutive (N : ℕ) (hq : 0 < q)
    (hN : 3600000000000 * forcingSize q + 2 ≤ ((N/(3*p):ℕ):ℝ)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      Fintype.card W = N ∧ Curve p k (fun t => t%q ≤ t/q) H := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  obtain ⟨V,i,j,G,hV,e⟩ := AdjacentOrders.exact_order q _ hq hN
  have he := curve h e.geom.connected e.geom.degree (A := fun t => t%q ≤ t/q)
    ⟨q,(AdjacentOrders.good_iff hq).mp (AdjacentOrders.left q),hq⟩
    (fun t => by rw [e.cost,AdjacentOrders.price]; split <;> simp_all only [add_zero])
  obtain ⟨v,hv⟩ := e.geom.tip
  obtain ⟨W,f,g,H,hW,hH⟩ := padded h he v hv (Nat.mod_lt N (Nat.mul_pos (by decide) (h.den.trans h.lt)))
  rw [hV,Nat.div_add_mod] at hW
  exact ⟨W,f,g,H,hW,hH⟩

theorem consecutive_gap {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hq : 2 ≤ q)
    (c : Curve p k (fun t => t%q ≤ t/q) G) :
    GridGap G k ((q-1)*q-1) := by
  have hq' : 0 < q := by omega
  have ht (u) := (c.tight h u).trans (AdjacentOrders.good_iff hq').symm
  exact ⟨fun e => AdjacentOrders.last_hole hq ((ht _).mp e),
    fun _ hh => (ht _).mpr (AdjacentOrders.beyond hq' (by omega))⟩

theorem rational_gap (N : ℕ) (hN : (4*(3*p*60000000000000))^2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (q t : ℕ),
      Fintype.card W = N ∧ Curve p k (fun j => j%q ≤ j/q) H ∧
      2 ≤ q ∧ t = (q-1)*q-1 ∧ 0 < t ∧ GridGap H k t ∧
      (∀ T d w, 0 < d → (Shifts (foldPrice H) T d w ↔ k*t < T ∧ k*w = p*d)) ∧
      (N:ℝ)*Real.log N / (1440000000000000*p) ≤ Real.log t := by
  have hp := h.den.trans h.lt
  obtain ⟨L,hl,hc,he⟩ := large_scale (3*p*7200000000000) (3*p*60000000000000)
    N (by omega) hN
  let M := N/(3*p)
  have hu : N < 3*p*(M+1) := by
    have := Nat.mod_lt N (Nat.mul_pos (show 0 < 3 by decide) hp)
    have h' := Nat.div_add_mod N (3*p)
    unfold M
    rw [Nat.mul_succ]
    omega
  have hu' : (N:ℝ) < 3*p*((M:ℝ)+1) := by exact_mod_cast hu
  have hD : 3600000000000 * forcingSize (L+1) + 2 ≤ (M:ℝ) := by
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
    have hl' := mul_le_mul_of_nonneg_left (forcingSize_ge_one (L+1)) hp'.le
    push_cast at hc
    apply le_of_mul_le_mul_left _ hp'
    linarith
  obtain ⟨W,i,j,H,hW,e⟩ := consecutive h N (q := L+1) (by omega) hD
  have hg := consecutive_gap h (by omega : 2 ≤ L+1) e
  have hv : L ≤ (L+1-1)*(L+1)-1 := by
    rw [Nat.add_sub_cancel]
    have := Nat.le_mul_of_pos_left (L+1) hl
    omega
  refine ⟨W,i,j,H,L+1,_,hW,e,by omega,rfl,hl.trans_le hv,hg,
    fun _ _ _ => grid_onset h e hg,?_⟩
  apply le_trans _ (Real.log_le_log (show 0 < (L:ℝ) by positivity) (by exact_mod_cast hv))
  push_cast at he
  convert he using 2
  ring

end FracDenom.Rings
