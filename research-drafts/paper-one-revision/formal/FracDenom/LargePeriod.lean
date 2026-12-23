/-
A sharp transient on exactly N vertices, at eventual period one,
integer fractional chromatic number three and maximum degree four.
-/
import FracDenom.SharpPeriod
import FracDenom.ScaleBudget

open SimpleGraph
namespace FracDenom.AdjacentOrders
open Base3

theorem exact_order (q N : ℕ) (hq : 0 < q) (hN : 3600000000000 * forcingSize q + 2 ≤ (N:ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      Fintype.card U = N ∧ Example H q := by
  obtain ⟨V,i,j,G,h,hc⟩ := example_of_order q hq
  have he : Fintype.card V + 2 ≤ N := by
    have : (Fintype.card V : ℝ) + 2 ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨U,k,l,H,hU,hH,hr⟩ := h.geom.pad (N-Fintype.card V) (by omega)
  refine ⟨U,k,l,H,by omega,hH,hq,hr.chi.trans h.chi,fun s => ?_⟩
  have eqn : foldPrice H s = foldPrice G s :=
    le_antisymm ((hr.fold ..).mpr (foldPrice.has _ _)).bound
      ((hr.fold ..).mp (foldPrice.has _ _)).bound
  exact eqn.trans (h.cost s)

theorem large_onset (N : ℕ) (hN : (4*30000000000000)^2 ≤ N) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (q : ℕ),
      Fintype.card U = N ∧ Example G q ∧ 2 ≤ q ∧ tightGcd G = 1 ∧
      (∀ T d w, 0 < d → (Shifts (foldPrice G) T d w ↔ (q-1)*q ≤ T ∧ w = 3*d)) ∧
      (N : ℝ) * Real.log N / 240000000000000 ≤ Real.log (((q-1)*q : ℕ) : ℝ) := by
  obtain ⟨L,hp,hc,he⟩ := large_scale 3600000000000 30000000000000 N (by decide) hN
  obtain ⟨U,i,j,H,hU,hH⟩ := exact_order (L+1) N (by omega) (by push_cast at hc; exact hc)
  refine ⟨U,i,j,H,L+1,hU,hH,by omega,hH.gcd,fun _ _ _ => hH.onset (by omega),?_⟩
  norm_num at he
  apply he.trans
  apply Real.log_le_log (by positivity)
  rw [Nat.add_sub_cancel]
  exact_mod_cast Nat.le_mul_of_pos_right L (Nat.succ_pos L)

end FracDenom.AdjacentOrders

namespace FracDenom
open AdjacentOrders
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}

def LastGap (G : SimpleGraph V) (s : ℕ) :=
  ¬ TightFold G s ∧ ∀ t > s, TightFold G t

theorem LastGap.bound (h : LastGap G s) (a : V) : s < priceBound (Fintype.card V) := by
  have h1 := (h.2 (s+1) (by omega)).gcd
  have h2 := (h.2 (s+1+1) (by omega)).gcd
  have he := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp h2)
  exact lt_of_not_ge fun hs => h.1 ((foldPrice.tight_by_size a hs).mpr (he ▸ one_dvd _))

theorem AdjacentOrders.Example.last {q : ℕ} (h : Example G q) (hq : 2 ≤ q) :
    LastGap G ((q-1)*q-1) :=
  ⟨fun ht => last_hole hq (h.tight.mp ht),fun _ hs => h.tight.mpr (beyond h.pos (by omega))⟩

/-- The finite last gap can be superexponential, already for connected
graphs with integral fractional chromatic number and maximum degree four. -/
theorem large_last_gap (N : ℕ) (hN : (4*30000000000000)^2 ≤ N) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (k : ℕ),
      Fintype.card U = N ∧ Extensible H ∧ fracChromaticNumber H = 3 ∧ LastGap H k ∧
      0 < k ∧ (N : ℝ) * Real.log N / 240000000000000 ≤ Real.log k := by
  obtain ⟨L,hp,hc,he⟩ := large_scale 3600000000000 30000000000000 N (by decide) hN
  obtain ⟨U,i,j,H,hU,hH⟩ := exact_order (L+1) N (by omega) (by push_cast at hc; exact hc)
  have hl : L ≤ (L+1-1)*(L+1)-1 := by
    rw [Nat.add_sub_cancel]
    have := Nat.le_mul_of_pos_left (L+1) hp
    omega
  refine ⟨U,i,j,H,_,hU,hH.geom,hH.chi,hH.last (by omega),hp.trans_le hl,?_⟩
  norm_num at he
  exact he.trans (Real.log_le_log (by positivity) (by exact_mod_cast hl))

end FracDenom
