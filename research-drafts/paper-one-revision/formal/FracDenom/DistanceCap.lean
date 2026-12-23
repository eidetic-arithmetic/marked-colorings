/-
The two losses at a nonedge satisfy a distance-dependent
triangle with a separate rounding on each side.
-/
import FracDenom.VacancyCount
import FracDenom.TwoPrice

open Finset SimpleGraph
namespace FracDenom.Distance
open Girth Changes

def need (u a : ℕ) := u*a - (u-1)
def left (D : ℕ) := (D+1)/2
def right (D : ℕ) := D/2

variable {q D s n z u v w : ℕ} {V : Type} {G : SimpleGraph V} {x y : V}
    {a b : ℕ → ℕ}

theorem need_succ (hu : 0 < u) (w : ℕ) : need u (w+1) = u*w+1 := by
  rw [need,Nat.mul_succ]; omega

theorem need_ge (hu : 0 < u) (w : ℕ) : w ≤ need u w := by
  cases w with
  | zero => omega
  | succ w =>
    rw [need_succ hu]
    exact Nat.succ_le_succ (Nat.le_mul_of_pos_left w hu)

theorem need_of (hu : 0 < u) (h : ∀ n, z ≤ u*n → w ≤ n) : need u w ≤ z := by
  cases w with
  | zero => simp [need]
  | succ w =>
    rw [need_succ hu]
    exact Nat.lt_of_not_ge (fun he => Nat.not_succ_le_self w (h w he))

theorem need_exact (hu : 0 < u) : need u w ≤ u*n ↔ w ≤ n := by
  cases w with
  | zero => simp [need]
  | succ w =>
    rw [need_succ hu,Nat.add_one_le_iff,mul_lt_mul_iff_right₀ hu,Nat.succ_le_iff]

theorem bounds (hD : 2 ≤ D) : 0 < left D ∧ 0 < right D := by
  unfold left right; omega

variable [Fintype V]

theorem limit (hp : Pair G x y a b) (hD : 2 ≤ D) (hd : Far G D x y)
    (h : pairCount G x y s n z) (hn : 2*s ≤ n) :
    need (left D) (foldPrice G s + a s - n) ≤ z ∧
    need (right D) (foldPrice G s + b s - n) + z ≤ s := by
  classical
  have hz := h.bounded ()
  obtain ⟨hu,hv⟩ := bounds hD
  constructor
  · apply need_of hu
    intro e he
    have hh := ((pairCount.join_iff hp.distinct).mp
      (move (e := e) h hn hd (Nat.zero_le _) (by simpa [left] using he) (by omega))).bound
    rw [hp.joined] at hh
    omega
  have hh : need (right D) (foldPrice G s+b s-n) ≤ s-z := by
    apply need_of hv
    intro e he
    unfold right at he
    have ht := ((identified hp.distinct hp.missing).mp
      (move (e := e) h hn hd (le_refl _) (by omega) (by omega))).bound
    rw [hp.merged] at ht
    omega
  omega

theorem cap (hp : Pair G x y a b) (hD : 2 ≤ D) (hd : Far G D x y) (hc : G.Connected) (s : ℕ) :
    need (left D) (a s) + need (right D) (b s) ≤ s := by
  classical
  have : Nontrivial V := ⟨x,y,hp.distinct⟩
  obtain ⟨u,hu⟩ := hc.preconnected.exists_adj_of_nontrivial x
  have hn := Two.edge_lower hu (foldPrice.has G s)
  obtain ⟨A,i,he,⟨f⟩⟩ := foldPrice.has G s
  have hh := limit hp hD hd (z := f.joint x y) ⟨A,i,inferInstance,f,he,fun _ => rfl⟩ hn
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hh
  omega

structure Plan (D q : ℕ) (a b : ℕ → ℕ) : Prop where
  distance : 2 ≤ D
  positive : 0 < q
  triangle : ∀ s, need (left D) (a s) + need (right D) (b s) ≤ s
  insert : ∀ s ≥ q, a (s+q) = a s+a q
  identify : ∀ s ≥ q, b (s+q) = b s+b q

theorem Plan.schedule (h : Plan D q a b) : Schedule q a b := by
  refine ⟨h.positive,fun s => ?_,h.insert,h.identify⟩
  exact (Nat.add_le_add (need_ge (bounds h.distance).1 _) (need_ge (bounds h.distance).2 _)).trans
    (h.triangle s)

theorem plan (hp : Pair G x y a b) (hD : 2 ≤ D) (hd : Far G D x y) (hc : G.Connected) :
    ∃ q, Plan D q a b := by
  classical
  obtain ⟨q,hq⟩ := hp.schedule
  exact ⟨q,hD,hq.pos,cap hp hD hd hc,hq.left,hq.right⟩

end FracDenom.Distance
