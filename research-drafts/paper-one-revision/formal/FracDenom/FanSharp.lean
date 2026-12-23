/-
Most expensive tables with at most r generators through scale M.
Distinguishing them only on one rectangle already costs the
right number of bits, without any condition on the graph's price.
-/
import FracDenom.FanGraph
import FracDenom.ShapeWindow

open SimpleGraph Finset
namespace FracDenom.Fan
open PairTable Shape

variable {H r d w N L : ℕ} {T : Finset Pair}

theorem fits_span (t : T ⊆ box L) (g : ¬ Fits T L w N) {n : ℕ}
    {G : SimpleGraph (Fin n)} {x y : Fin n}
    (a : TreewidthLE G w) (b : monoid G x y = span T) : N < n := by
  by_contra! c
  apply g
  refine ⟨n,c,G,x,y,a,?_⟩
  intro u f
  change u ∈ monoid G x y ↔ _
  rw [b]
  exact box_iff t f

theorem tune (p : 2 ≤ H) (a : r ≤ H^2) (i : 0 < d → r*2^(d-1) < H^2) :
    ∃ s e, s ≤ r ∧ s*2^e ≤ 3*(H/2)^2 ∧ r*(1+d) ≤ 45*(s*e) := by
  let L := H/2
  have c : H^2 ≤ 9*L^2 := by
    calc
      _ ≤ (3*L)^2 := Nat.pow_le_pow_left (by unfold L; omega) _
      _ = _ := by ring
  let s := min r (L^2)
  have u : r ≤ 9*s := by unfold s; omega
  have v : s ≤ r := min_le_left ..
  let e := max 1 (d-3)
  refine ⟨s,e,v,?_,?_⟩
  · change s*2^e ≤ 3*L^2
    by_cases j : d ≤ 4
    · rw [show e = 1 by unfold e; omega]
      have : s ≤ L^2 := min_le_right ..
      omega
    have k := i (by omega)
    rw [show d-1 = e+2 by unfold e; omega,pow_add,← mul_assoc] at k
    have := Nat.mul_le_mul_right (2^e) v
    omega
  have f : 1+d ≤ 5*e := by unfold e; omega
  exact (Nat.mul_le_mul u f).trans_eq (by ring)

theorem sharp (p : 2 ≤ H) (a : r ≤ H^2) (i : 0 < d → r*2^(d-1) < H^2)
    (f : 45*((2*w+6)*N+1) < r*(1+d)) :
    ∃ T ⊆ box (H/2), T.Nonempty ∧ Input H T ∧ #T ≤ r ∧ ¬ Fits T (H/2) w N ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n),
        TreewidthLE G w → monoid G x y = span T → N < n := by
  obtain ⟨s,e,b,c,j⟩ := tune p a i
  have h : (2*w+6)*N+1 < s*e := by omega
  obtain ⟨T,t,v,g⟩ := sparse_bits c h
  have l : 0 < s := Nat.pos_of_ne_zero (by intro y; rw [y,zero_mul] at h; omega)
  refine ⟨T,t,card_pos.mp (by omega),?_,v.le.trans b,g,
    fun _ _ _ a z => fits_span t g a z⟩
  intro x u
  obtain ⟨⟨q,k⟩,_,y⟩ := inside.mp (t u)
  omega

end FracDenom.Fan
