/-
Alternation on a fixed prefix costs the same at the attained rate and above it.
-/
import FracDenom.DoublingClassify

open Finset SimpleGraph
namespace FracDenom.Doubling

open Base3 Higher Levels
variable {c b k t s q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

variable [Fintype V]

theorem periodic (hc : 3 ≤ c) (hp : 0 < q) :
    ∃ (U : Type) (_ : Fintype U) (K : SimpleGraph U),
      DegLE K (limitDegree c) ∧ Paired c (q ∣ ·) (foldPrice K) ∧
      (Fintype.card U : ℝ) ≤ (coefficient c : ℝ) * forcingSize q := by
  obtain ⟨U,j,H,w,e,h,m⟩ := periodic_graph (show 3 ≤ 2*c-3 by omega) hp
  exact ⟨_,inferInstance,graph hc H,degree hc e,make hc w h,scale m⟩

theorem Paired.prefix (a : Paired c (q ∣ ·) (foldPrice G)) (hc : 3 ≤ c) :
    PrefixAt c (2*(q-1)) G := by
  apply by_pair
  · intro _; simp [(foldPrice.series G).zero,fees,alternate]
  · intro k h
    have n : ¬q ∣ k+1 := fun e => by have := Nat.le_of_dvd (by omega : 0 < k+1) e; omega
    rw [(a k).1,odd_fee hc,fee,ite_eq_right n]
  intro k h
  have n : ¬q ∣ k+1 := fun e => by have := Nat.le_of_dvd (by omega : 0 < k+1) e; omega
  rw [(a k).2,even_fee,fee,ite_eq_right n]

theorem Paired.cost (a : Paired c (q ∣ ·) (foldPrice G)) (hc : 3 ≤ c) (hp : 0 < q) :
    forcingSize q ≤ 4 * (Fintype.card V : ℝ) := by
  have w := (a.prefix hc).lower
  rw [show 2*(q-1)/2+1=q by omega] at w
  have v := (HasFold.each G 1).bound
  rw [one_mul] at v
  have n := (a.original hc (foldPrice.series G).zero).1 1
  rw [mul_one] at n
  exact forcingSize_lower (by omega) hp w

variable [DecidableEq V]

theorem strict_rate (hc : 3 ≤ c) (a : fees c (alternate c) ≤ foldPrice G) :
    (c : ℝ) < fracChromaticNumber G := by
  obtain ⟨t,h,k,-⟩ := small_tight_fold G
  have ht := a t
  have e : c*t < foldPrice G t := by
    apply lt_of_lt_of_le _ ht
    rw [fees,alternate,ite_eq_right h.ne']
    apply Nat.lt_add_of_pos_right
    split <;> omega
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ t)
  rw [← foldPrice.tight_iff.mp k]
  exact_mod_cast e

theorem strict_den (hc : 3 ≤ c) (hp : 0 < L) (a : fees c (alternate c) ≤ foldPrice G)
    (h : PrefixAt c (2*L) G) {i : ℤ} {d : ℕ} (hd : 0 < d)
    (he : fracChromaticNumber G = i / d) : 2*L ≤ d := by
  have t := h (2*L) le_rfl
  rw [fees,alternate,ite_eq_right (show 2*L ≠ 0 by omega),ite_eq_left (dvd_mul_right ..)] at t
  have ht : 0 < (↑(2*L:ℕ):ℝ) := by positivity
  have u : fracChromaticNumber G ≤ c + 1 / (↑(2*L:ℕ):ℝ) := by
    refine ((foldPrice.has G (2*L)).ratio (by omega)).trans_eq ?_
    rw [t]; push_cast; field_simp
  have z := denom_ge (b:=c) (ε:=1 / (↑(2*L:ℕ):ℝ)) (by exact_mod_cast strict_rate hc a)
    (by exact_mod_cast u) hd he
  rw [div_mul_eq_mul_div,one_mul,one_le_div ht] at z
  exact_mod_cast z

end FracDenom.Doubling
