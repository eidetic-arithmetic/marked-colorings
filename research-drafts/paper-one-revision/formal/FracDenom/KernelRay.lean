/-
A short integral ray supported on the support of a nonzero nonnegative
real solution. The bound depends only on the size of the support. The
set of equations can even be infinite.
-/
import FracDenom.LPBasis

open Finset
namespace FracDenom.LPBasis
noncomputable section
open Classical

variable {R C : Type} [Fintype C] {A : R → C → ℤ} {x : C → ℝ} {K : ℕ}

def Balanced (A : R → C → ℤ) (x : C → ℝ) :=
  ∀ i, ∑ j, (A i j : ℝ) * x j = 0

def rayBound (K : ℕ) := Nat.sqrt (K ^ K)

private def rows (A : R → C → ℤ) : Option R → C → ℤ
  | none => fun _ => 1
  | some i => A i

private def rhs : Option R → ℤ
  | none => 1
  | some _ => 0

private def penalty (x : C → ℝ) (j : C) : ℤ := if x j = 0 then 1 else 0

omit [Fintype C] in
private lemma pen_pos (x : C → ℝ) (j : C) : 0 ≤ (penalty x j : ℝ) := by
  unfold penalty
  split <;> simp

private lemma normalized (hx : ∀ j, 0 ≤ x j) (ha : Balanced A x)
    (ht : 0 < ∑ j, x j) :
    Opt (rows A) rhs (penalty x) (fun j => x j / ∑ k, x k) ∧
    obj (penalty x) (fun j => x j / ∑ k, x k) = 0 := by
  have hz : obj (penalty x) (fun j => x j / ∑ k, x k) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases he : x j = 0 <;> simp [penalty,he]
  refine ⟨⟨⟨fun j => div_nonneg (hx j) ht.le,?_⟩,?_⟩,hz⟩
  · intro i
    cases i with
    | none => simpa [rows,rhs,← Finset.sum_div] using div_self ht.ne'
    | some i =>
      simp only [rows,rhs,← mul_div_assoc,← Finset.sum_div,ha i,zero_div,Int.cast_zero]
  · intro y hy
    rw [hz]
    exact sum_nonneg fun j _ => mul_nonneg (pen_pos x j) (hy.1 j)

theorem short_ray (hA : ∀ i j, A i j ^ 2 ≤ 1)
    (hx : ∀ j, 0 ≤ x j) (ha : Balanced A x) (ht : 0 < ∑ j, x j)
    (hK : (supp x).card ≤ K) :
    ∃ m : C → ℕ, (∀ j, x j = 0 → m j = 0) ∧ Balanced A (fun j => (m j : ℝ)) ∧
      0 < ∑ j, m j ∧ ∑ j, m j ≤ rayBound K := by
  obtain ⟨hop,hobj⟩ := normalized hx ha ht
  obtain ⟨y,hy,hmin⟩ := exists_basic hop
  have hz : obj (penalty x) y = 0 := le_antisymm
    ((hy.2 _ hop.1).trans_eq hobj) (hobj ▸ hop.2 _ hy.1)
  have sub (j) (he : x j = 0) : y j = 0 := by
    have hj := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => mul_nonneg (pen_pos x j) (hy.1.1 j))).mp hz j (mem_univ j)
    simpa [penalty,he] using hj
  have hs : (supp y).card ≤ K := by
    refine (card_le_card ?_).trans hK
    intro j hj
    simp only [supp,mem_filter,mem_univ,true_and] at hj ⊢
    exact fun he => hj (sub j he)
  have hb (i) : ∑ j ∈ supp y, rows A i j ^ 2 ≤ (K : ℤ) := by
    calc
      _ ≤ ∑ _j ∈ supp y, (1 : ℤ) := sum_le_sum fun j _ => by
        cases i with
        | none => simp [rows]
        | some i => exact hA i j
      _ ≤ _ := by simpa using (show ((supp y).card : ℤ) ≤ K by exact_mod_cast hs)
  obtain ⟨q,hq,hbq,hp⟩ := basic_denominator hy hmin hb
  choose p hp using hp
  let m (j) := (p j).toNat
  have hm (j) : (m j : ℝ) = (q : ℝ) * y j := by
    have hn : (0 : ℝ) ≤ p j := (hp j) ▸ mul_nonneg (Nat.cast_nonneg q) (hy.1.1 j)
    have h : 0 ≤ p j := by exact_mod_cast hn
    rw [hp]
    exact_mod_cast Int.toNat_of_nonneg h
  have htotal : ∑ j, y j = 1 := by simpa [rows,rhs] using hy.1.2 none
  have htq : ∑ j, m j = q := by
    have h : ∑ j, (m j : ℝ) = (q : ℝ) := by
      simp only [hm,← Finset.mul_sum,htotal,mul_one]
    exact_mod_cast h
  refine ⟨m,fun j hj => ?_,fun i => ?_,htq.symm ▸ hq,?_⟩
  · have h := hm j
    simpa [sub j hj] using h
  · have h : ∑ j, (A i j : ℝ) * y j = 0 := by simpa [rows,rhs] using hy.1.2 (some i)
    simp only [hm,mul_left_comm (A i _ : ℝ) (q : ℝ),← Finset.mul_sum,h,mul_zero]
  · rw [htq,rayBound,Nat.le_sqrt,← sq]
    have hk : 0 < K := by
      by_contra! h
      have hy0 : supp y = ∅ := card_eq_zero.mp (by omega)
      have hn (j) : y j = 0 := by
        by_contra hne
        have : j ∈ supp y := by simp [supp,hne]
        simp [hy0] at this
      simp [hn] at htotal
    exact hbq.trans (Nat.pow_le_pow_right hk hs)

end
end FracDenom.LPBasis
