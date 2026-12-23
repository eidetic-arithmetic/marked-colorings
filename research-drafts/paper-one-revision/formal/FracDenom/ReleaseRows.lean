/-
Normalize the excess by k. The number p then occurs only on
the right of a system of m+1 ternary rows, even with arbitrary
restrictions on which words may occur.
-/
import FracDenom.LargeDirection
import FracDenom.CompletionSeen

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings LPBasis

def height (m : ℕ) := rayBound (m+1)
def cutoff (m u : ℕ) := (2^m+1)*height m*rayBound u

namespace Sample
variable {M : Type} [Fintype M] [DecidableEq M] {S : Word M → Prop}
    {p k D q : ℕ} {x : Sample M} {v : Option (Word M) → ℕ}

def tests : Option M → Option (Word M) → ℤ
  | none, none => -1
  | none, some _ => 1
  | some _, none => 0
  | some i, some b => if b i then 1 else 0

def goal (p k : ℕ) (i : Option M) : ℤ := i.elim p (fun _ => k)

noncomputable def lift (k : ℕ) (x : Sample M) (b : Option (Word M)) : ℝ :=
  b.elim ((slack x : ℝ)/k) (fun b => col x b)

omit [Fintype M] [DecidableEq M] in
theorem tests_small (i : Option M) (j : Option (Word M)) : tests i j ^ 2 ≤ 1 := by
  cases i <;> cases j <;> norm_num [tests]
  split <;> norm_num

theorem to_rows (hk : 0 < k) (hx : Good p k S x) :
    Along (tests (M := M)) (goal p k) (lift k x) ((grade x:ℝ)/k) := by
  constructor
  · rintro (_|b)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  rintro (_|i)
  · rw [Fintype.sum_option]
    have he : (p:ℝ)*grade x + slack x = (k:ℝ)*width x := by exact_mod_cast hx.budget
    have hm : (width x:ℝ) = ∑ b, (col x b:ℝ) := by simp [width]
    simp [tests,goal,lift,← hm]
    field_simp
    linarith
  · rw [Fintype.sum_option]
    have he : ∑ b ∈ univ.filter (fun b : Word M => b i), (col x b:ℝ) = grade x := by
      exact_mod_cast hx.count i
    simpa [tests,goal,lift,sum_filter,div_mul_cancel₀ _ (show (k:ℝ) ≠ 0 by positivity)] using he

def piece (k q : ℕ) (v : Option (Word M) → ℕ) : Sample M :=
  pack (k*q) (k*v none) (fun b => v (some b))

theorem of_rows (he : Along tests (goal p k) (fun j => (v j:ℝ)) q)
    (ha : ∀ b, v (some b) ≠ 0 → S b) : Good p k S (piece k q v) := by
  constructor
  · have hh := he.value none
    rw [Fintype.sum_option] at hh
    simp [goal,tests] at hh
    have hn : ∑ b, v (some b) = q*p+v none := by
      have hh' : ∑ b, (v (some b):ℝ) = (q:ℝ)*p+v none := by linarith
      exact_mod_cast hh'
    change p*(k*q)+k*v none = k*∑ b, v (some b)
    rw [hn]; ring
  · intro i
    have hi := he.value (some i)
    rw [Fintype.sum_option] at hi
    have he : ∑ b ∈ univ.filter (fun b : Word M => b i), (v (some b):ℝ) = (k:ℝ)*q := by
      simpa [goal,tests,sum_filter,mul_comm] using hi
    change ∑ b ∈ univ.filter (fun b : Word M => b i), v (some b) = k*q
    exact_mod_cast he
  · exact ha

theorem removable (h : Ratio p k) (hx : Good p k S x)
    (hg : k*((2^Fintype.card M+1)*height (Fintype.card M)*D) < grade x) :
    ∃ (q : ℕ) (y : Sample M), Good p k S y ∧ 0 < q ∧ q ≤ height (Fintype.card M) ∧
      grade y = k*q ∧ ∀ i, y i ≠ 0 → D*y i < x i := by
  have hk := h.den
  have ht := to_rows hk hx
  have hn : (LPBasis.supp (lift k x)).card ≤ 2^Fintype.card M+1 := by
    simpa [Word,Fintype.card_fun] using card_le_univ (LPBasis.supp (lift k x))
  have hgt : ((LPBasis.supp (lift k x)).card:ℝ)*rayBound (Fintype.card (Option M))*D <
      (grade x:ℝ)/k := by
    rw [lt_div_iff₀ (by positivity),mul_comm _ (k:ℝ),Fintype.card_option]
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left k
      (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (height (Fintype.card M)) hn))) hg
  have hp : ∃ i : Option M, goal p k i ≠ 0 :=
    ⟨none,by simp [goal,(show 0 < p from hk.trans h.lt).ne']⟩
  obtain ⟨v,q,hq,hq',he,hu⟩ := ht.large tests_small hp hgt
  rw [Fintype.card_option] at hq'
  have hb (b) (hv : v (some b) ≠ 0) : D*v (some b) < col x b := by
    have hi : (D:ℝ)*v (some b) < col x b := hu _ hv
    exact_mod_cast hi
  have ha (b) (hv : v (some b) ≠ 0) : S b := hx.allow b (Nat.ne_zero_of_lt (hb b hv))
  refine ⟨q,piece k q v,of_rows he ha,hq,hq',rfl,?_⟩
  rintro (_|(_|b)) hi
  · change D*(k*q) < grade x
    rw [mul_left_comm,mul_comm D]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.mul_le_mul_right D
      (hq'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))) hg
  · have hv : v none ≠ 0 := right_ne_zero_of_mul (show k*v none ≠ 0 from hi)
    have he' : (D:ℝ)*v none < (slack x:ℝ)/k := hu none hv
    rw [lt_div_iff₀ (by positivity)] at he'
    change D*(k*v none) < slack x
    rw [mul_comm k,← mul_assoc]
    exact_mod_cast he'
  · exact hb _ hi

end Sample
end FracDenom.Tables
