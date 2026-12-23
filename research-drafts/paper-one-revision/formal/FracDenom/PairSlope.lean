/-
For any nonnegative additive grading and observable, normalization
on the monoid takes its convex hull already on the generators.
-/
import FracDenom.PairMass

namespace FracDenom.PairTable

variable {A : Type} [AddCommMonoid A] {f w : A →+ ℕ} {T : Set A}

def rates (f w : A →+ ℕ) (T : Set A) :=
  {r : ℝ | ∃ x ∈ T, 0 < w x ∧ r = (f x : ℝ) / w x}

theorem ratio_sum (x y : A) (u : 0 < w x) (v : 0 < w y)
    {C : Set ℝ} (h : Convex ℝ C) (hx : (f x:ℝ)/w x ∈ C) (hy : (f y:ℝ)/w y ∈ C) :
    (f (x+y):ℝ)/w (x+y) ∈ C := by
  let p := (w x:ℝ)/(w (x+y):ℝ)
  let q := (w y:ℝ)/(w (x+y):ℝ)
  have g : 0 < w (x+y) := by rw [map_add]; omega
  have e : p+q = 1 := by
    unfold p q
    rw [← add_div,← Nat.cast_add,← map_add,div_self (by positivity)]
  have j : p • ((f x:ℝ)/w x) + q • ((f y:ℝ)/w y) = (f (x+y):ℝ)/w (x+y) := by
    simp only [p,q,smul_eq_mul,map_add,Nat.cast_add]
    field_simp
  rw [← j]
  exact h hx hy (by unfold p; positivity) (by unfold q; positivity) e

theorem rates_closure (l : ∀ x ∈ AddSubmonoid.closure T, w x = 0 → x = 0) :
    convexHull ℝ (rates f w (AddSubmonoid.closure T)) = convexHull ℝ (rates f w T) := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro r ⟨x,h,p,rfl⟩
    change x ∈ AddSubmonoid.closure T at h
    revert p
    induction h using AddSubmonoid.closure_induction with
    | zero => simp
    | mem x hx => exact fun p => subset_convexHull ℝ _ ⟨x,hx,p,rfl⟩
    | add x y rx ry hx hy =>
      by_cases u : w x = 0
      · simpa only [l x rx u,zero_add] using hy
      by_cases v : w y = 0
      · simpa only [l y ry v,add_zero] using hx
      have a := Nat.pos_of_ne_zero u
      have b := Nat.pos_of_ne_zero v
      exact fun _ => ratio_sum x y a b (convex_convexHull ℝ _) (hx a) (hy b)
  apply convexHull_mono
  rintro r ⟨x,h,p,rfl⟩
  exact ⟨x,AddSubmonoid.subset_closure h,p,rfl⟩

end FracDenom.PairTable
