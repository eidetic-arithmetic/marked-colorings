/-
Clearing the local equations for a coloring gives an integer
point. In the other direction any such point, even with surplus
coverage, bounds the minimum palette size at that fold.
-/
import FracDenom.TreePeel
import FracDenom.PriceBound

open Finset SimpleGraph
namespace FracDenom.Tree
open LPBasis Excess

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t k n : ℕ}
    {B : V → Finset V} {rk : V → ℕ} {par : V → V} {r : V}
    {z : Col G B → ℕ} {f : FracColoring G}

theorem clear_plan (h : Loc G B rk par (restrict B f))
    (hc : Clears k f.w) : Clears k (sol (restrict B f) : Col G B → ℝ) := by
  classical
  choose a ha using hc
  have g (v S) : ∃ n : ℕ, (k:ℝ)*restrict B f v S = n := by
    refine ⟨∑ I ∈ univ.filter (fun I => I ∩ B v = S), a I,?_⟩
    simp only [restrict,mul_sum,ha,Nat.cast_sum]
  choose b hb using g
  rintro (i|v)
  · exact ⟨_,hb i.1.1 i.1.2⟩
  let w := univ.filter (fun S : Finset V => v ∈ S)
  have e : (k:ℝ)*(∑ S ∈ w, restrict B f v S) = ↑(∑ S ∈ w, b v S) := by
    simp only [mul_sum,hb,Nat.cast_sum]
  have l := mul_le_mul_of_nonneg_left (h.cov v) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  rw [mul_one,e] at l
  refine ⟨(∑ S ∈ w, b v S)-k,?_⟩
  rw [sol,mul_sub,mul_one,e,Nat.cast_sub (by exact_mod_cast l)]

theorem Plan.record (p : Plan G t B rk par r) (hc : Clears k f.w) :
    ∃ z, Point (mat G B rk par) rhs k z ∧ Tree.total r z = k*f.weight := by
  have h := loc_restrict (fun v => p.elim.mem v (mem_univ _)) (fun v e => (p.next v e).2) f
  have a := feas_of_loc h
  choose z hz using clear_plan h hc
  refine ⟨z,?_,?_⟩
  · intro i
    simp only [← hz,mul_left_comm ((mat G B rk par i _ : ℤ):ℝ) (k : ℝ),
      ← Finset.mul_sum,a.2 i]
  have e : obj (cost G B r) (sol (restrict B f)) = f.weight := by
    rw [obj_eq,ext_sol h,restrict_total]
  rw [← e]
  simp only [Tree.total,obj,← hz,mul_left_comm ((cost G B r _ : ℤ):ℝ) (k : ℝ),← Finset.mul_sum]

theorem Plan.from_fold (p : Plan G t B rk par r) (h : HasFold G k n) (hk : 0 < k) :
    ∃ z, Point (mat G B rk par) rhs k z ∧ Tree.total r z = n := by
  classical
  obtain ⟨Ω,i,e,⟨F⟩⟩ := h
  have g : Clears k (F.fractional hk).w :=
    fun I => ⟨F.mult I,mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨z,hz,r⟩ := p.record g
  exact ⟨z,hz,by rw [r,F.fractional_weight,e,mul_div_cancel₀ _ (by positivity)]⟩

theorem Plan.price_le (p : Plan G t B rk par r) (hk : 0 < k)
    (h : Point (mat G B rk par) rhs k z) : (foldPrice G k : ℝ) ≤ Tree.total r z := by
  let y (i) := (z i:ℝ)/k
  have hf : Feas (mat G B rk par) rhs y := by
    refine ⟨fun i => by unfold y; positivity,fun i => ?_⟩
    simp only [y,← mul_div_assoc,← Finset.sum_div,h i]
    field_simp
  have hc : Clears k y := fun i => ⟨z i,mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨f,_,hw,e⟩ := p.recover hf hk hc
  choose w g using hw
  have t : (k:ℝ)*f.weight = ↑(∑ I, w I) := by
    simp only [FracColoring.weight,mul_sum,g,Nat.cast_sum]
  obtain ⟨_,C,_,l,d,_⟩ := cleared_list (f := f) (s := k) (fun i => ⟨_,g i⟩) t
  obtain ⟨F,_⟩ := Fold.trim C l d
  have hF : HasFold G k (∑ I, w I) := ⟨_,inferInstance,Fintype.card_fin _,⟨F⟩⟩
  have a : (foldPrice G k:ℝ) ≤ ↑(∑ I, w I) := by exact_mod_cast hF.bound
  rw [← t,e] at a
  unfold obj at a
  simp only [y,← mul_div_assoc,← Finset.sum_div,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at a
  exact a

end FracDenom.Tree
