/-
Turn a real point with a clearing denominator into a literal list.
When all vertices have unit coverage we recover the entire input
point after normalizing an actual fold.
-/
import FracDenom.SliceTest
import FracDenom.FoldBound
import FracDenom.SmallPiece

open Finset SimpleGraph
namespace FracDenom
open LPBasis

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s n : ℕ}
    {f : FracColoring G}

theorem cleared_list (hc : Clears s f.w) (hn : (s:ℝ)*f.weight = n) :
    ∃ (J : Fin n → Finset V) (C : V → Finset (Fin n)),
      (∀ I, (hist J univ I : ℝ) = s * f.w I) ∧
      (∀ x, s ≤ (C x).card) ∧
      (∀ ⦃x y⦄, G.Adj x y → Disjoint (C x) (C y)) ∧
      (∀ x, f.TightAt x → (C x).card = s) ∧
      (∀ i x, i ∈ C x ↔ x ∈ J i) := by
  choose w hw using hc
  have he (S : Finset (Finset V)) : ((∑ I ∈ S, w I : ℕ) : ℝ) = s * ∑ I ∈ S, f.w I := by
    simp only [Nat.cast_sum,← hw,Finset.mul_sum]
  have ht : ∑ I, w I = n := by exact_mod_cast (he univ).trans hn
  obtain ⟨J,hJ,hP⟩ := list_of_counts w ht
  let C (x : V) := univ.filter fun i => x ∈ J i
  have hv (x) : ((C x).card : ℝ) =
      s * ∑ I ∈ univ.filter (fun I : Finset V => x ∈ I), f.w I := by
    unfold C
    rw [hP (fun I => x ∈ I),he]
  refine ⟨J,C,fun I => ?_,fun x => ?_,?_,fun x h => ?_,fun i x => by simp [C]⟩
  · have hi : hist J univ I = w I := by
      simpa [hist,Finset.sum_filter] using hP (fun K => K = I)
    rw [hi,hw]
  · have h := mul_le_mul_of_nonneg_left (f.cover x) (Nat.cast_nonneg (α := ℝ) s)
    rw [← hv,mul_one] at h
    exact_mod_cast h
  · intro x y a
    rw [Finset.disjoint_left]
    intro i hx hy
    have hh : ¬ G.IsIndepSet (J i : Set V) :=
      fun e => e (mem_filter.mp hx).2 (mem_filter.mp hy).2 a.ne a
    have hz : (w (J i) : ℝ) = 0 := by rw [← hw,f.indep _ hh,mul_zero]
    exact hJ i (by exact_mod_cast hz)
  · have h' := hv x
    rw [show _ = (1:ℝ) from h,mul_one] at h'
    exact_mod_cast h'

theorem cleared_fold (hs : 0 < s) (hc : Clears s f.w) (hn : (s:ℝ)*f.weight = n)
    (ht : ∀ x, f.TightAt x) :
    ∃ g : Fold G (Fin n) s, (g.fractional hs).w = f.w := by
  obtain ⟨J,C,hJ,-,hd,hc',he⟩ := cleared_list hc hn
  let g : Fold G (Fin n) s := ⟨C,fun v => hc' v (ht v),hd⟩
  have h : g.cls = J := by
    funext i
    ext x
    rw [Fold.mem_cls]
    exact he i x
  refine ⟨g,?_⟩
  funext I
  change (hist g.cls univ I : ℝ) / s = _
  rw [h,hJ,mul_div_cancel_left₀ _ (by positivity)]

theorem Fold.fractional_tight [Fintype Ω] [DecidableEq Ω] (g : Fold G Ω s) (hs : 0 < s)
    (v : V) : (g.fractional hs).TightAt v := by
  unfold FracColoring.TightAt Fold.fractional
  rw [← Finset.sum_div,← Nat.cast_sum,g.sum_mult (fun I => v ∈ I)]
  simp [show (s : ℝ) ≠ 0 by positivity,g.size]

theorem Fold.readout [Fintype Ω] [DecidableEq Ω] (g : Fold G Ω s)
    (hs : 0 < s) (u : Finset V → ℝ) :
    (s:ℝ) * ∑ I, (g.fractional hs).w I * u I = ∑ o, u (g.cls o) := by
  rw [Finset.mul_sum,← hist_sum g.cls univ u]
  exact sum_congr rfl fun I _ => by
    change (s:ℝ)*((hist g.cls univ I : ℝ)/s * u I) = _
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity),mul_comm]

end FracDenom
