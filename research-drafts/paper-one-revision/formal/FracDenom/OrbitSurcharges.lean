/-
For any cutoff, a slightly higher rational price supports all the prescribed increments with an exact tail.
-/
import FracDenom.OrbitUpper
import FracDenom.IntegerLineThreshold

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings Swing Interpolation
variable {q h n t m s a r k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}


theorem strict_tests (hq : 2*h < q) (hh : 0 < h)
    (he : ∀ i ∈ E, 0 < i ∧ i ≤ L ∧ h*(q*i/h+1) = q*i+1) :
    ∃ n k, Ratio n k ∧ q*k < h*n ∧ (∀ s, 0 < s → s ≤ L → roundUp n k s = q*s/h+1) ∧
      Universal (roundUp n k) E := by
  obtain ⟨n,k,d,hu,hc⟩ := closer hq hh L
  refine ⟨n,k,d,hu,hc,IntegerLine.independent hq hh (Price.circle d) (fun _ => above d hu) ?_⟩
  intro t ht
  obtain ⟨hs,hl,hv⟩ := he t ht
  rw [hc t hs hl,hv]

theorem strict_prices (hq : 2*h < q) (hh : 0 < h)
    (he : ∀ i ∈ E, 0 < i ∧ i ≤ L ∧ h*(q*i/h+1) = q*i+1) :
    ∃ n k, Ratio n k ∧ q*k < h*n ∧
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        (∀ s, 0 < s → s ≤ L → foldPrice G s = q*s/h+1 + if s ∈ E then 1 else 0) ∧
        ∀ s, L < s → foldPrice G s = roundUp n k s := by
  obtain ⟨n,k,d,hu,hc,hb⟩ := strict_tests hq hh he
  obtain ⟨V,i,G,v⟩ := ((Low.all_subsets).mp hb).2 E (Subset.refl _)
  refine ⟨n,k,d,hu,V,i,G,fun s hs hl => ?_,fun s hs => ?_⟩
  · rw [v,Low.subsetPrice,hc s hs hl]
  have hh : s ∉ E := fun hl => hs.not_ge (he s hl).2.1
  simp [v,Low.subsetPrice,hh]

end FracDenom.Orbit
