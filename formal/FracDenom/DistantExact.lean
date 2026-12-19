/-
Exactness is automatic for covers by a multiset of color classes.
The colors used at a vertex may be given by any set of indices of
the multiset. Repeated classes are allowed.
-/
import FracDenom.DistantLaw

open SimpleGraph Finset
namespace FracDenom

variable {V W U Ω : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype Ω] [DecidableEq Ω] {p k g d t : ℕ}

theorem tight_cover_card (H : SimpleGraph V) (hk : 0 < k) (ht : 0 < t)
    (h : ∀ f : FracColoring H, f.weight = (p:ℝ)/k → ∀ x, f.TightAt x)
    (hn : Fintype.card Ω = p*t) (C : V → Finset Ω)
    (hc : ∀ x, k*t ≤ (C x).card) (he : ∀ ⦃x y⦄, H.Adj x y → Disjoint (C x) (C y))
    (x : V) : (C x).card = k*t := by
  let J (o : Ω) := univ.filter fun y => o ∈ C y
  let a (_ : Ω) := 1/((k*t:ℕ):ℝ)
  have hs (y : V) : (∑ o ∈ univ.filter (fun o => y ∈ J o), a o) =
      ((C y).card:ℝ)/((k*t:ℕ):ℝ) := by simp [J,a,div_eq_mul_inv]
  have hi (o) (_ : a o ≠ 0) : H.IsIndepSet (J o : Set V) := by
    intro v hv w hw _ e
    exact disjoint_left.mp (he e) (mem_filter.mp hv).2 (mem_filter.mp hw).2
  have ha (y) : 1 ≤ ∑ o ∈ univ.filter (fun o => y ∈ J o), a o := by
    rw [hs,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hc y
  obtain ⟨f,hf,hl⟩ := frac_of_family J a (fun _ => by unfold a; positivity) hi ha
  have hq : f.weight = (p:ℝ)/k := by
    rw [hf]
    simp [a,hn]
    field_simp
  have hm := hl (fun A => if x ∈ A then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter] at hm
  have hd := (hs x).symm.trans (hm.symm.trans (h f hq x))
  rw [div_eq_iff (by positivity),one_mul] at hd
  exact_mod_cast hd

namespace Distant.Mount
variable (B : Mount V W U p k g d) (F : SimpleGraph V)

theorem cover (hk : 0 < k) (ht : 0 < t) (hn : Fintype.card Ω = p*t)
    (C : V × U → Finset Ω) (hc : ∀ x, k*t ≤ (C x).card)
    (he : ∀ ⦃x y⦄, (B.net F).Adj x y → Disjoint (C x) (C y)) :
    (∀ x, (C x).card = k*t) ∧
      ∃ f : Fold F Ω (k*t), ∀ i, C (B.tip i) = f.colors i := by
  have h := tight_cover_card (B.net F) hk ht (B.tight_net F) hn C hc he
  exact ⟨h,B.back F hn ⟨C,h,fun _ _ e => he e⟩⟩

end Distant.Mount
end FracDenom
