/-
One actual edge at logarithmic girth on every sufficiently
large order. The full palette sequence before insertion
depends only on L and p, even though E may be arbitrary.
-/
import FracDenom.CriticalPad

open SimpleGraph Finset
namespace FracDenom.Critical
open Girth

variable {E : Finset ℕ} {p L : ℕ}

theorem every_order (hp : 2*L < p) (he : ∀ t ∈ E, 0 < t ∧ t ≤ L) :
    ∃ D A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ N ≥ A,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
        Fintype.card V = N ∧ G.Connected ∧ x ≠ y ∧ ¬G.Adj x y ∧
        DegLE (G ⊔ edge x y) D ∧ Far G (Nat.log B (N/A)) x y ∧
        (Nat.log B (N/A)+1:ℕ) ≤ (G ⊔ edge x y).egirth ∧
        fracChromaticNumber G = rate p L ∧ fracChromaticNumber (G ⊔ edge x y) = rate p L ∧
        (∀ s, foldPrice G s = budget p L s) ∧
        (∀ s, foldPrice (G ⊔ edge x y) s = budget p L s + if s ∈ E then 1 else 0) ∧
        (∀ s, (TightFold G s ↔ p ∣ s) ∧ (TightFold (G ⊔ edge x y) s ↔ p ∣ s)) ∧
        ∀ s ∉ E, ∀ z ≤ s, pairCount G x y s (budget p L s) z := by
  classical
  obtain ⟨D,A,B,ha,hb,h⟩ := (build hp he).every (fun s => by unfold budget; omega)
  refine ⟨D+1,A,B,ha,hb,fun N hN => ?_⟩
  have hb' : A*B^Nat.log B (N/A) ≤ N :=
    (Nat.mul_le_mul_left A (Nat.pow_log_le_self B (Nat.div_pos hN ha).ne')).trans
      (Nat.mul_div_le N A)
  obtain ⟨V,i,G,x,y,hv,j,k⟩ := h _ _ hb'
  obtain ⟨h₁,h₂⟩ := k.values j.distinct hp he
  exact ⟨V,i,inferInstance,G,x,y,hv,j.connected,j.distinct,j.missing,j.degree.add_edge x y,
    j.far,j.girth,h₁,h₂,k.price,k.edit j.distinct,k.tight j.distinct hp he,k.free⟩

end FracDenom.Critical
