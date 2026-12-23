/-
Raising the base after a veto retains a strict fractional increase and the one-spare horizon.
-/
import FracDenom.DoublingVeto

open Finset SimpleGraph
namespace FracDenom.Doubling

open Base3 Higher Levels
variable {c b k t s q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

open Direct

def allowance (b : ℕ) := highCost b 189648000

theorem budget (b n L : ℕ) (h : (n : ℝ) ≤ 189648000 * forcingSize L) :
    (highCost b n : ℝ) ≤ (allowance b : ℝ) * forcingSize L := by
  let u := (5+2*(b-3)) * degreeCap b
  let v := degreeCap b * ((b-3)*(b-3+1))
  have w (t) : highCost b t = u*t + v := by
    unfold u v highCost; ring
  unfold allowance
  rw [w,w]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) u),
    mul_le_mul_of_nonneg_left (forcingSize_ge_one L) (Nat.cast_nonneg (α:=ℝ) v)]

theorem strict_graph (hb : 3 ≤ b) (hp : 0 < L) :
    ∃ (U : Type) (_ : Fintype U) (K : SimpleGraph U),
      K.Connected ∧ DegLE K (degreeCap b) ∧ StrictAt b L K ∧
      (Fintype.card U : ℝ) ≤ (allowance b : ℝ) * forcingSize L := by
  obtain ⟨V,i,d,G,x,y,p,w⟩ := range_forcing 1 1 L (by decide) le_rfl
  let H := G ⊔ edge x y
  have u : H.Connected := p.connected.mono le_sup_left
  have v (a) : TriangleAt H a := by
    obtain ⟨f,g,r,s,t⟩ := p.triangles a
    exact ⟨f,g,.inl r,.inl s,.inl t⟩
  obtain ⟨U,j,e,K,r,h⟩ := raise_base H b hb u v p.joined
  let _ : Nonempty V := u.nonempty
  refine ⟨U,j,K,h.connected,h.degree,(veto p).raise h,?_⟩
  have hn : (Fintype.card V : ℝ) ≤ 189648000 * forcingSize L := by
    linarith [forcingSize_mono (show 1 ≤ L from hp)]
  exact le_trans (by exact_mod_cast h.size : (Fintype.card U : ℝ) ≤ highCost b (Fintype.card V))
    (budget _ _ _ hn)

theorem periodic_graph (hb : 3 ≤ b) (hp : 0 < q) :
    ∃ (U : Type) (_ : Fintype U) (K : SimpleGraph U),
      K.Connected ∧ DegLE K (degreeCap b) ∧
      (∀ i, 0 < i → LeastFold K i (if q ∣ i then b*i else b*i+1)) ∧
      (Fintype.card U : ℝ) ≤ (allowance b : ℝ) * forcingSize q := by
  obtain ⟨V,i,d,G,u,v,_,j,_,k,w⟩ := sharp_folds q hp
  obtain ⟨U,j,e,K,r,h⟩ := raise_base G b hb u v j
  let _ : Nonempty V := u.nonempty
  exact ⟨U,j,K,h.connected,h.degree,fun s hs => h.folds hs (k s),
    le_trans (by exact_mod_cast h.size : (Fintype.card U : ℝ) ≤ highCost b (Fintype.card V))
      (budget _ _ _ w)⟩

end FracDenom.Doubling
