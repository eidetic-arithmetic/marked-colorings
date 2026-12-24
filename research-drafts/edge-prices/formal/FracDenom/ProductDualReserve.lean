/-
How much of a product color class survives a prescribed independent set of compatible rows.
-/
import FracDenom.ProductDualCharge
import FracDenom.AppendTriangle

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable {S T : V × W → Prop} {U : V → Prop} {z : W → ℝ}

variable [Fintype V] [Fintype W]

variable [DecidableEq V] [DecidableEq W]


def Compatible (G : SimpleGraph V) (U : V → Prop) (S : V × W → Prop) :=
  ∀ ⦃i u⦄, U i → S u → ¬ G.Adj i u.1

def enlarge (U : V → Prop) (S : V × W → Prop) (u : V × W) := S u ∨ U u.1

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem enlarge_free (i : Free G U) (h : Free (product G H) S) (c : Compatible G U S) :
    Free (product G H) (enlarge U S) := by
  intro u v x y e
  rcases x with x|x <;> rcases y with y|y
  · exact h x y e
  · exact c y x e.1.symm
  · exact c x y e.1
  exact i x y e.1

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
lemma enlarge_solo (i : Free G U) (c : Compatible G U S) (a : V) (b : W) (p : U a) :
    solo G (enlarge U S) (a,b) := by
  refine ⟨Or.inr p,?_⟩
  rintro ⟨j,h,e⟩
  exact h.elim (fun g => c p g e) (fun g => i p g e)

theorem reserve (p : Optimal G w) (q : Optimal H z) (a : fracChromaticNumber H ≤ fracChromaticNumber G)
    (i : Free G U) (h : Free (product G H) S) (c : Compatible G U S) :
    (fracChromaticNumber G - fracChromaticNumber H)*mass w U +
      mass (tensor w z) S ≤ fracChromaticNumber G := by
  have b := tensor_pos p.toWeight q.toWeight
  rcases (sign_value H).eq_or_lt with e|e
  · have v : mass (tensor w z) S ≤ ∑ x, tensor w z x := by
      apply sum_le_sum
      intro u _
      split
      · exact le_rfl
      exact b u
    rw [total,q.value,← e,mul_zero] at v
    rw [← e,sub_zero]
    linarith [mul_le_mul_of_nonneg_left (bound p.toWeight i) (sign_value G)]
  exact (add_le_add le_rfl (mono b (fun _ g => Or.inl g))).trans
    (restricted p q (enlarge_free i h c) a e (enlarge_solo i c))

theorem product_value (a : fracChromaticNumber H ≤ fracChromaticNumber G)
    (g : 0 < fracChromaticNumber G) :
    fracChromaticNumber (product G H) = fracChromaticNumber H := by
  refine le_antisymm (chi_hom ⟨Prod.snd,fun h => h.2⟩) ?_
  obtain ⟨w,p⟩ := exists_weights G
  obtain ⟨z,q⟩ := exists_weights H
  have h (S) (v : Free (product G H) S) : mass (tensor w z) S ≤ fracChromaticNumber G := by
    simpa [mass] using reserve (U := fun _ => False) p q a (by simp [Free]) v
      (by simp [Compatible])
  have u := capacity _ h
  rw [total,p.value,q.value] at u
  apply le_of_mul_le_mul_left _ g
  rwa [mul_comm (fracChromaticNumber G) (fracChromaticNumber (product G H))]

end FracDenom.ProductDual
