/-
Converting the separating form into a certificate on the vertices.
-/
import FracDenom.ProductDualSupport

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable [Fintype V] [DecidableEq V]

variable {f : StrongDual ℝ (V → ℝ)} {x : V → ℝ} {u : Finset V → ℝ}


def mark (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0

variable {A : Finset V}

theorem Separator.one_set (h : Separator G r f) (i : G.IsIndepSet (A : Set V))
    {t : ℝ} (l : 0 ≤ t) (b : t < r) : t*f (mark A) ≤ f 1 := by
  let u (I : Finset V) := if A = I then t else 0
  have p : Cheap G r u := by
    refine ⟨fun I => by by_cases g : A = I <;> simp [u,g,l],?_,by simpa [u] using b⟩
    intro I q
    simp [u,show A ≠ I from fun e => q (e ▸ i)]
  rw [← smul_eq_mul,← map_smul]
  refine h.weak p ?_
  intro v
  simp [cov,u,mark,smul_eq_mul]

theorem Separator.unit (h : Separator G r f) (i : G.IsIndepSet (A : Set V)) :
    r*f (mark A) ≤ f 1 := by
  by_contra! b
  have q : 0 < f (mark A) := pos_of_mul_pos_right (h.positive.trans b) h.pos.le
  obtain ⟨t,p,e⟩ := exists_between ((div_lt_iff₀ q).mpr b)
  have v := h.one_set i ((div_pos h.positive q).trans p).le e
  exact v.not_gt ((div_lt_iff₀ q).mp p)

noncomputable def prices (r : ℝ) (f : StrongDual ℝ (V → ℝ)) (v : V) :=
  r*f (mark {v})/f 1

omit [Fintype V] in
lemma prices_sum (r : ℝ) (f : StrongDual ℝ (V → ℝ)) (A : Finset V) :
    ∑ v ∈ A, prices r f v = r*f (mark A)/f 1 := by
  have e : ∑ v ∈ A, mark {v} = mark A := by
    ext i
    simp [mark]
  unfold prices
  rw [← sum_div,← mul_sum,← map_sum,e]

lemma Separator.total (h : Separator G r f) : ∑ v, prices r f v = r := by
  have e : mark (univ : Finset V) = 1 := by ext; simp [mark]
  rw [prices_sum,e,mul_div_cancel_right₀ _ h.positive.ne']

end FracDenom.ProductDual
