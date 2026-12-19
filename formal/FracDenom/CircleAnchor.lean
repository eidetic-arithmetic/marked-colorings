/-
The law at the Y anchor has a prescribed dilution. The surplus mass
always occurs at the all-false pattern. All output probabilities and
their simultaneous moments therefore have the same factor 1/k.
-/
import FracDenom.CircleLaw
import FracDenom.Law
import FracDenom.NoSlack

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V W I : Type} {p k : ℕ} [NeZero p]
    [Fintype W] [DecidableEq W] {H : SimpleGraph W}

def column (a : V) (b : I → V) (φ : (I → Bool) → ℝ) (z : Pattern V) :=
  φ (fun i => z (b i,a))

lemma column_value (f : FracColoring H) (x y : V → W) (a : V) (b : I → V)
    (ht : f.TightAt (y a)) (r : ℕ) (φ : (I → Bool) → ℝ) :
    readout (test x y r) f.w (column a b φ) =
    r * (anchorLaw f (y a) (x ∘ b) φ - φ (fun _ => false)) := by
  have h (J : Finset W) :
      test x y r (column a b φ) J = r * (observe (y a) (x ∘ b) φ J -
        if y a ∈ J then φ (fun _ => false) else 0) := by
    by_cases he : y a ∈ J <;> simp [test,column,observe,pattern,he,Function.comp_def]
    exact Or.inl rfl
  have he : (∑ J, f.w J * (if y a ∈ J then φ (fun _ => false) else 0)) = φ (fun _ => false) := by
    simp only [mul_ite,mul_zero,← Finset.sum_filter,← Finset.sum_mul,
      show _ = (1:ℝ) from ht,one_mul]
  simp only [readout,h,mul_left_comm _ (r:ℝ),mul_sub,← Finset.mul_sum,
    sum_sub_distrib,he,anchorLaw]

variable [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    {f : FracColoring F} {g : FracColoring (graph p k F)}

def Dilutes (k : ℕ) (μ ν : ((I → Bool) → ℝ) → ℝ) :=
  ∀ φ, (k:ℝ) * ν φ = μ φ + ((k:ℝ)-1)*φ (fun _ => false)

theorem dilute (a : V) (b : I → V) (hf : f.TightAt a) (hg : g.TightAt (Y p a))
    (he : readout (test id id 1) f.w = readout (test (X p k) (Y p) k) g.w) :
    Dilutes k (anchorLaw f a b) (anchorLaw g (Y p a) (X p k ∘ b)) := by
  intro φ
  have hx := congrFun he (column a b φ)
  rw [column_value f id id a b hf,column_value g _ _ a b hg,
    id_eq,show id ∘ b = b from rfl,Nat.cast_one,one_mul] at hx
  linarith

theorem Dilutes.event (a : V) (b : I → V)
    (he : Dilutes k (anchorLaw f a b) (anchorLaw g (Y p a) (X p k ∘ b))) (i : I) :
    (k:ℝ) * eventMass g.w {Y p a} {X p k (b i)} = eventMass f.w {a} {b i} := by
  have hu := he (fun z => if z i then 1 else 0)
  rw [anchor_indicator,anchor_indicator] at hu
  simpa using hu

variable (h : Ratio p k)
include h

theorem anchor_iff (hc : F.Connected) (a : V) (b : I → V)
    (ν : ((I → Bool) → ℝ) → ℝ) :
    (∃ g : FracColoring (graph p k F), g.weight = (p:ℝ)/k ∧
      anchorLaw g (Y p a) (X p k ∘ b) = ν) ↔
    ∃ f : FracColoring F, f.weight = 3 ∧ (∀ v, f.TightAt v) ∧
      Dilutes k (anchorLaw f a b) ν := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨f,hf,ht,he⟩ := real_restrict h hc g hg
    exact ⟨f,hf,ht,dilute a b (ht a) (tight_all h g hg _) he.symm⟩
  · rintro ⟨f,hf,ht,hd⟩
    obtain ⟨g,hg,ht',he⟩ := real_lift h f hf ht
    have he' := dilute a b (ht a) (ht' _) he
    exact ⟨g,hg,funext fun φ => mul_left_cancel₀ (by exact_mod_cast h.den.ne' : (k:ℝ) ≠ 0)
      ((he' φ).trans (hd φ).symm)⟩

end FracDenom.Rings
