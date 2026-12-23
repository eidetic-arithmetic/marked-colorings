/-
Retain arbitrary excess coverage in passing from symbol assignments
to real joint laws. Only the specified source coordinates must be tight.
-/
import FracDenom.DistantLaw
import FracDenom.Words

open Finset SimpleGraph
namespace FracDenom.Canopy

variable {V W I Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : I → V} {d : I → W} {p k s n : ℕ} {P : V → Prop}

structure Loose (G : SimpleGraph V) (Ω : Type) (s : ℕ) where
  sets : V → Finset Ω
  size : ∀ v, s ≤ (sets v).card
  apart : ∀ ⦃v w⦄, G.Adj v w → Disjoint (sets v) (sets w)

def Carry (G : SimpleGraph V) (P : V → Prop) (a : I → V) (H : SimpleGraph W) (d : I → W)
    (Ω : Type) (s : ℕ) :=
  ∀ f : Loose G Ω s, (∀ v, P v → (f.sets v).card = s) →
    ∃ u : Loose H Ω s, ∀ i, f.sets (a i) = u.sets (d i)

theorem keep {a : W → V} [DecidableEq Ω] (h : LiftAt G a H id Ω s) (hs : 0 < s) (f : Loose G Ω s) :
    ∀ ⦃v w⦄, H.Adj v w → Disjoint (f.sets (a v)) (f.sets (a w)) := by
  intro v w e
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨g,hg⟩ := Fold.trim_keep f.sets f.size f.apart {i} (by simpa)
  obtain ⟨u,hu⟩ := h g
  have his (v) : i ∈ u.colors v ↔ i ∈ f.sets (a v) := by
    rw [← show g.colors (a v) = u.colors v from hu v,hg i (mem_singleton_self _)]
  exact Finset.disjoint_left.mp (u.separate e) ((his _).mpr hi) ((his _).mpr hj)

variable [Fintype V] [DecidableEq V]

def Loose.cls [DecidableEq Ω] (f : Loose G Ω s) (o : Ω) :=
  univ.filter (fun x => o ∈ f.sets x)

omit [DecidableEq V] in
@[simp] theorem Loose.mem [DecidableEq Ω] (f : Loose G Ω s) (o : Ω) (v : V) :
    v ∈ f.cls o ↔ o ∈ f.sets v := by simp [cls]

noncomputable def Loose.real (f : Loose G (Fin n) s) (hs : 0 < s) : FracColoring G where
  w J := (hist f.cls univ J:ℝ)/s
  nonneg _ := by positivity
  indep J hi := by
    have hx : hist f.cls univ J = 0 := by
      by_contra h
      obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      apply hi
      rw [← (mem_filter.mp ho).2]
      intro x hx y hy _ e
      exact Finset.disjoint_left.mp (f.apart e) ((f.mem ..).mp hx) ((f.mem ..).mp hy)
    simp [hx]
  cover x := by
    rw [← Finset.sum_div,← Nat.cast_sum,hist_filter,le_div_iff₀ (by positivity),one_mul]
    simpa using f.size x

theorem Loose.weight (f : Loose G (Fin n) s) (hs : 0 < s) :
    (f.real hs).weight = (n:ℝ)/s := by
  change (∑ J, (hist f.cls univ J:ℝ)/s) = _
  rw [← Finset.sum_div,← Nat.cast_sum,hist_total,card_univ,Fintype.card_fin]

theorem sum_law {J : Fin n → Finset V} {f : FracColoring G} (a : I → V) (z : (I → Bool) → ℝ)
    (h : ∀ A, (hist J univ A:ℝ) = s*f.w A) :
    (s:ℝ)*fullLaw f a z = ∑ i, z (bits a (J i)) := by
  unfold fullLaw readout symbolTest
  rw [Finset.mul_sum,← hist_sum J univ (fun A => z (bits a A))]
  exact sum_congr rfl fun A _ => by rw [← mul_assoc,← h,mul_comm]

variable [Fintype W] [DecidableEq W]

theorem real_lift (hk : 0 < k) (f : FracColoring G) (hf : f.weight = (p:ℝ)/k)
    (ht : ∀ v, P v → f.TightAt v)
    (h : ∀ t, 0 < t → t ≤ LPBasis.rayBound (Fintype.card V+1) →
      Carry G P a H d (Fin (p*t)) (k*t)) :
    ∃ u : FracColoring H, u.weight = (p:ℝ)/k ∧ fullLaw f a = fullLaw u d := by
  refine f.induction_at_weight hk hf
    (Answer.mixtures H ((p:ℝ)/k) (symbolTest a) (symbolTest d)) ?_
  intro g hg _ t hp hb hc
  have he : ((k*t:ℕ):ℝ) * g.weight = (p*t:ℕ) := by
    rw [hg.same,hf,Nat.cast_mul,Nat.cast_mul]
    field_simp
  obtain ⟨J,C,hJ,hl,hd,ht',he'⟩ := cleared_list hc he
  obtain ⟨u,hu⟩ := h t hp hb ⟨C,hl,hd⟩ (fun v hv => ht' _ (hg.tight v (ht v hv)))
  have hs := Nat.mul_pos hk hp
  refine ⟨u.real hs,?_,?_⟩
  · rw [Loose.weight]; push_cast; field_simp
  change fullLaw g a = fullLaw (u.real hs) d
  funext z
  apply mul_left_cancel₀ (show ((k*t:ℕ):ℝ) ≠ 0 by positivity)
  rw [sum_law a z hJ,sum_law (J := u.cls) d z (fun _ => (mul_div_cancel₀ _ (by positivity)).symm)]
  refine sum_congr rfl fun i _ => congrArg z (funext fun x => ?_)
  have hx : C (a x) = u.sets (d x) := hu x
  simp only [bits,← he' i (a x),hx,Loose.mem]

end FracDenom.Canopy
