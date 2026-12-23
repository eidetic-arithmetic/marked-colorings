/-
Simulation at one chosen budget strictly above twice the fold.
For the empty table the scalar increment itself suffices.
-/
import FracDenom.LowEquality

open SimpleGraph Finset
namespace FracDenom.Low
open Interpolation Swing

variable {f : ℕ → ℕ} {k t : ℕ} {I V : Type} [Fintype I]

theorem Scale.free (h : Scale f k) (I : Type) [Fintype I] (t : ℕ) :
    Viable f t (fun _ : I → Palette (f t) t => True) := by
  obtain ⟨D,A,B,u⟩ := seed h I
  refine ⟨D,A,B,fun g => ?_⟩
  obtain ⟨V,i,G,a,hg,hv,hf,j⟩ := u g
  exact ⟨V,i,G,a,hg,hv,hf,fun X => iff_true_intro (j _ _ le_rfl X),
    fun _ _ hs _ => j _ _ hs⟩

theorem Input.simulate (h : Input f k t) [Fintype V] (G : SimpleGraph V) (a : I → V) :
    Viable f t (fun X => Supports G a X) := by
  have hx := (h.free (I ⊕ V) t).system h.disjoint (inside I G)
    (by rintro (_|_) e; exact e.elim; exact e.ne rfl)
  obtain ⟨d,A,B,u⟩ := hx.system h.equality (copies a) (by rintro (_|_) e <;> exact e.elim)
  refine ⟨d,A,B,fun g => ?_⟩
  have he : BuiltAt f t g d (A*B^g) (fun X =>
    (True ∧ ∀ i j, inside I G i j → separate (X i) (X j)) ∧
      ∀ i j, copies a i j → X i = X j) := u g
  change BuiltAt f t g d (A*B^g) (fun X => Supports G a X)
  convert he.project (fun s => by have := h.room s; omega)
    (Sum.inl_injective (α := I) (β := V)) using 1
  exact funext fun X => propext (trace G a X).symm

theorem Input.empty (h : Input f k t) :
    Viable f t (fun _ : I → Palette (f t) t => False) := by
  obtain ⟨d,A,B,u⟩ := seed (h.larger h.raised (fun _ => Nat.le_add_right ..)) I
  refine ⟨d,A,B,fun g => ?_⟩
  obtain ⟨V,i,G,a,hg,hv,hf,j⟩ := u g
  refine ⟨V,i,G,a,hg,hv,fun _ _ hh => (Nat.le_add_right ..).trans (hf hh),?_,?_⟩
  · intro X
    apply iff_false_intro
    exact fun e => by simpa [bump] using hf e.has
  intro s n hn he
  exact j s n (by unfold bump;split <;> omega)

theorem Input.any (h : Input f k t) (R : (I → Palette (f t) t) → Prop) (hi : Invariant R) :
    Viable f t R := by
  classical
  cases isEmpty_or_nonempty {X // R X} with
  | inl he =>
    convert (h.empty (I := I)) using 1
    exact funext fun X => eq_false (fun hh => isEmptyElim (⟨X,hh⟩ : {X // R X}))
  | inr he =>
    convert h.simulate (power {X // R X} _ _ h.pos_fold) (rows R) using 1
    exact funext fun X => propext (by_rows hi h.pos_fold (h.strict h.pos_fold) X).symm

end FracDenom.Low
