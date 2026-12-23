/-
Concrete finite tests for prescribed sets at marked vertices and
for arbitrary additive statistics of the classes.
-/
import FracDenom.PaletteAtoms
import FracDenom.MarkedImages

open Finset SimpleGraph

namespace FracDenom
variable {V W I Ω M : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {H : SimpleGraph W} {a : I → V} {b : I → W} {P : ℕ → ℕ → Prop} {s : ℕ}

def PaletteTest.marks (a : I → V) (b : I → W) : PaletteTest V W ℕ :=
  ⟨fun X Y => ∀ i, a i ∈ X ↔ b i ∈ Y,fun _ _ => 0,⊤⟩

omit [Fintype V] [DecidableEq V] in
lemma PaletteTest.marks_iff [Fintype Ω] :
    LiftAt G a H b Ω s ↔ ∀ f : Fold G Ω s, (marks a b).passes H f := by
  constructor
  · intro h f
    obtain ⟨g,hg⟩ := h f
    refine ⟨g,fun o i => ?_,by simp [marks]⟩
    exact Finset.ext_iff.mp (hg i) o
  · intro h f
    obtain ⟨g,hg,-⟩ := h f
    exact ⟨g,fun i => Finset.ext fun o => hg o i⟩

/-- All named marked sets transfer iff they do on small palettes. -/
theorem lift_test (x : V) (hP : HereditarySize G P) :
    (∀ (Ω : Type) [Fintype Ω] (s), P s (Fintype.card Ω) → LiftAt G a H b Ω s) ↔
    ∀ n ≤ atomBound (Fintype.card V), ∀ s ≤ n, P s n → LiftAt G a H b (Fin n) s := by
  constructor
  · intro h n _ s _ hp
    exact h _ _ (by simpa)
  · intro h Ω _ s hp
    rw [PaletteTest.marks_iff]
    intro f
    apply (PaletteTest.finite_test H (PaletteTest.marks a b) (fun _ => True) hP x).mpr
      _ Ω s f hp (fun _ => trivial)
    intro k hk t ht g hq _
    exact PaletteTest.marks_iff.mp (h _ hk _ ht hq) g

theorem lift_all (x : V) :
    (∀ (Ω : Type) [Fintype Ω] (s), LiftAt G a H b Ω s) ↔
    ∀ n ≤ atomBound (Fintype.card V), ∀ s ≤ n, LiftAt G a H b (Fin n) s := by
  simpa using (lift_test (a := a) (b := b) (H := H) x
    (P := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (G := G))

theorem lift_excess (x : V) {p q : ℕ} (hχ : fracChromaticNumber G = (p : ℝ) / q)
    (hq : 0 < q) (d : ℕ) :
    (∀ (Ω : Type) [Fintype Ω] (s), q*Fintype.card Ω ≤ p*s+d → LiftAt G a H b Ω s) ↔
    ∀ n ≤ atomBound (Fintype.card V), ∀ s ≤ n, q*n ≤ p*s+d → LiftAt G a H b (Fin n) s :=
  lift_test x (excess_hereditary hχ hq d)

variable [AddCommGroup M]

def PaletteTest.totals (u : Set V → M) (v : Set W → M) : PaletteTest V W M :=
  ⟨fun _ _ => True,fun X Y => u X - v Y,⊥⟩

omit [Fintype V] [DecidableEq V] in
lemma PaletteTest.totals_iff [Fintype Ω] {u : Set V → M} {v : Set W → M} (f : Fold G Ω s) :
    (totals u v).passes H f ↔
      ∃ g : Fold H Ω s, ∑ o, u (f.supportAt o) = ∑ o, v (g.supportAt o) := by
  simp only [passes,totals,implies_true,true_and,sum_sub_distrib,AddSubmonoid.mem_bot,sub_eq_zero]

theorem totals_test (x : V) (H : SimpleGraph W) (u : Set V → M) (v : Set W → M)
    (hP : HereditarySize G P) :
    (∀ (Ω : Type) [Fintype Ω] (s) (f : Fold G Ω s), P s (Fintype.card Ω) →
      ∃ g : Fold H Ω s, ∑ o, u (f.supportAt o) = ∑ o, v (g.supportAt o)) ↔
    ∀ n ≤ atomBound (Fintype.card V), ∀ s ≤ n, ∀ f : Fold G (Fin n) s, P s n →
      ∃ g : Fold H (Fin n) s, ∑ o, u (f.supportAt o) = ∑ o, v (g.supportAt o) := by
  simpa only [PaletteTest.totals_iff,implies_true,true_implies] using
    PaletteTest.finite_test H (PaletteTest.totals u v) (fun _ => True) hP x

end FracDenom
