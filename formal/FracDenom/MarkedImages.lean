/-
Full joint laws on marked vertices. Restriction or lifting of actual folds
implies the corresponding inclusion for real laws whenever the monitored
source vertices have no excess coverage.
-/
import FracDenom.ImageTest
import FracDenom.NoSlack
import FracDenom.Law

open Finset

namespace FracDenom
variable {V W I Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {b s : ℕ}
    {a : I → V} {d : I → W}

/-- The palette names and all marked memberships are preserved. -/
def LiftAt (G : SimpleGraph V) (a : I → V) (H : SimpleGraph W) (d : I → W)
    (Ω : Type) (s : ℕ) : Prop :=
  ∀ f : Fold G Ω s, ∃ g : Fold H Ω s, ∀ i, f.colors (a i) = g.colors (d i)

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

noncomputable def symbolTest (a : I → V) (k : (I → Bool) → ℝ) (A : Finset V) :=
  k (bits a A)

noncomputable def fullLaw (f : FracColoring G) (a : I → V) := readout (symbolTest a) f.w

lemma fullLaw_anchor {f : FracColoring G} {g : FracColoring H}
    (h : fullLaw f a = fullLaw g d) (i : I) {J : Type} (r : J → I) :
    anchorLaw f (a i) (a ∘ r) = anchorLaw g (d i) (d ∘ r) := by
  funext k
  have he := congrFun h (fun z => if z i then k (z ∘ r) else 0)
  simpa only [fullLaw,readout,symbolTest,anchorLaw,observe,bits,Function.comp_def,
    decide_eq_true_eq] using! he

lemma fullLaw_pair {f : FracColoring G} {g : FracColoring H}
    (h : fullLaw f a = fullLaw g d) (i j : I) :
    eventMass f.w {a i} {a j} = eventMass g.w {d i} {d j} := by
  have he := congrFun (fullLaw_anchor h i (fun _ : Unit => j)) (fun z => if z () then 1 else 0)
  rw [anchor_indicator, anchor_indicator] at he
  exact he

theorem LiftAt.integral (l : IntColoring G b s) (hs : 0 < s)
    (ht : ∀ i, l.TightAt (a i)) (h : LiftAt G a H d (Fin (b*s)) s) :
    ∃ m : IntColoring H b s, fullLaw (l.toFrac hs) a = fullLaw (m.toFrac hs) d := by
  obtain ⟨J,C,hJ,hc,hd,he,hm⟩ := l.list
  obtain ⟨f,hf⟩ := Fold.trim C hc hd
  obtain ⟨g,hg⟩ := h f
  let m := g.toInt (b := b) (Fintype.card_fin _)
  have hm' : hist g.cls univ = m.w := rfl
  have eq (u : Fin (b*s)) : bits a (J u) = bits d (g.cls u) := by
    funext i
    have hu := hf _ ((he _).mpr (ht i))
    simp only [bits,← hm u (a i),← hu,hg,Fold.mem_cls]
  refine ⟨m,?_⟩
  funext k
  unfold fullLaw
  apply mul_left_cancel₀ (by positivity : (s : ℝ) ≠ 0)
  rw [← readout_int _ l hs,← readout_int _ m hs]
  have aux {T : Type} [Fintype T] [DecidableEq T] (j : Fin (b*s) → Finset T)
      (c : I → T) :
      readout (symbolTest c) (fun A => (hist j univ A : ℝ)) k = ∑ u, k (bits c (j u)) := by
    unfold readout symbolTest
    simpa only [mul_comm] using hist_sum j univ (fun A => k (bits c A))
  rw [← hJ,← hm',aux,aux]
  exact sum_congr rfl fun u _ => congrArg k (eq u)

/-- It suffices to check the finitely many bounded source scales.
The second alternative allows vertices that are tight only on a face. -/
theorem lift_real (f : FracColoring G) (hf : f.weight = (b+1:ℕ))
    (ht : ∀ i, NoSlack G (b+1) (a i) ∨ f.TightAt (a i))
    (h : ∀ s, 0 < s → s ≤ testBound (Fintype.card V) (b+1) →
      LiftAt G a H d (Fin ((b+1)*s)) s) :
    ∃ g : FracColoring H, g.weight = (b+1:ℕ) ∧ fullLaw f a = fullLaw g d := by
  refine answer_of_integral f hf (symbolTest a) (symbolTest d) ?_
  intro s hs hb l _ e
  have hx (i) := (ht i).elim (fun h => h.integral hs l) (e _)
  obtain ⟨m,hm⟩ := (h _ hs hb).integral l hs hx
  exact ⟨m.toFrac hs,m.toFrac_weight hs,hm⟩

end FracDenom
