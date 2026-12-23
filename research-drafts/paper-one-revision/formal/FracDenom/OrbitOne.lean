/-
A single short output reading forces all the output letters onto one input factor.
-/
import FracDenom.OrbitReading

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {b : ℕ}
variable {F : Fold (graph p D) Ω (fold p b)}


theorem single_reading (hn : Fintype.card Ω = size p b) (c : Ω → Option I)
    (f : ∀ o, Letter p D (c o))
    (v : ∀ o y X, o ∈ F.colors (y,X) ↔ marked y X (c o) (f o))
    (t : ∀ k, Letter p D k) :
    ∃ u, ∀ o, f o = t (c o) ↔ o = u := by
  classical
  let R : Series p D := fun k => panel (Equiv.swap 0 (t (some k))) 0
  obtain ⟨C,hc,ht⟩ := occasional (p := p) (t none)
  obtain ⟨u,hu⟩ := count p.rank F hn hc (R := R) (fun _ => proper_panel p.rank _ _)
  have key (k : Option I) (w : Letter p D k) (E : Site p → Prop) [DecidablePred E]
      (he : ∀ i, E i ↔ marked (C i) (row R i) k w) :
      (univ.filter E).card = p.h-1 ↔ w = t k := by
    cases k with
    | none =>
      change Color p at w
      refine Iff.trans ?_ (ht w)
      apply iff_of_eq
      congr 2
      ext i
      rw [mem_filter,mem_filter]
      exact and_congr_right fun _ => he i
    | some l =>
      change Name p (D l) at w
      refine Iff.trans ?_ (aligned p.rank (t (some l)) w)
      unfold uses
      apply iff_of_eq
      congr 2
      ext i
      rw [mem_filter,mem_filter]
      exact and_congr_right fun _ => he i
  refine ⟨u,fun o => ?_⟩
  rw [← rare_rule p.rank hu]
  exact (key _ _ (fun i => o ∈ F.colors (C i,row R i)) (fun i => v o _ _)).symm

theorem one_factor (hn : Fintype.card Ω = size p b) (c : Ω → Option I)
    (f : ∀ o, Letter p D (c o))
    (v : ∀ o y X, o ∈ F.colors (y,X) ↔ marked y X (c o) (f o))
    (z w : Ω) : c z = c w := by
  classical
  by_contra hv
  let t : ∀ k, Letter p D k :=
    Function.update (Function.update (defaultLetter p D) (c w) (f w)) (c z) (f z)
  obtain ⟨u,hu⟩ := single_reading hn c f v t
  have ev : z = u := (hu z).mp (by simp [t])
  have ew : w = u := (hu w).mp (by simp [t,Ne.symm hv])
  exact hv (congrArg c (ev.trans ew.symm))

theorem rename (hn : Fintype.card Ω = size p b) (k : Option I) (g : Ω → Letter p D k)
    (v : ∀ o y X, o ∈ F.colors (y,X) ↔ marked y X k (g o)) : Function.Bijective g := by
  classical
  have key (x : Letter p D k) : ∃ u, ∀ o, g o = x ↔ o = u := by
    simpa using single_reading hn (fun _ => k) g v (Function.update (defaultLetter p D) k x)
  constructor
  · intro z w e
    obtain ⟨u,hu⟩ := key (g w)
    exact ((hu _).mp e).trans ((hu _).mp rfl).symm
  intro y
  obtain ⟨u,hu⟩ := key y
  exact ⟨u,(hu _).mpr rfl⟩

end FracDenom.Orbit
