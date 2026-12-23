/-
A product of palettes, possibly of different sizes. Each factor
offers its own named coloring. A circular diagonal is a simultaneous
choice of a circle coloring on every factor.
-/
import FracDenom.ProductBoundary
import FracDenom.CircleCoverage

open SimpleGraph Finset
namespace FracDenom.Palettes
open Rings

structure Layer (p k : ℕ) where
  n : ℕ
  s : ℕ
  pos : 0 < s
  lower : p*s ≤ k*n

abbrev Letter {p k : ℕ} (D : Layer p k) := Fin D.n
abbrev State {p k : ℕ} (D : Layer p k) := {A : Finset (Letter D) // A.card = D.s}

variable {p k t : ℕ} {I : Type} (h : Ratio p k) (P : I → Layer p k)

theorem Layer.room (D : Layer p k) (h : Ratio p k) : 2*D.s < D.n := by
  have e := (Nat.mul_lt_mul_of_pos_right h.room D.pos).trans_le D.lower
  rw [mul_comm 2 k,mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_left e

abbrev Point {p k : ℕ} {I : Type} (P : I → Layer p k) := ∀ i, State (P i)

def Apart (v w : Point P) := ∀ i, Disjoint (v i).val (w i).val

variable [Nonempty I]

def graph : SimpleGraph (Point P) where
  Adj := Apart P
  symm := ⟨fun _ _ e i => (e i).symm⟩
  loopless := ⟨by
    intro v he
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨a,ha⟩ := card_pos.mp ((P i).pos.trans_eq (v i).property.symm)
    exact disjoint_left.mp (he i) ha ha⟩

def read (i : I) : Fold (graph P) (Letter (P i)) (P i).s :=
  ⟨fun v => (v i).val,fun v => (v i).property,fun _ _ e => e i⟩

variable [NeZero p]
abbrev Chart {p k : ℕ} [NeZero p] {I : Type} (P : I → Layer p k) :=
  ∀ i, Fold (circle p k) (Letter (P i)) (P i).s

variable {P}

def diagonal (r : Chart P) : circle p k →g graph P :=
  ⟨fun a i => ⟨(r i).colors a,(r i).size a⟩,fun e i => (r i).separate e⟩

include h

theorem through (v : Point P) : ∃ r : Chart P, diagonal r 0 = v := by
  have one (i) : ∃ f : Fold (circle p k) (Letter (P i)) (P i).s,
      f.colors 0 = (v i).val := by
    have hn := (rounded h.den).mpr (P i).lower
    exact ((circle_fold h _).pad hn).prescribe (Fintype.card_fin _) 0 (v i).property
  choose r hr using one
  exact ⟨r,funext fun i => Subtype.ext (hr i)⟩

theorem double {v w : Point P} (e : Apart P v w) :
    ∃ r : Chart P, diagonal r 0 = v ∧ diagonal r ↑k = w := by
  have one (i) : PairSets (circle p k) 0 ↑k (P i).s (v i).val (w i).val :=
    paired h (by rw [Fintype.card_fin]; exact (P i).lower) (v i).property (w i).property (e i)
  unfold PairSets at one
  choose r hr hs using one
  exact ⟨r,funext fun i => Subtype.ext (hr i),funext fun i => Subtype.ext (hs i)⟩

variable (P)

theorem covered : Rings.Covered p k (graph P) := by
  intro v
  obtain ⟨r,hr⟩ := through h v
  exact ⟨diagonal r,0,hr⟩

theorem tight [Fintype I] [DecidableEq I] (f : FracColoring (graph P))
    (hf : f.weight = (p:ℝ)/k) (v : Point P) : f.TightAt v := by
  obtain ⟨r,i,rfl⟩ := covered h P v
  exact tight_image h r f hf i

end FracDenom.Palettes
