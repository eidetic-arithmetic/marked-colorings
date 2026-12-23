/-
The exact two-mark spectrum and the logarithmic cost at fixed width.
-/
import FracDenom.AmplifierPrice
import FracDenom.Treewidth
import FracDenom.SharpLower

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
open PlanarEmbed Theta
variable {w D : ℕ}
open Rings (roundUp rounded)
variable {s d z m : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]

variable [Fintype V] [DecidableEq V]

structure Model (G : SimpleGraph V) (a b : V) (q w D : ℕ) : Prop where
  frame : Frame G a b w D
  rows : Rows G a b q
  openTwo : TwoConnected G
  closedTwo : TwoConnected (G ⊔ edge a b)
  maxDegree : DegLE (G ⊔ edge a b) D
  pathwidth : PathwidthLE (G ⊔ edge a b) (w+1)
  count : ∀ s m z, pairCount G a b s m z ↔ z ≤ s ∧ 3*s + roundUp 1 q (s-z) ≤ m
  named : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (s : ℕ) (A B : State Ω s),
    PairSets G a b s A.val B.val ↔ 3*s + roundUp 1 q (dist A B) ≤ Fintype.card Ω
  normal : fracChromaticNumber G = 3
  raised : fracChromaticNumber (G ⊔ edge a b) = 3+1/(q : ℝ)
  price : ∀ s, foldPrice G s = 3*s ∧ foldPrice (G ⊔ edge a b) s = 3*s+roundUp 1 q s

theorem model (h : Frame G a b w D) (r : Rows G a b q) (hq : 0 < q) (hD : 3 ≤ D) :
    Model G a b q w D := by
  obtain ⟨c,c',d⟩ := h.close hD
  obtain ⟨u,v,p⟩ := r.values h.triangle hq h.ne
  exact ⟨h,r,c,c',d,h.path.path,fun _ _ _ => r.price h.triangle hq,
    fun _ _ _ _ => r.prescribed h.triangle hq,u,v,p⟩

def Realized (w D q N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (a b : V),
    Fintype.card V ≤ N ∧ Model G a b q w D

theorem Fits.model {N : ℕ} (p : Fits w D q N) (hq : 0 < q) (hD : 3 ≤ D) :
    Realized w D q N := by
  classical
  obtain ⟨V,i,G,a,b,l,h,u⟩ := p
  exact ⟨V,i,inferInstance,G,a,b,l,Amplifier.model h u hq hD⟩

theorem synthesis (hq : 0 < q) :
    Realized 3 5 q (4+14*Nat.log 2 q) ∧ Realized 4 4 q (4+21*Nat.log 2 q) :=
  ⟨(narrow hq).model hq (by decide),(sparse hq).model hq (by decide)⟩

theorem cost (hq : 0 < q) (h : fracChromaticNumber G = 3+1/(q:ℝ))
    (e : TreewidthLE G w) :
    Real.log q ≤ treewidthConstant w * Fintype.card V := by
  have hq' : 0 < (q:ℝ) := by positivity
  apply (Real.log_le_iff_le_exp hq').mpr
  apply treewidth_bound e (p := 3*(q:ℤ)+1) hq
  · exact ⟨1,-3,by ring⟩
  rw [h]
  push_cast
  field_simp

theorem width_min (hq : 0 < q) (h : fracChromaticNumber G = 3+1/(q:ℝ)) :
    ¬ TreewidthLE G 2 := by
  intro t
  have g : HasFold G 1 3 := by
    apply (Two.unmarked (s := 1) (δ := 1) t).mpr
    intro x p m hm
    have := p.length_ne_one
    omega
  have l := g.ratio (by decide)
  rw [h] at l
  norm_num at l
  exact hq.ne' l

theorem degree_min (hq : 1 < q) (h : fracChromaticNumber G = 3+1/(q:ℝ)) :
    ¬ DegLE G 3 := by
  have hu : 1 < (q:ℝ) := by exact_mod_cast hq
  intro e
  have l := Sharp.rise3_needs_degree G e (by rw [h]; exact lt_add_of_pos_right _ (by positivity))
  rw [h] at l
  have : 1/(q:ℝ) < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using hu)
  linarith

end FracDenom.Amplifier
