/-
Every decreasing diagram in the band occurs on one matching, at every large order and with logarithmic girth.
-/
import FracDenom.ClockSignature

open Finset SimpleGraph
namespace FracDenom.OddPal
open Swing Interpolation Rings

variable {h a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
variable {k : ℕ} {V J : Type} [Fintype V] {G : SimpleGraph V} {e : J → V × V}
    {U : Finset J → Set ℕ}
open Diagram

def Sparse (h p k : ℕ) (U : Finset J → Set ℕ) :=
  ∃ d C B : ℕ, 0 < C ∧ 2 ≤ B ∧ ∀ N ≥ C,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (e : J → V × V),
      Fintype.card V = N ∧ G.Connected ∧ Optional G e ∧
      (∀ i j, i ≠ j → Girth.Far G (Nat.log B (N/C)+2) (endpoint e i) (endpoint e j)) ∧
      (∀ A, DegLE (Diagram.select G e A) d ∧
        (Nat.log B (N/C)+2:ℕ) ≤ (Diagram.select G e A).egirth) ∧ Displays G e h p k U

theorem Sparse.necessary (hp : 3 ≤ h) (d : Ratio p k) (hv : period h*k < h*p)
    (w : Sparse h p k U) : Selected h p k U := by
  obtain ⟨_,C,_,_,_,u⟩ := w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hw⟩ := u C le_rfl
  exact hw.necessary hp d hv

variable [Fintype J]

theorem matching (hp : 3 ≤ h) (d : Ratio p k) (hv : period h*k < h*p) :
    Sparse h p k U ↔ Selected h p k U := by
  classical
  refine ⟨Sparse.necessary hp d hv,fun hu => ?_⟩
  let b (s : ℕ) (A : Finset J) := s ∉ U A
  have hb : ∀ s ∈ band h p k, Monotone (b s) :=
    fun _ _ _ _ he hn hs => hn (hu.1 he hs)
  obtain ⟨d',C,B,hc,hB,u⟩ :=
    (free hp d hv Empty J (accepts _ b)).mpr ((accepts_iff ..).mpr hb)
  refine ⟨d'+1,C,B,hc,hB,fun N hN => ?_⟩
  obtain ⟨V,i,G,a,hV,ha⟩ := u N hN
  refine ⟨V,i,inferInstance,G,keys a,hV,ha.base.connected,ha.optional,?_,
    fun A => ⟨(ha.geometry A).degree,(ha.geometry A).girth⟩,display hp d hv hu ha.report⟩
  have he : endpoint (keys a) = a ∘ Sum.inr := by
    funext z
    rcases z with ⟨j,_|_⟩ <;> rfl
  rw [he]
  exact (ha.base.thin Sum.inr_injective).far

theorem largest (hp : 3 ≤ h) (hu : Antitone U) (ho : ∀ s ∈ U ∅, ∃ a ≤ r, s = fold h a) :
    Sparse h (size h r) (fold h r) U := by
  refine (matching hp (valid hp r) (high hp r)).mpr ⟨hu,fun A s hs => ?_⟩
  exact (on_band hp (valid hp r) (high hp r) s).mp ((low hp r).mpr (ho s (hu (empty_subset A) hs)))

end FracDenom.OddPal
