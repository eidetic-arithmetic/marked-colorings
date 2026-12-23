/-
All and only the antitone diagrams on the admissible interval
appear at a matching, even with bounded degree and logarithmic girth.
-/
import FracDenom.PentagonSignature

open Finset SimpleGraph
namespace FracDenom.Pentagon
open Swing Interpolation Rings

variable {a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
variable {k : ℕ} {V J : Type} [Fintype V] {G : SimpleGraph V} {e : J → V × V}
    {U : Finset J → Set ℕ}
open Diagram

def Sparse (p k : ℕ) (U : Finset J → Set ℕ) :=
  ∃ d C B : ℕ, 0 < C ∧ 2 ≤ B ∧ ∀ N ≥ C,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (e : J → V × V),
      Fintype.card V = N ∧ G.Connected ∧ Optional G e ∧
      (∀ i j, i ≠ j → Girth.Far G (Nat.log B (N/C)+2) (endpoint e i) (endpoint e j)) ∧
      (∀ A, DegLE (Diagram.select G e A) d ∧
        (Nat.log B (N/C)+2:ℕ) ≤ (Diagram.select G e A).egirth) ∧ Displays G e p k U

theorem Sparse.necessary (d : Ratio p k) (h : 5*k < 2*p) (w : Sparse p k U) :
    Selected p k U := by
  obtain ⟨_,C,_,_,_,u⟩ := w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hw⟩ := u C le_rfl
  exact hw.necessary d h

variable [Fintype J]

theorem matching (d : Ratio p k) (h : 5*k < 2*p) : Sparse p k U ↔ Selected p k U := by
  classical
  refine ⟨Sparse.necessary d h,fun hu => ?_⟩
  let b (s : ℕ) (A : Finset J) := s ∉ U A
  have hb : ∀ s ∈ band p k, Monotone (b s) :=
    fun _ _ _ _ he hn hs => hn (hu.1 he hs)
  obtain ⟨d',C,B,hc,hB,u⟩ :=
    (free d h Empty J (accepts _ b)).mpr ((accepts_iff ..).mpr hb)
  refine ⟨d'+1,C,B,hc,hB,fun N hN => ?_⟩
  obtain ⟨V,i,G,a,hV,ha⟩ := u N hN
  refine ⟨V,i,inferInstance,G,keys a,hV,ha.base.connected,ha.optional,?_,
    fun A => ⟨(ha.geometry A).degree,(ha.geometry A).girth⟩,display d h hu ha.report⟩
  have he : endpoint (keys a) = a ∘ Sum.inr := by
    funext z
    rcases z with ⟨j,_|_⟩ <;> rfl
  rw [he]
  exact (ha.base.thin Sum.inr_injective).far

theorem largest (hu : Antitone U) (ho : ∀ s ∈ U ∅, Odd s ∧ s ≤ fold r) :
    Sparse (size r) (fold r) U := by
  have h : 5*fold r < 2*size r := by unfold fold size; omega
  refine (matching (valid r) h).mpr ⟨hu,fun A s hs => ?_⟩
  exact (on_band (valid r) h s).mp ((low r).mpr (ho s (hu (empty_subset A) hs)))

end FracDenom.Pentagon
