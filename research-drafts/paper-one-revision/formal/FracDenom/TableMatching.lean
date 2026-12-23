/-
Realize all settings on every sufficiently large order. Even
the full set of switches is geometrically admissible, and
the observation sites remain well separated after each choice.
-/
import FracDenom.TablePolicy

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Diagram Critical

variable {V I J : Type} {G : SimpleGraph V} {a : Sites I J → V} {p L g d : ℕ}
  {f : ℕ → ℕ} {E : Finset ℕ} {R : Policy f I J}

structure Controls (G : SimpleGraph V) (a : Sites I J → V) (g d : ℕ)
    (f : ℕ → ℕ) (E : Finset ℕ) (R : Policy f I J) : Prop where
  base : Frame G a (g+1) d
  optional : Optional G (keys a)
  geometry : ∀ A, Frame (Diagram.select G (keys a) A) (a ∘ Sum.inl) (g+1) (d+1)
  report : ∀ A, Report (Diagram.select G (keys a) A) (a ∘ Sum.inl) f E (R A)

def Realizes (f : ℕ → ℕ) (E : Finset ℕ) (R : Policy f I J) :=
  ∃ d C B : ℕ, 0 < C ∧ 2 ≤ B ∧ ∀ N ≥ C,
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : Sites I J → V),
      Fintype.card V = N ∧ Controls G a (Nat.log B (N/C)) d f E R

theorem Realizes.coherent (h : Realizes f E R) : Coherent E R := by
  obtain ⟨d,C,B,_,_,h⟩ := h
  obtain ⟨_,_,_,_,_,u⟩ := h C le_rfl
  exact necessary u.report

variable [Fintype I] [Fintype J]

theorem of_rich (h : Basis f) (hu : ∀ s ∈ E, Rich f s) (R : Policy f I J) :
    Realizes f E R ↔ Coherent E R := by
  refine ⟨Realizes.coherent,fun hr => ?_⟩
  obtain ⟨d,C,B,hc,hb,u⟩ := ((criterion (R := table R) h hu).mpr hr.invariant).every h
  have hc' : 0 < C*B := Nat.mul_pos hc (by omega)
  refine ⟨d,C*B,B,hc',hb,fun N hN => ?_⟩
  let g := Nat.log B (N/(C*B))
  have hN' : C*B^(g+1) ≤ N := by
    rw [pow_succ',← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self B (Nat.div_pos hN hc').ne')).trans
      (Nat.mul_div_le N _)
  obtain ⟨V,i,G,a,hV,hg,k⟩ := u _ _ hN'
  exact ⟨V,i,G,a,hV,hg,hg.optional (by omega),hg.selected,
    k.selected hg.inject h (fun s hs => (hu s hs).pos) hr⟩

theorem matching (h : Large p L) (R : Policy (budget p L) I J) :
    Realizes (budget p L) (Icc 1 L) R ↔ Coherent (Icc 1 L) R := by
  exact of_rich h.basis (fun _ => h.rich) R

end FracDenom.Interpolation
