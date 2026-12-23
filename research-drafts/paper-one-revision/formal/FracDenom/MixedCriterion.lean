/-
The mixed criterion is sharp even against an arbitrary monotone
family of graphs on a common vertex set. A matching suffices at
all large orders, with logarithmic girth and site separation.
-/
import FracDenom.MixedTight

open SimpleGraph Finset
namespace FracDenom.Mixed
open Tables
open Interpolation (Policy Coherent Supports bump)

variable {p k s : ℕ} {f : ℕ → ℕ} {I J V : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {G H : SimpleGraph V} {a : I → V} {R : Policy f I J}
    {D : Family J I} {E : Finset ℕ}

def Weak (f : ℕ → ℕ) (P : Policy f I J) :=
  ∃ (V : Type) (_ : Fintype V) (G : Finset J → SimpleGraph V) (a : I → V),
    Monotone G ∧ ∀ A, Low.Answer (G A) a f (P A)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem weak (h : Low.Program f R) : Weak f R := by
  obtain ⟨_,C,_,_,_,u⟩ := h
  obtain ⟨V,i,G,a,_,q⟩ := u C le_rfl
  exact ⟨V,i,_,_,fun _ _ e => Diagram.select_mono G _ e,q.answer⟩

omit [DecidableEq I] in
theorem order [Fintype V] [DecidableEq V] (h : G ≤ H) :
    spectrum p k H a ≤ spectrum p k G a := by
  intro z hz
  rw [spectrum_iff] at hz ⊢
  exact hz.lift fun _ _ _ _ u => ⟨u.pull id (fun _ _ e => h e),fun _ => rfl⟩

omit [DecidableEq J] in
theorem necessary (h : Base f p k) (hl : ∀ s ∈ E, s ∉ h.tight)
    (hv : ∀ A, Admissible p k f (D A)) (hw : Weak f (policy p k D E R)) :
    Antitone D ∧ Directions p k (D univ) ∧ Coherent E R := by
  classical
  obtain ⟨V,i,G,a,hm,he⟩ := hw
  have hh := fun A => Mixed.exact h hl (hv A) (he A)
  refine ⟨?_,?_,?_⟩
  · intro A B hab
    rw [← hh B,← hh A]
    exact order (hm hab)
  · rw [← hh univ]
    exact h.directions (he univ).toBoundary
  intro s hs
  have hk := fun A => read_loose h hs (hl _ hs) (he A)
  constructor
  · intro A X hx q
    exact (hk A _).mp (Interpolation.supports_invariant _ _ _ _ _ ((hk A X).mpr hx) q)
  intro A B ha X hx
  obtain ⟨u,hu⟩ := (hk B X).mpr hx
  exact (hk A X).mp ⟨u.pull id (fun _ _ e => hm ha e),hu⟩

theorem classify (h : Base f p k) (hl : ∀ s ∈ E, s ∉ h.tight)
    (he : ∀ s ∈ E, Swing.Price (bump f s)) (hv : ∀ A, Admissible p k f (D A)) :
    Low.Program f (policy p k D E R) ↔
      Antitone D ∧ Directions p k (D univ) ∧ Coherent E R :=
  ⟨fun e => necessary h hl hv (weak e),
    fun ⟨hm,hd,hr⟩ => build h.toRatio h.price h.floor hm hd he hr⟩

theorem matching (h : Base f p k) (hl : ∀ s ∈ E, s ∉ h.tight)
    (he : ∀ s ∈ E, Swing.Price (bump f s)) (hv : ∀ A, Admissible p k f (D A)) :
    Weak f (policy p k D E R) ↔ Low.Program f (policy p k D E R) :=
  ⟨fun e => (classify h hl he hv).mpr (necessary h hl hv e),weak⟩

end FracDenom.Mixed
