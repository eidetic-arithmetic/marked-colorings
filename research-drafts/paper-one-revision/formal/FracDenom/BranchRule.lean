/-
Composition rules for comparing functions of the same sample.
All sizes count the actual vertices outside the boundary.
-/
import FracDenom.BranchCost

open Finset
namespace FracDenom.Branch

variable {W I : Type} {s d e t u : ℕ} {R S : Rule W}

def Compiles (d t : ℕ) (R : Rule W) : Prop :=
  ∃ K : Book W, K.Small d ∧ K.cost ≤ t ∧
    ∀ s σ, K.Good (s := s) σ ↔ R s σ

namespace Compiles

theorem weaken (h : Compiles d t R) (hd : d ≤ e) (ht : t ≤ u) : Compiles e u R := by
  obtain ⟨K,hk,hc,he⟩ := h
  exact ⟨K,fun i j => (hk i j).trans hd,hc.trans ht,he⟩

theorem iff (h : Compiles d t R) (he : ∀ s σ, R s σ ↔ S s σ) : Compiles d t S :=
  (fun hs : R = S => hs ▸ h) (funext fun s => funext fun σ => propext (he s σ))

theorem both (h : Compiles d t R) (g : Compiles d u S) :
    Compiles d (t+u) (fun s σ => R s σ ∧ S s σ) := by
  obtain ⟨K,ha,hc,he⟩ := h
  obtain ⟨L,hb,hd,hf⟩ := g
  let P : Book W := ⟨K.I ⊕ L.I,inferInstance,inferInstance,Sum.elim K.row L.row⟩
  refine ⟨P,?_,?_,fun s σ => ?_⟩
  · rintro (i|j)
    · exact ha i
    · exact hb j
  · simp only [P,Book.cost,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact Nat.add_le_add hc hd
  · change P.Good σ ↔ R s σ ∧ S s σ
    rw [← he,← hf]
    exact ⟨fun H => ⟨fun i => H (.inl i),fun j => H (.inr j)⟩,
      fun ⟨h₁,h₂⟩ i => by cases i with
        | inl i => exact h₁ i
        | inr j => exact h₂ j⟩

theorem group [Fintype I] {Q : I → Rule W} (h : ∀ i, Compiles d t (Q i)) :
    Compiles d (Fintype.card I*t) (fun s σ => ∀ i, Q i s σ) := by
  classical
  choose K hk hc he using h
  let P : Book W := ⟨Σ i, (K i).I,inferInstance,inferInstance,fun x => (K x.1).row x.2⟩
  refine ⟨P,fun x => hk x.1 x.2,?_,fun s σ => ?_⟩
  · simp only [P,Book.cost,Fintype.sum_sigma]
    exact (sum_le_sum (s := univ) (fun i _ => hc i)).trans_eq (by simp)
  · exact ⟨fun H i => (he i _ _).mp fun j => H ⟨i,j⟩,
      fun H x => (he x.1 _ _).mpr (H x.1) x.2⟩

theorem row (L : Row W) (h : L.Small d) :
    Compiles d (3*L.n+1) (fun _ => L.Good) := by
  let P : Book W := ⟨Unit,inferInstance,inferInstance,fun _ => L⟩
  exact ⟨P,fun _ => h,by simp [P,Book.cost],fun _ _ =>
    ⟨fun H => H (),fun H _ => H⟩⟩

theorem precise [Fintype W] (h : Compiles d t R) (g : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (P : Panel W U),
      Fintype.card U ≤ price d g (2*Fintype.card W+3) t ∧ P.Realizes R (cap d) g := by
  classical
  obtain ⟨K,hk,hc,he⟩ := h
  obtain ⟨U,i,j,P,hu,hp⟩ := K.realize hk g
  have eq : (fun _ => K.Good) = R := funext fun s => funext fun σ => propext (he s σ)
  exact ⟨U,i,j,P,hu.trans (by unfold price; gcongr),eq ▸ hp⟩

theorem realize [Fintype W] (h : Compiles d t R) (g : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (P : Panel W U),
      Fintype.card U ≤ size d g (Fintype.card W) t ∧ P.Realizes R (cap d) g := by
  obtain ⟨U,i,j,P,hu,hp⟩ := h.precise g
  exact ⟨U,i,j,P,hu.trans (estimate ..),hp⟩

end Compiles

end FracDenom.Branch
