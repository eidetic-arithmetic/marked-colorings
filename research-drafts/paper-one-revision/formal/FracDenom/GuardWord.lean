/-
Keep every bit at every position on a common list after repair.
No permutation of the positions is needed between observations.
-/
import FracDenom.GuardTable

open SimpleGraph Finset
namespace FracDenom.Guard
open Branch

variable {W X V Ω : Type} [Fintype V] [DecidableEq V] {s Q M d g : ℕ}
    {K : Book W} {L : Book X} {b : X} {P : Panel (Wire W X) V}

def Displays (P : Panel (Wire W X) V) (f : Fold (P.graph {aux 2}) Ω s)
    (τ : Fin s → W → Bool) :=
  ∃ e : Fin s ↪ Ω, ∀ w, univ.map e = f.colors (P.left (target w)) ∧
    ∀ i, e i ∈ f.colors (P.right (target w)) ↔ τ i w = true

omit [Fintype V] [DecidableEq V] in
theorem display {σ : Fin s → Word W X} {f : Fold (P.graph {aux 2}) Ω s}
    (hs : P.Shows f σ) : Displays P f (main σ) := by
  obtain ⟨e,he,hτ⟩ := hs.bits
  exact ⟨e,fun w => ⟨he.trans (hs.same _).symm,fun i => hτ i _⟩⟩

variable (h : P.Realizes (System K L b M) d g)
include h

theorem sample {τ : Fin s → W → Bool} (ht : K.Good τ) :
    ∃ f : Fold (P.graph {aux 2}) (Fin s × Fin 3) s, Displays P f τ := by
  obtain ⟨σ,hs,hz,rfl⟩ := steady L b M ht
  obtain ⟨f,hf⟩ := h.complete σ hs hz
  exact ⟨f,display hf⟩

theorem Rare.restrict (r : Rare L b Q M) [Fintype Ω] [DecidableEq Ω] (hn : Fintype.card Ω = 3*s)
    (f : Fold (P.graph {aux 2}) Ω s) : ∃ τ, K.Good τ ∧ Displays P f τ := by
  obtain ⟨σ,hσ,hz,hf⟩ := h.sound hn f
  exact ⟨_,r.read hσ hz,display hf⟩

theorem Rare.all (r : Rare L b Q M) (hs : 0 < s) (hu : s ≤ Q) (τ : Fin s → W → Bool) :
    ∃ f : Fold (P.graph {aux 2}) ((Fin s × Fin 3) ⊕ Unit) s, Displays P f τ := by
  obtain ⟨σ,hσ,hz,rfl⟩ := r.free (K := K) τ hs hu
  obtain ⟨f,hf⟩ := h.complete (A := ∅) σ hσ (by simp [Silent])
  have he : f.joint (P.left (aux 2)) (P.right (aux 2)) = 1 := by
    rw [hf.read,← hz]
    unfold tally spare
    congr 2
  have hrep := replace_lists f he
  rw [← h.toggle,show (insert (aux 2) (∅ : Set (Wire W X))) = {aux 2} by simp] at hrep
  obtain ⟨u,hu⟩ := hrep
  obtain ⟨e,he,hτ⟩ := hf.bits
  refine ⟨u,e.trans Function.Embedding.inl,fun w => ⟨?_,?_⟩⟩
  · rw [hu _ (h.separate _ _),hf.same,← he,disjSum_empty,Finset.map_map]
  · rw [hu _ (h.injective.ne (by simp [target,aux]))]
    exact fun i => inl_mem_disjSum.trans (hτ i _)

end FracDenom.Guard
