/-
Record the sites of a transversal of a pentagon. Each
nonempty independent trace has a unique state.
-/
import FracDenom.PentagonSwaps

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}

def Good (P : Site → Prop) :=
  (∃ i, P i) ∧ ∀ i, P i → ¬P (i+2)

noncomputable def track (P : Site → Prop) : State :=
  open Classical in
  if h : ∃ t : State, ∀ i, sees t i ↔ P i then h.choose else (0,false)

theorem Good.read {P : Site → Prop} (h : Good P) (i : Site) :
    sees (track P) i ↔ P i := by
  classical
  have hh : ∃ t : State, ∀ i, sees t i ↔ P i := by
    have hv : ∀ S : Finset Site,
        (∃ i, i ∈ S) → (∀ i, i ∈ S → i+2 ∉ S) → ∃ t : State, ∀ i, sees t i ↔ i ∈ S :=
      by decide +kernel
    simpa using hv (univ.filter P) (by simpa using h.1) (by simpa using h.2)
  rw [track,dite_eq_left hh]; exact hh.choose_spec i

theorem state_unique : ∀ t u : State, (∀ i, sees t i ↔ sees u i) → t = u :=
  by decide +kernel

theorem Good.turn {P : Site → Prop} (h : Good P) :
    track (fun i => P (i+1)) = turn (track P) := by
  have hh : Good (fun i => P (i+1)) := by
    obtain ⟨⟨j,hj⟩,h⟩ := h
    exact ⟨⟨j-1,by dsimp; rwa [sub_add_cancel]⟩,fun i hi => by
      dsimp; rw [add_right_comm]; exact h _ hi⟩
  exact state_unique _ _ (fun i => by rw [turn_sees,h.read,hh.read])

end FracDenom.Pentagon
