/-
Projection at a fixed setting. The exposed pairs and the
switches are disjoint. Each exposed pair has a left endpoint
that agrees with the common anchor at every tight fold.
-/
import FracDenom.TrayLabels
import FracDenom.DiagramIff

open Finset SimpleGraph
namespace FracDenom.Tray
open Diagram

variable {J R V : Type} {m Q d g s n L B : ℕ} {M : Family J m}
    {T : Finset J} {z : Idx J m → ℕ} {P : Rack (Idx J m) V}

namespace Rack

def pair (P : Rack (Idx J m) V) (j : J) : V × V := (P.x (sw j),P.y (sw j))

theorem gives.see (h : P.gives (closedSet T) s n z) :
    Occurs (P.graph (closedSet T)) (P.x none) (P.y ∘ vis) s n (z ∘ vis) := by
  obtain ⟨Ω,i,k,f,hc,he,rfl⟩ := h
  refine ⟨Ω,i,k,f,hc,fun i => ?_⟩
  simp only [Function.comp_apply,values,Fold.joint,he none (vis i)]

namespace Works
variable [Fintype V] [DecidableEq V] {S : Table (Idx J m)}

theorem optional (h : P.Works S Q d g) : Optional (P.graph ∅) P.pair := by
  refine ⟨?_,fun j => mt (h.marked ∅ (sw j)).mp id⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  cases u <;> cases v <;> simp only [endpoint,pair,Bool.false_eq_true,↓reduceIte] at he
  · simpa [sw] using h.first he
  · exact (h.separate _ _ he).elim
  · exact (h.separate _ _ he.symm).elim
  · simpa [sw] using h.second he

theorem selected (h : P.Works S Q d g) (T : Finset J) :
    Diagram.select (P.graph ∅) P.pair T = P.graph (closedSet T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [select_empty,closedSet]
  | @insert j T _ ih =>
    have he : closedSet (m := m) (insert j T) = insert (sw j) (closedSet T) := by
      simp [closedSet]
    rw [select_insert,ih,he,h.toggle]
    rfl

theorem open_box (h : P.Works S Q d g) (T : Finset J) :
    OpenBox (P.graph (closedSet T)) (P.x none) (P.y ∘ vis) Q := by
  intro s hs hl z hz
  let w : Idx J m → ℕ := fun
    | some (.inr i) => z i
    | _ => 0
  have hw : ∀ j, w j ≤ s := by rintro (_|j|i) <;> first | exact Nat.zero_le _ | exact hz i
  exact (h.spare hs hl hw (silence.mpr fun _ _ => rfl : off (closedSet T) w)).see

variable [Fintype R] [DecidableEq J] {A : ListOf M R}

theorem records (h : P.Works (span (Labels.box A)) Q d g) (hr : Regular M)
    (T : Finset J) (s : ℕ) (y : Fin m → ℕ) :
    Occurs (P.graph (closedSet T)) (P.x none) (P.y ∘ vis) s (3*s) y ↔ (s,y) ∈ M T := by
  constructor
  · rintro ⟨Ω,i,k,f,hc,he⟩
    obtain ⟨hx,hm,ho⟩ := h.sound hc f
    have hw : P.values f ∘ vis = y := by
      funext i
      rw [← he]
      simp only [Function.comp_apply,values,Fold.joint,hx none (vis i)]
    rw [← hw]
    exact Labels.take A hr hm ho
  · intro he
    obtain ⟨z,hz,ho,hw⟩ := Labels.lift A he
    change z ∘ vis = y at hw
    rw [← hw]
    exact (h.complete hz ho).see

theorem output (h : P.Works (span (Labels.box A)) Q d g) (hr : Regular M)
    (hv : ∀ r, (A.gen r).1 ≤ B) (hq : horizon (Fintype.card R) B L ≤ Q) (T : Finset J) :
    Reading (M T) L Q (Diagram.select (P.graph ∅) P.pair T) (P.x none) (P.y ∘ vis) := by
  rw [h.selected]
  exact reading A hr hv hq (h.tight _ _).1 (fun i => (h.tight _ _).2) (h.lower _)
    (h.records hr T) (h.open_box T)

end Works
end Rack

end FracDenom.Tray
