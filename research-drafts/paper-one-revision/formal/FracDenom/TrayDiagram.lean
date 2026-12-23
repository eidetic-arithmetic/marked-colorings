/-
The intrinsic criterion for a diagram survives logarithmic
girth, an absolute degree bound and a prescribed large order.
-/
import FracDenom.TrayPrice

open Finset SimpleGraph
namespace FracDenom.Tray
open Diagram

variable {J R V : Type} {m Q d g N L B : ℕ} {M : Family J m}

structure Machine [Fintype V] [DecidableEq V] (M : Family J m) (L Q d g : ℕ)
    (G : SimpleGraph V) (e : J → V × V) (a : V) (b : Fin m → V) : Prop where
  switches : Optional G e
  free : ∀ T, FreeMarks (Diagram.select G e T) a b
  hidden : ∀ j u, endpoint e (j,u) ≠ a ∧ ∀ i, endpoint e (j,u) ≠ b i
  connected : ∀ T, (Diagram.select G e T).Connected
  degree : ∀ T, DegLE (Diagram.select G e T) d
  wide : ∀ T, g ≤ (Diagram.select G e T).egirth
  setting : ∀ T, Reading (M T) L Q (Diagram.select G e T) a b

def ExactOrder (M : Family J m) (L Q d g N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (e : J → V × V) (a : V) (b : Fin m → V),
    Fintype.card V = N ∧ Machine M L Q d g G e a b

theorem ExactOrder.observable (he : ExactOrder M L Q d g N) : Observable M := by
  obtain ⟨V,i,j,G,e,a,b,_,h⟩ := he
  exact ⟨V,i,Diagram.select G e,a,b,select_mono G e,fun T => (h.setting T).exact⟩

variable [Fintype J]

theorem diagram [Fintype R] (A : ListOf M R) (hr : Regular M)
    (hb : ∀ r, (A.gen r).1 ≤ B) (hl : 0 < L) (hq : horizon (Fintype.card R) B L ≤ Q)
    (hn : budgetN (Fintype.card R) (Fintype.card J+m+1) B Q ≤ (N:ℝ)) :
    ExactOrder M L Q 90903 (girth N) N := by
  classical
  have hp : 0 < Q := hl.trans_le ((le_max_left ..).trans hq)
  have hc : Fintype.card (Idx J m) = Fintype.card J + m + 1 := by
    simp [Idx]
  rw [← hc] at hn
  obtain ⟨V,i,j,P,hv,h⟩ := graph (Labels.box A) hb hp hn
  have he := h.output hr hb hq
  refine ⟨V,i,j,P.graph ∅,P.pair,P.x none,P.y ∘ vis,hv,h.optional,
    fun T => (he T).box.free hp,?_,?_,?_,?_,he⟩
  · intro j u
    cases u
    · exact ⟨h.first.ne (by simp [sw]),fun i => h.separate _ _⟩
    · exact ⟨(h.separate _ _).symm,fun i => h.second.ne (by simp [sw,vis])⟩
  · intro T; rw [h.selected]; exact h.connected _
  · intro T; rw [h.selected]; exact h.degree _
  · intro T; rw [h.selected]; exact h.wide _

def Large (M : Family J m) (L : ℕ) :=
  ∃ Q N₀, L ≤ Q ∧ ∀ N ≥ N₀, ExactOrder M L Q 90903 (girth N) N

theorem characterize (hl : 0 < L) :
    (Observable M ↔ Regular M) ∧ (Regular M ↔ Large M L) := by
  classical
  refine ⟨(Diagram.characterize hl).1,fun hr => ?_,?_⟩
  · obtain ⟨R,i,j,⟨A⟩⟩ := hr.list
    let B := univ.sup fun r => (A.gen r).1
    let Q := horizon (Fintype.card R) B L
    obtain ⟨n,hn⟩ := exists_nat_ge (budgetN (Fintype.card R) (Fintype.card J+m+1) B Q)
    exact ⟨Q,n,le_max_left ..,fun N h =>
      diagram A hr (fun r => le_sup (f := fun i => (A.gen i).1) (mem_univ r))
        hl le_rfl (hn.trans (Nat.cast_le.mpr h))⟩
  · rintro ⟨Q,n,_,h⟩
    exact (h n le_rfl).observable.regular

end FracDenom.Tray
