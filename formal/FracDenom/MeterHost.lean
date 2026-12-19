/-
One graph, matching and marked pair at each precision. No part of
the host or of its drawing depends on the fraction being requested.
-/
import FracDenom.LaneMap
import FracDenom.MeterAlphabet
import FracDenom.MeterEdges

open SimpleGraph
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 1000000

namespace FracDenom.Meter
open Board Board.Lane

variable {h u v : ℕ} {A : Type} [Fintype A] [DecidableEq A]

def slots := Fintype.card Alphabet

theorem slot_count : slots = 477 := by
  have hreg : Fintype.card Reg = 10 := by decide +kernel
  simp [slots,Alphabet,TCode,WCode,CCode,hreg]

noncomputable def allocate (h u v : ℕ) :
    Placement (core h u v) (ref h u v) (out h u v) (h+1) slots :=
  place (Nat.succ_pos _) stage letter inject rfl rfl (fun _ _ he => adjacent he)

theorem Response.transfer {G : SimpleGraph A} {a b : A} {n w : ℕ}
    (P : Placement G a b n w) (e : Response h u v G a b) :
    Response h u v P.network (right n w) (left n w) := by
  refine ⟨((tracks n w).triangular (G.map P.put) (first n w)).chi,?_,
    fun t => P.lift le_rfl (e.exact t),fun hz hd he =>
      P.lift (Nat.le_add_right ..) (e.spare hz hd he)⟩
  intro f hf
  obtain ⟨g,hg,he⟩ := P.read f hf
  exact he.trans (e.read g hg)

/-- The entire family of settings, including all possible spurious ones,
fits the same path decomposition and the same straight-line drawing. -/
structure Host (h : ℕ) (G J : SimpleGraph A) (x y : A) (p : A → Board.Point) : Prop where
  disjoint : Disjoint G J
  matching : DegLE J 1
  different : x ≠ y
  absent : ¬ (G ⊔ J).Adj x y
  plane : PlanarEmbed.IsStraightLineEmbedding ((G ⊔ J) ⊔ edge x y) p
  degree : DegLE ((G ⊔ J) ⊔ edge x y) 4
  narrow : PathwidthLE ((G ⊔ J) ⊔ edge x y) (2*span slots-1+1)
  select : ∀ u v, u ≤ v → 0 < v → v < 2^h →
    ∃ K : SimpleGraph A, K ≤ J ∧ Response h u v (G ⊔ K) x y

theorem fixed (h : ℕ) :
    Host h (base (h+1) slots) (switches (h+1) slots)
      (right (h+1) slots) (left (h+1) slots) (layout (h+1) slots).position := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := full (Nat.succ_pos h) slots
  rw [edge_comm] at h3 h4 h5
  refine ⟨separate _ _,matching _,h1.symm,fun he => h2 he.symm,h3,h4,h5,?_⟩
  intro u v hu hv hl
  let P := allocate h u v
  refine ⟨tests ((core h u v).map P.put),setting _,?_⟩
  rw [show Lane.base _ _ = _ from rfl,← program]
  exact (compile hu hv hl).transfer P

theorem size (h : ℕ) : Fintype.card (Vertex (h+1) slots) ≤ (h+2)*span slots :=
  order _ _

end FracDenom.Meter
