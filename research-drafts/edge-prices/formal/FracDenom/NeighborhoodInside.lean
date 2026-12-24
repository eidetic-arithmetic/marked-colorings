/-
The portion of a coloring inside the two prescribed lists.
-/
import FracDenom.NeighborhoodPieces

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
variable [Fintype I]
open Node
variable [DecidableEq Ω] {A B C R : Finset Ω} {X Y : I → Finset Ω}

def inner (A B C : Finset Ω) (X Y : I → Finset Ω) : Node I W → Finset Ω
  | a => A
  | b => B
  | c => C
  | .left i => X i
  | .right i => Y i
  | .key _ => ∅

structure Within (A B C : Finset Ω) (t : I → ℕ) (X Y : I → Finset Ω) : Prop where
  left : Pieces (B \ A) t X
  right : Pieces (A \ B) t Y
  center : C ⊆ A ∪ B
  avoidX : ∀ i, Disjoint C (X i)
  avoidY : ∀ i, Disjoint C (Y i)

theorem choose_inside (ha : #A = s) (hb : #B = s) (hd : #(A \ B) = d)
    (h : 2*(∑ i, t i) ≤ d) :
    ∃ C X Y, #C = s ∧ Within A B C t X Y := by
  have e := card_sdiff_add_card_inter A B
  have f := card_sdiff_add_card_inter B A
  rw [inter_comm] at f
  obtain ⟨X,x⟩ := pieces (t := t) (B \ A) (by omega)
  obtain ⟨Y,y⟩ := pieces (t := t) (A \ B) (by omega)
  let D := univ.biUnion X ∪ univ.biUnion Y
  have z : #D ≤ d := by
    apply (card_union_le ..).trans
    rw [x.all.2,y.all.2]
    omega
  have v := card_sdiff_add_card_inter (A ∪ B) D
  have l : #((A ∪ B) ∩ D) ≤ #D := card_le_card inter_subset_right
  have j := card_union_add_card_inter A B
  obtain ⟨C,w,k⟩ := exists_subset_card_eq (show s ≤ #((A ∪ B) \ D) by omega)
  have g : Disjoint C D := sdiff_disjoint.mono_left w
  exact ⟨C,X,Y,k,x,y,w.trans sdiff_subset,
    fun i => g.mono_right ((subset_biUnion_of_mem X (mem_univ i)).trans subset_union_left),
    fun i => g.mono_right ((subset_biUnion_of_mem Y (mem_univ i)).trans subset_union_right)⟩

omit [Fintype I] in
theorem inside_data (p : Within A B C t X Y) (v : Node I W) :
    inner A B C X Y v ⊆ A ∪ B := by
  cases v with
  | left i => exact ((p.left.inside i).trans sdiff_subset).trans subset_union_right
  | right i => exact ((p.right.inside i).trans sdiff_subset).trans subset_union_left
  | a => exact subset_union_left
  | b => exact subset_union_right
  | c => exact p.center
  | key _ => exact empty_subset _

omit [Fintype I] in
theorem inside_edges (p : Within A B C t X Y) {u v : Node I W}
    (g : (graph K ρ).Adj u v) :
    Disjoint (inner A B C X Y u) (inner A B C X Y v) := by
  have ax (i) : Disjoint A (X i) := (sdiff_disjoint.mono_left (p.left.inside i)).symm
  have by' (i) : Disjoint B (Y i) := (sdiff_disjoint.mono_left (p.right.inside i)).symm
  have xy (i j) : Disjoint (X i) (Y j) :=
    (by' j).mono_left ((p.left.inside i).trans sdiff_subset)
  cases u <;> cases v <;> simp [adj,relation,inner] at g ⊢
  all_goals first
    | exact ax _
    | exact (ax _).symm
    | exact by' _
    | exact (by' _).symm
    | exact p.avoidX _
    | exact p.avoidY _
    | exact (p.avoidX _).symm
    | exact (p.avoidY _).symm
    | exact xy _ _
    | exact (xy _ _).symm
    | exact p.left.sep g
    | exact p.right.sep g

end FracDenom.Neighborhood
