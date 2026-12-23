/-
Restrict the tree of bags and the straight-line drawing to the
finite set of vertices in the final board.
-/
import FracDenom.BalanceBatch
import FracDenom.BalancePlant

noncomputable section
open SimpleGraph Finset
namespace FracDenom.Balance
open PlanarEmbed

abbrev Site (B : Board) := ↥B.pts

variable {B C : Board} {E : Tasks} {p q : Point}

def project (a : Site B) (p : Point) : Site B := if h : p ∈ B.pts then ⟨p,h⟩ else a

@[simp] theorem project_val (a : Site B) (hp : p ∈ B.pts) : (project a p).val = p := by
  simp [project,hp]

@[simp] theorem project_retr (a x : Site B) : project a x.val = x :=
  Subtype.ext (project_val a x.property)

theorem proj_eq (a x : Site B) (hp : p ∈ B.pts) : x = project a p ↔ x.val = p := by
  rw [← Subtype.val_inj,project_val a hp]

def frame (B : Board) : SimpleGraph (Site B) where
  Adj x y := x ≠ y ∧ B.D.Holds x.val y.val
  symm := ⟨by rintro x y ⟨e,i,h,g⟩; exact ⟨e.symm,i,g,h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem frame_plane (B : Board) : IsPlanar (frame B) := by
  refine ⟨Subtype.val,Subtype.val_injective,?_,?_⟩
  · intro x y z e hx hy h
    have d := B.flat ((B.mem _).mp z.property) e.2
      (Subtype.val_injective.ne hx) (Subtype.val_injective.ne hy)
      (Subtype.val_injective.ne hx) (Subtype.val_injective.ne hy)
    exact Set.disjoint_left.mp d ⟨0,le_rfl,by norm_num,by simp [segPoint]⟩ h
  intro x y u v e f a b c d
  exact B.flat e.2 f.2 (Subtype.val_injective.ne a) (Subtype.val_injective.ne b)
    (Subtype.val_injective.ne c) (Subtype.val_injective.ne d)

theorem frame_survives (B : Board) : Theta.Survives (frame B) := by
  intro z P h x y hx hy
  have s : ∀ a b : Point, a ≠ z.val → b ≠ z.val → B.D.Holds a b →
      (P (project z a) ↔ P (project z b)) := by
    rintro a b ha hb ⟨i,h₁,h₂⟩
    by_cases e : a = b
    · rw [e]
    have ea := project_val z ((B.mem _).mpr ⟨i,h₁,h₁⟩)
    have eb := project_val z ((B.mem _).mpr ⟨i,h₂,h₂⟩)
    exact h _ _ (fun t => ha (ea.symm.trans (congrArg Subtype.val t)))
      (fun t => hb (eb.symm.trans (congrArg Subtype.val t)))
      ⟨fun t => e (ea.symm.trans ((congrArg Subtype.val t).trans eb)),
        by rw [ea,eb]; exact ⟨i,h₁,h₂⟩⟩
  simpa only [Function.comp_apply,project_retr] using B.strong z.val (P ∘ project z) s x.val y.val
    (Subtype.val_injective.ne hx) (Subtype.val_injective.ne hy)
    ((B.mem _).mp x.property) ((B.mem _).mp y.property)

theorem frame_width (B : Board) : TreewidthLE (frame B) 3 := by
  let bag (i : B.D.node) := univ.filter (fun x : Site B => x.val ∈ B.D.bag i)
  have mem (i) (x : Site B) : x ∈ bag i ↔ x.val ∈ B.D.bag i := by simp [bag]
  have size (i) : (bag i).card ≤ 3+1 := by
    have sb : (bag i).image Subtype.val ⊆ B.D.bag i := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact (mem i x).mp hx
    rw [← card_image_of_injective (bag i) Subtype.val_injective]
    exact (card_le_card sb).trans (B.D.size i)
  have conn (x : Site B) : (B.D.tree.induce {i | x ∈ bag i}).Preconnected := by
    rw [show {i | x ∈ bag i} = {i | x.val ∈ B.D.bag i} from Set.ext fun i => mem i x]
    exact B.D.connected x.val
  let D : Seam.Bags (Site B) 3 := ⟨_,B.D.finite,B.D.tree,B.D.isTree,bag,size,conn⟩
  apply Seam.Bags.Covers.width (D := D)
  intro x y h
  have g : B.D.Holds x.val y.val := h.elim (fun e => e ▸ (B.mem _).mp x.property) (·.2)
  obtain ⟨i,a,b⟩ := g
  exact ⟨i,(mem _ _).mpr a,(mem _ _).mpr b⟩

end FracDenom.Balance
