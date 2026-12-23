/-
Among low frames with two specified occupied piles, minimize the third.
-/
import FracDenom.WitnessMove

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


structure Light (L : (X → I) → ℕ) (W : Frame X I → ℕ) (m : ℕ) (f : Frame X I)
    (i j k : I) : Prop extends Low L W m f where
  dif : i ≠ j
  left : k ≠ i
  right : k ≠ j
  first : (pile (marks W f) f i).Nonempty
  second : (pile (marks W f) f j).Nonempty
  small : (pile (marks W f) f k).card ≤ 1

theorem Light.spread (p : Light L W m f i j k) : Spread (marks W f) f :=
  ⟨i,j,p.dif,p.first,p.second⟩

theorem Light.symm (p : Light L W m f i j k) : Light L W m f j i k :=
  ⟨p.toLow,p.dif.symm,p.right,p.left,p.second,p.first,p.small⟩

theorem Low.light (p : Low L W m f) (a : Spread (marks W f) f) :
    ∃ (g : Frame X I) (i j k : I), Light L W m g i j k ∧ marks W g = marks W f := by
  obtain ⟨i,j,h,b,c⟩ := a
  obtain ⟨k,u,v⟩ := third p.size i j
  let A := marks W f
  let F := (univ : Finset (Frame X I)).filter fun g =>
    Low L W m g ∧ marks W g = A ∧ (pile A g i).Nonempty ∧ (pile A g j).Nonempty
  have hf : f ∈ F := mem_filter.mpr ⟨mem_univ _,p,rfl,b,c⟩
  obtain ⟨g,hg,he⟩ := exists_min_image F (fun g => (pile A g k).card) ⟨f,hf⟩
  obtain ⟨_,q,eq,gi,gj⟩ := mem_filter.mp hg
  refine ⟨g,i,j,k,⟨q,h,u,v,eq.symm ▸ gi,eq.symm ▸ gj,?_⟩,eq⟩
  rw [eq]
  by_contra! hl
  obtain ⟨w,hw,ew,wi,wj,lt⟩ := q.move eq gi gj h u v hl
  exact (not_lt.mpr (he w (mem_filter.mpr ⟨mem_univ _,hw,ew,wi,wj⟩))) lt

end FracDenom.Witness
