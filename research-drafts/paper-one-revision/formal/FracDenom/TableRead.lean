/-
Use disjointness to read a subset. At positive folds every
subset occurs, even with the lists at all observation sites
prescribed independently.
-/
import FracDenom.TableKeys

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Diagram
variable {V I J : Type} {n s : ℕ} {G : SimpleGraph V} {a : Sites I J → V}

variable [Fintype J]
noncomputable def decoded (X : Sites I J → Palette n s) : Finset J := by
  classical
  exact univ.filter (fun j => separate (X (.inr (j,false))) (X (.inr (j,true))))

theorem read {X : Sites I J → Palette n s} {j : J} :
    j ∈ decoded X ↔ Disjoint (X (.inr (j,false))).val (X (.inr (j,true))).val := by
  classical
  unfold decoded
  rw [mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem read_permute (X : Sites I J → Palette n s) (p : Equiv.Perm (Fin n)) :
    decoded (permute p ∘ X) = decoded X := by
  ext j
  rw [read,read]
  exact disjoint_map _

theorem read_all (A : Finset J) (X : I → Palette n s) (hn : 3*s ≤ n) :
    ∃ Y : Sites I J → Palette n s, Y ∘ Sum.inl = X ∧ A ⊆ decoded Y ∧
      (0 < s → decoded Y = A) := by
  classical
  obtain ⟨U⟩ := palette_nonempty (show s ≤ n by omega)
  obtain ⟨W,hw,_⟩ := spare hn U U
  let Y : Sites I J → Palette n s := Sum.elim X fun p => if p.1 ∈ A ∧ p.2 then W else U
  have h : A ⊆ decoded Y := by
    intro j hj
    simpa [read,Y,hj] using hw.symm
  refine ⟨Y,rfl,h,fun hs => Subset.antisymm ?_ h⟩
  intro j hj
  by_contra he
  have ht : Disjoint U.val U.val := by simpa [Y,he] using read.mp hj
  obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_eq U.property.symm)
  exact disjoint_left.mp ht hx hx

theorem read_supported (ha : Function.Injective a) (A : Finset J)
    (X : I → Palette n s) :
    Supports (Diagram.select G (keys a) A) (a ∘ Sum.inl) X ↔
    ∃ Y : Sites I J → Palette n s, Supports G a Y ∧ Y ∘ Sum.inl = X ∧ A ⊆ decoded Y := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨lists a u,⟨u.pull id (fun _ _ h => Or.inl h),fun _ => rfl⟩,
      funext fun i => Subtype.ext (hu i),fun j hj => read.mpr ?_⟩
    exact u.separate (Or.inr ⟨j,hj,(edge_adj ..).mpr
      ⟨Or.inl ⟨rfl,rfl⟩,ha.ne (by simp)⟩⟩)
  rintro ⟨Y,⟨u,hu⟩,rfl,hA⟩
  refine ⟨⟨u.colors,u.size,?_⟩,fun i => hu (.inl i)⟩
  rintro x y (h|⟨j,hj,h⟩)
  · exact u.separate h
  have he := read.mp (hA hj)
  rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [keys,hu] using he
  simpa only [keys,hu] using he.symm

end FracDenom.Interpolation
