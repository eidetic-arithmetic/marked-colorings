/-
Complete joins add an unmarked price to every marked cost.
The restriction to the first summand retains both named counts.
-/
import FracDenom.GuardPrice
import FracDenom.FullPaste

open Finset SimpleGraph
namespace FracDenom.Swing

variable {V W A B Ω : Type} {s n z : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

def link (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | _, _ => True
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => H.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl _ => G.loopless.irrefl _
    | .inr _ => H.loopless.irrefl _

theorem linked (h : G.Connected) (H : SimpleGraph W) : (link G H).Connected := by
  obtain ⟨v⟩ := h.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl v,?_⟩
  let f : G →g link G H := ⟨Sum.inl,fun e => e⟩
  rintro (x|y)
  · exact Reachable.map f (h _ x)
  · exact Adj.reachable (show (link G H).Adj (.inl v) (.inr y) from trivial)

def joinFold (f : Fold G A s) (g : Fold H B s) : Fold (link G H) (A ⊕ B) s where
  colors
    | .inl x => (f.colors x).disjSum ∅
    | .inr y => (∅ : Finset A).disjSum (g.colors y)
  size := by rintro (x|y) <;> simp [f.size,g.size]
  separate := by
    rintro (x|x) (y|y) e <;> rw [Finset.disjoint_left] <;> rintro (o|o) ho hy <;>
      simp only [inl_mem_disjSum,inr_mem_disjSum,notMem_empty] at ho hy
    all_goals first | exact Finset.disjoint_left.mp (f.separate e) ho hy | exact Finset.disjoint_left.mp (g.separate e) ho hy

theorem join_count [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (f : Fold G A s) (g : Fold H B s) (x y : V) :
    (joinFold f g).joint (.inl x) (.inl y) = f.joint x y := by
  have he : (joinFold f g).colors (.inl x) ∩ (joinFold f g).colors (.inl y) =
      (f.colors x ∩ f.colors y).disjSum ∅ := by
    ext o; cases o <;> simp [joinFold]
  simp [Fold.joint,he]

variable [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] in
theorem part_joint (f : Fold G Ω s) {S : Finset Ω} (h : f.Part S s)
    (x y : V) : h.toFold.joint x y = f.joint x y := by
  have hx : f.colors x ⊆ S := by
    have he : S ∩ f.colors x = f.colors x :=
      eq_of_subset_of_card_le inter_subset_right ((f.size x).trans (h x).symm).le
    exact he ▸ inter_subset_left (s₁ := S) (s₂ := f.colors x)
  have he : h.toFold.colors x ∩ h.toFold.colors y =
      (f.colors x ∩ f.colors y).subtype (· ∈ S) := by
    ext o; simp [Fold.Part.toFold]
  rw [Fold.joint,Fold.joint,he,card_subtype]
  congr 1
  exact filter_true_of_mem fun _ ho => hx (mem_inter.mp ho).1

theorem split [Fintype V] (f : Fold (link G H) Ω s) :
    ∃ (S : Finset Ω) (u : Fold G S s), HasFold H s (Fintype.card Ω-S.card) ∧
      ∀ x y, u.joint x y = f.joint (.inl x) (.inl y) := by
  let a : Fold G Ω s := f.pull Sum.inl fun _ _ h => h
  let b : Fold H Ω s := f.pull Sum.inr fun _ _ h => h
  let S := univ.biUnion a.colors
  have ha : a.Part S s := by
    intro v
    rw [inter_eq_right.mpr (subset_biUnion_of_mem _ (mem_univ v)),a.size]
  have hb : b.Part (univ \ S) s := by
    intro w
    have hm : b.colors w ⊆ univ \ S := by
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro ho
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp ho
      exact Finset.disjoint_left.mp (f.separate (show (link G H).Adj (.inl x) (.inr w) from trivial)) hx hi
    rw [inter_eq_right.mpr hm,b.size]
  exact ⟨S,ha.toFold,by simpa only [card_sdiff_of_subset (subset_univ S),card_univ] using hb.hasFold,part_joint a ha⟩

end FracDenom.Swing
