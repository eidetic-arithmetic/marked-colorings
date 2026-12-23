/-
Treewidth under a two-vertex insertion. The old graph has
the completed pair in a bag. The list starts at this pair.
-/
import FracDenom.SeamCheck
import FracDenom.SeamList

open SimpleGraph Finset
namespace FracDenom.Seam

variable {V : Type} {n t : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Face n)}
    {a b : V}

theorem width (e : a ≠ b) (h : TreewidthLE (G ⊔ edge a b) t)
    {B : List (List (Face n))} (he : ok t [0,1] B)
    (hh : ∀ i j, i = j ∨ H.Adj i j → hits (B++[[0,1]]) i j) :
    TreewidthLE (graph G e H) t := by
  obtain ⟨A,ha,hs⟩ := Bags.lift h (old V n)
  have ht : Tracks A (link e n) [[0,1]] := by
    constructor
    · intro b' hb'
      obtain rfl := List.mem_singleton.mp hb'
      obtain ⟨i,hi,hj⟩ := ha (x := a) (y := b)
        (.inr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,e⟩)))
      refine ⟨i,?_⟩
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact hi
      exact hj
    · intro i j hj
      obtain ⟨x,hx⟩ := hs i _ hj
      rcases overlap hx.symm with h|h <;> simp [h.1]
  obtain ⟨D,hk,hd⟩ := ht.expand he
  apply Bags.Covers.width (D := D)
  rintro x y (rfl|g)
  · rcases x with i|i
    · exact hk (ha (x := i) (.inl rfl))
    · exact hd.holds (hh (index i) _ (.inl rfl))
  rcases choices g with ⟨_,_,h,rfl,rfl⟩|⟨_,_,h,rfl,rfl⟩
  · exact hk (ha (.inr (.inl h)))
  exact hd.holds (hh _ _ (.inr h))

theorem check_edges {W : Type} [DecidableEq W] {E : List (W × W)} {h : ∀ i, (i,i) ∉ E}
    {u v : W} {L : List (List W)} (hv : ∀ x, hits L x x)
    (he : ∀ p ∈ (u,v)::E, hits L p.1 p.2) :
    ∀ i j, i = j ∨ (drawing E h ⊔ edge u v).Adj i j → hits L i j := by
  have sym (i j : W) (hi : hits L i j) : hits L j i := by
    obtain ⟨c,hc,hw⟩ := List.any_eq_true.mp hi
    exact List.any_eq_true.mpr ⟨c,hc,decide_eq_true (of_decide_eq_true hw).symm⟩
  rintro i j (rfl|a)
  · exact hv i
  rcases a with a|a
  · rcases a with a|a
    · exact he (i,j) (List.mem_cons_of_mem _ a)
    · exact sym _ _ (he (j,i) (List.mem_cons_of_mem _ a))
  rcases ((edge_adj ..).mp a).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he (i,j) (by simp)
  · exact sym _ _ (he (j,i) (by simp))

end FracDenom.Seam
