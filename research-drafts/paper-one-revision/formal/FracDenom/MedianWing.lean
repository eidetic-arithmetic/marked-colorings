/-
Restrict two positions of a clique to two disjoint lists and a single blank.
-/
import FracDenom.MedianBoard

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}

variable {ι : Wing s ↪ α}

def restrict (F : V → Finset α → Finset Ω) (ι : Wing s ↪ α) (v : V) (X : Spot s) :=
  F v (X.val.map ι)

omit [DecidableEq α] [DecidableEq Ω] in
theorem Board.restrict_size (h : Board c s t G F) (ι : Wing s ↪ α) (v : V) (X : Spot s) :
    (restrict F ι v X).card = t := h.size _ _ (by rw [card_map,X.property])

theorem Board.upper (h : Board c s t G F) (e : G.Adj v w) (ι : Wing s ↪ α) :
    ∃ R : Finset Ω, R.card = 2*t+1 ∧
      (∀ X, restrict F ι v X ⊆ R) ∧ ∀ X, restrict F ι w X ⊆ R := by
  obtain ⟨p,i,j,hij,hi,hj,hp⟩ := h.frames.through e
  let S := (univ.erase i).erase j
  let W := (univ.map ι)
  have hw : W.card = 2*s+1 := by simp [W,Wing,ZMod.card]
  have hs : S.card = c-2 := by
    unfold S
    rw [card_erase_of_mem (by simp [hij.symm]),card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]
    omega
  obtain ⟨C,hc⟩ := pack (show S.card*s ≤ (Wᶜ).card by
    rw [hs,card_compl,hw,Nat.sub_mul]; have := h.input; omega)
  let D (k) := F (p k) (C k)
  have hd : (S : Set (Fin c)).PairwiseDisjoint D := by
    intro k hk l hl hn
    exact h.separate (hp k l hn) (hc.size k hk) (hc.size l hl) (hc.apart _ hk _ hl hn)
  have hu : (S.biUnion D).card = (c-2)*t := by
    rw [card_biUnion hd, sum_congr rfl (g := fun _ => t) (fun k hk => h.size _ _ (hc.size k hk))]
    rw [sum_const,smul_eq_mul,hs]
  have useAt (a : Fin c) (ha : a ∉ S) (X : Spot s) :
      restrict F ι (p a) X ⊆ (S.biUnion D)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    intro he
    obtain ⟨k,hk,hd⟩ := mem_biUnion.mp he
    have hn : a ≠ k := fun eq => ha (eq.symm ▸ hk)
    have hx : Disjoint (X.val.map ι) (C k) := by
      apply Finset.disjoint_left.mpr
      intro x hi hj
      exact mem_compl.mp (hc.within k hk hj) ((Finset.map_subset_map.mpr (subset_univ _)) hi)
    exact disjoint_left.mp (h.separate (hp a k hn) (by rw [card_map,X.property]) (hc.size k hk) hx) hz hd
  refine ⟨_,?_,hi ▸ useAt i (by simp [S]),hj ▸ useAt j (by simp [S])⟩
  rw [card_compl,hu,Nat.sub_mul,h.output]
  have := Nat.mul_le_mul_right t h.three
  omega

theorem Board.gaps (h : Board c s t G F) (e : G.Adj v w) (ι : Wing s ↪ α) :
    ∃ R g, Pairing edges (restrict F ι v) (restrict F ι w) R g := by
  obtain ⟨R,he,hx,hy⟩ := h.upper e ι
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by rw [h.output]; omega)
  refine ⟨R,pairing he (h.restrict_size ι v) (h.restrict_size ι w) hx hy ?_⟩
  intro X Y hd
  exact h.separate e (by rw [card_map,X.property]) (by rw [card_map,Y.property])
    (by simpa [edges] using hd : Disjoint (X.val.map ι) (Y.val.map ι))

end FracDenom.Median
