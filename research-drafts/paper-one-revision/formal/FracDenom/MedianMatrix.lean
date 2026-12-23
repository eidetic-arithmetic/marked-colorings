/-
Realize two prescribed rows and their common choices in one rectangular array.
-/
import FracDenom.MedianBoard

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}

omit [DecidableEq Ω] in
theorem Board.matrix (h : Board c s t G F) (e : G.Adj v w) (hh : H.card = s-1)
    (hk : K.card = s-1) (hg : Disjoint H K) (ha : A ⊆ (H ∪ K)ᶜ) (he : A.card = c+1) :
    ∃ f : Fin c → A → Finset Ω, ∃ i j, Grid t f ∧
      f i = (fun x => row F v H x.val) ∧ f j = (fun x => row F w K x.val) := by
  obtain ⟨p,i,j,hn,h1,h2,hp⟩ := h.frames.through e
  have ht : (univ : Finset (Fin c)).card*(s-1) ≤ (Aᶜ).card := by
    rw [card_univ,Fintype.card_fin,card_compl,he]
    have := h.strip
    omega
  have hu : H ∪ K ⊆ Aᶜ := fun _ hx => mem_compl.mpr fun hv => mem_compl.mp (ha hv) hx
  obtain ⟨C,hc,hi,hj⟩ := two_packs (mem_univ i) (mem_univ j) hn ht
    (subset_union_left.trans hu) (subset_union_right.trans hu) hg hh hk
  let f (r : Fin c) (x : A) := row F (p r) (C r) x.val
  have hm r (x : A) : x.val ∉ C r :=
    fun hx => mem_compl.mp (hc.within r (mem_univ _) hx) x.property
  have hs r (x : A) : (insert x.val (C r)).card = s :=
    h.inserted (hc.size r (mem_univ _)) (hm r x)
  refine ⟨f,i,j,⟨fun k x => h.size _ _ (hs k x),?_⟩,by simp [f,h1,hi],by simp [f,h2,hj]⟩
  intro k l x y hn' hn''
  apply h.separate (hp k l hn') (hs k x) (hs l y)
  apply Finset.disjoint_left.mpr
  intro z hz hw
  rcases mem_insert.mp hz with rfl|hu
  · rcases mem_insert.mp hw with eq|hy
    · exact hn'' (Subtype.ext eq)
    exact hm l x hy
  rcases mem_insert.mp hw with rfl|hy
  · exact hm k y hu
  exact disjoint_left.mp (hc.apart k (mem_univ _) l (mem_univ _) hn') hu hy

theorem Board.tests (h : Board c s t G F) (v : V) (hh : H.card = s-1) :
    Tests c t (row F v H) Hᶜ := by
  refine ⟨h.three,h.room hh,fun x hx => h.size _ _ (h.inserted hh (mem_compl.mp hx)),?_⟩
  intro A ha he hw
  obtain ⟨w,e⟩ := h.frames.next v
  obtain ⟨K,hk,hk'⟩ := exists_subset_card_eq (show s-1 ≤ ((A ∪ H)ᶜ).card by
    rw [card_compl]
    have := card_union_le A H
    have := h.strip
    have := Nat.mul_le_mul_right (s-1) h.three
    omega)
  have hd : Disjoint K (A ∪ H) := disjoint_left.mpr fun _ u => mem_compl.mp (hk u)
  have hf : A ⊆ (H ∪ K)ᶜ := by
    intro x hx
    exact mem_compl.mpr fun hv => (mem_union.mp hv).elim (mem_compl.mp (ha hx))
      (disjoint_right.mp hd (mem_union_left _ hx))
  obtain ⟨f,i,j,g,hi,-⟩ := h.matrix e hh hk' (hd.symm.mono_left subset_union_right) hf he
  have hn : ¬ Narrow t (f i) := by rw [hi]; exact hw
  obtain ⟨r,hr,hf⟩ := g.full (by rw [h.output,Fintype.card_fin])
    (by rw [Fintype.card_coe,Fintype.card_fin,he]) hn
  obtain ⟨S,hS,hv⟩ := hf i
  rw [hi] at hv
  exact ⟨r,hr,S,hS,hv⟩

end FracDenom.Median
