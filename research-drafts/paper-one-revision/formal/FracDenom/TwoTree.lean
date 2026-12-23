/-
Propagation of actual lists down a width two decomposition.
An arbitrary part of the root bag can be prescribed.
-/
import FracDenom.TwoBag

open Finset
namespace FracDenom.Two

variable {V Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {n : ℕ} {a : V → ℕ} {L : Lengths V} {G : SimpleGraph V}
    {S : Finset V} {X : V → Finset Ω}

theorem Closed.propagate (h : Closed n a L) (hn : Fintype.card Ω = n)
    (D : TreeDecomp G ι) (hD : ∀ i, (D.bag i).card ≤ 3)
    (r : ι) (hs : S ⊆ D.bag r) (ha : On n a L S X) :
    ∃ Y, (∀ i, On n a L (D.bag i) Y) ∧ ∀ i ∈ S, Y i = X i := by
  classical
  have key : ∀ t, 1 ≤ t → t ≤ Fintype.card ι → ∃ J : Finset ι, J.card = t ∧ r ∈ J ∧
      (∀ i ∈ J, ∀ j ∈ J, ∃ p : D.tree.Walk i j, ∀ x ∈ p.support, x ∈ J) ∧
      ∃ Y, (∀ i ∈ J, On n a L (D.bag i) Y) ∧ ∀ i ∈ S, Y i = X i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨Y,hy,he⟩ := h.bag hn hs (hD _) ha
      refine ⟨{r}, by simp, by simp, ?_, Y, by simpa using hy, he⟩
      intro i hi j hj
      obtain rfl := Finset.mem_singleton.1 hi
      obtain rfl := Finset.mem_singleton.1 hj
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ t ht ih =>
      intro hle
      obtain ⟨J, hJ, hr, hcon, Y, hY, hX⟩ := ih (by omega)
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (show 0 < J.card by omega)
      obtain ⟨l₀, hl₀⟩ : ∃ l, l ∉ J := by
        by_contra! hall
        have : J = univ := Finset.eq_univ_iff_forall.2 hall
        rw [this, Finset.card_univ] at hJ; omega
      obtain ⟨w⟩ := D.isTree.1.preconnected j₀ l₀
      obtain ⟨d, -, hj, hl⟩ := w.exists_boundary_dart (J : Set ι) hj₀ hl₀
      set j := d.fst
      set l := d.snd
      have hlj : D.tree.Adj l j := d.adj.symm
      have hjJ : j ∈ J := hj
      have hlJ : l ∉ J := hl
      -- a vertex of the new bag which is already present lies in the bag of `j`
      have hold : ∀ u ∈ D.bag l, u ∈ J.biUnion D.bag → u ∈ D.bag j := by
        intro u hul hu
        obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨q, hq⟩ := walk_in (D.connected u) (i := l) (j := i) hul hui
        obtain ⟨r, hr⟩ := hcon i hi j hjJ
        exact hq _ (crossing D.isTree (J := (J : Set ι)) hlJ hjJ hlj SimpleGraph.Walk.nil
          (by simpa using hlJ) q r hr).2
      let R := J.biUnion D.bag
      have hp : D.bag l ∩ R ⊆ D.bag j :=
        fun u hu => hold u (mem_inter.mp hu).1 (mem_inter.mp hu).2
      obtain ⟨Z,hZ,hE⟩ := h.bag hn inter_subset_left (hD l) ((hY j hjJ).restrict hp)
      let U := fun v => if v ∈ R then Y v else Z v
      have keep : ∀ i ∈ J, ∀ v ∈ D.bag i, U v = Y v := by
        intro i hi v hv
        exact ite_eq_left (mem_biUnion.mpr ⟨i,hi,hv⟩)
      refine ⟨insert l J, by rw [Finset.card_insert_of_notMem hlJ, hJ], mem_insert_of_mem hr, ?_,
        U, ?_, fun v hv => (keep r hr v (hs hv)).trans (hX v hv)⟩
      · have hto : ∀ i ∈ insert l J, ∃ p : D.tree.Walk i j, ∀ x ∈ p.support, x ∈ insert l J := by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · refine ⟨SimpleGraph.Walk.cons hlj SimpleGraph.Walk.nil, fun x hx => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hjJ
          · obtain ⟨p, hp⟩ := hcon i hi j hjJ
            exact ⟨p, fun x hx => Finset.mem_insert_of_mem (hp x hx)⟩
        intro i hi k hk
        obtain ⟨p, hp⟩ := hto i hi
        obtain ⟨q, hq⟩ := hto k hk
        refine ⟨p.append q.reverse, fun x hx => ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hx with hx | hx
        · exact hp x hx
        · exact hq x (by simpa using hx)
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · apply hZ.congr
          intro v hv
          unfold U
          split
          · rename_i hv'
            exact (hE _ (mem_inter.mpr ⟨hv,hv'⟩)).symm
          · rfl
        · exact (hY i hi).congr (keep i hi)
  have hpos : 1 ≤ Fintype.card ι := @Fintype.card_pos ι _ ⟨r⟩
  obtain ⟨J,hJ,_,_,Y,hY,hX⟩ := key _ hpos le_rfl
  obtain rfl := (Finset.card_eq_iff_eq_univ J).1 hJ
  exact ⟨Y,fun i => hY _ (mem_univ i),hX⟩

end FracDenom.Two
