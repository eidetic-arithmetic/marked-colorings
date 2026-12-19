/-
Tree decompositions, and the elimination order they give.

`TreeDecomp` is the usual definition: a tree with a bag of vertices at every node, such that every
vertex and both ends of every edge lie in a common bag, and the nodes whose bags contain a given
vertex are connected in the tree.  `TreewidthLE G t` says that some finite tree decomposition has
all bags of size at most `t + 1`.

`Elim` is the form used in the linear program: the vertices come one at a time, and each has a bag
of earlier vertices, of size at most `t + 1` together with itself, that contains all its earlier
neighbors and, the vertex removed, lies inside the bag of one earlier vertex.
-/
import FracDenom.Prelude

open Finset

namespace FracDenom

/-- A tree decomposition of `G` over the nodes `ι`. -/
structure TreeDecomp {V : Type*} (G : SimpleGraph V) (ι : Type*) where
  /-- the tree -/
  tree : SimpleGraph ι
  isTree : tree.IsTree
  /-- the bags -/
  bag : ι → Finset V
  vertex : ∀ v, ∃ i, v ∈ bag i
  edge : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  connected : ∀ v, (tree.induce {i | v ∈ bag i}).Preconnected

/-- The treewidth of `G` is at most `t`. -/
def TreewidthLE {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (D : TreeDecomp G ι), ∀ i, (D.bag i).card ≤ t + 1

/-- The definition is not vacuous: one bag holding every vertex is a tree decomposition. -/
theorem treewidthLE_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    TreewidthLE G (Fintype.card V) :=
  ⟨Unit, inferInstance, ⟨⊥, SimpleGraph.IsTree.of_subsingleton, fun _ => univ,
    fun _ => ⟨(), Finset.mem_univ _⟩, fun _ _ _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩,
    fun _ => SimpleGraph.Preconnected.of_subsingleton⟩, fun _ => Nat.le_succ _⟩

/-- Adding an edge raises the treewidth by at most one. -/
theorem TreewidthLE.sup_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    (h : TreewidthLE G t) (x y : V) : TreewidthLE (G ⊔ SimpleGraph.edge x y) (t + 1) := by
  obtain ⟨ι, i1, D, hD⟩ := h
  refine ⟨ι, i1, ⟨D.tree, D.isTree, fun i => insert x (D.bag i), fun v => ?_, fun u v huv => ?_,
    fun v => ?_⟩, fun i => (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hD i))⟩
  · obtain ⟨i, hi⟩ := D.vertex v
    exact ⟨i, Finset.mem_insert_of_mem hi⟩
  · rcases huv with huv | huv
    · obtain ⟨i, hu, hv⟩ := D.edge u v huv
      exact ⟨i, Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv⟩
    · obtain ⟨i, hi⟩ := D.vertex y
      rcases ((SimpleGraph.edge_adj ..).1 huv).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hi⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _⟩
  · by_cases hv : v = x
    · subst hv
      have : {i | v ∈ insert v (D.bag i)} = Set.univ := by ext i; simp
      rw [this]
      exact (SimpleGraph.induceUnivIso D.tree).preconnected_iff.2 D.isTree.1.preconnected
    · have : {i | v ∈ insert x (D.bag i)} = {i | v ∈ D.bag i} := by ext i; simp [hv]
      rw [this]; exact D.connected v

/-! ### Walks in the tree -/

section Walks

variable {ι : Type*} {T : SimpleGraph ι}

/-- A walk inside a connected set of nodes. -/
lemma walk_in {s : Set ι} (h : (T.induce s).Preconnected) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ p : T.Walk i j, ∀ x ∈ p.support, x ∈ s := by
  obtain ⟨p⟩ := h ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨p.map (SimpleGraph.Embedding.induce s).toHom, fun x hx => ?_⟩
  erw [SimpleGraph.Walk.support_map] at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact y.2

/-- In a tree, a walk from `l` to `j` uses the edge `l j`.  If it starts outside `J`, and ends
inside, its middle part contains both ends. -/
lemma crossing (hT : T.IsTree) {J : Set ι} {l j i i₀ : ι} (hl : l ∉ J) (hj : j ∈ J)
    (hlj : T.Adj l j) (p : T.Walk l i) (hp : ∀ x ∈ p.support, x ∉ J) (q : T.Walk i i₀)
    (r : T.Walk i₀ j) (hr : ∀ x ∈ r.support, x ∈ J) : l ∈ q.support ∧ j ∈ q.support := by
  have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.2) hlj
  have h := SimpleGraph.isBridge_iff_forall_walk_mem_edges.1 hb ((p.append q).append r)
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, List.mem_append,
    List.mem_append] at h
  rcases h with (h | h) | h
  · exact absurd hj (hp _ (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h))
  · exact ⟨SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h,
      SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h⟩
  · exact absurd (hr _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h)) hl

end Walks

/-! ### Elimination orders -/

/-- The vertices of `S` in order of rank, with their bags. -/
structure Elim {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : ℕ) (S : Finset V)
    (B : V → Finset V) (rk : V → ℕ) : Prop where
  rk_lt : ∀ v ∈ S, rk v < S.card
  inj : ∀ u ∈ S, ∀ v ∈ S, rk u = rk v → u = v
  mem : ∀ v ∈ S, v ∈ B v
  sub : ∀ v ∈ S, ∀ u ∈ B v, u ≠ v → u ∈ S ∧ rk u < rk v
  adj : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → rk u < rk v → u ∈ B v
  size : ∀ v ∈ S, (B v).card ≤ t + 1
  par : ∀ v ∈ S, rk v = 0 ∨ ∃ p ∈ S, rk p < rk v ∧ (B v).erase v ⊆ B p

section Build

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

/-- Append one vertex. -/
lemma Elim.insert {S : Finset V} {B : V → Finset V} {rk : V → ℕ} (h : Elim G t S B rk) {v : V}
    (hv : v ∉ S) {X : Finset V} (hX : X ⊆ S) (hcard : X.card ≤ t)
    (hadj : ∀ u ∈ S, G.Adj u v → u ∈ X) (hpar : X = ∅ ∨ ∃ p ∈ S, X ⊆ B p) :
    ∃ B' rk', Elim G t (insert v S) B' rk' ∧ (∀ u ∈ S, B' u = B u) ∧ B' v = insert v X := by
  let B' := Function.update B v (Insert.insert v X)
  let rk' := Function.update rk v S.card
  have hne : ∀ u ∈ S, u ≠ v := fun u hu huv => hv (huv ▸ hu)
  have hB : ∀ u ∈ S, B' u = B u := fun u hu => Function.update_of_ne (hne u hu) _ _
  have hBv : B' v = Insert.insert v X := Function.update_self ..
  have hr : ∀ u ∈ S, rk' u = rk u := fun u hu => Function.update_of_ne (hne u hu) _ _
  have hrv : rk' v = S.card := Function.update_self ..
  have hvX : v ∉ X := fun hx => hv (hX hx)
  refine ⟨B', rk', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB, hBv⟩
  · intro u hu
    rw [Finset.card_insert_of_notMem hv]
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [hrv]; omega
    · rw [hr u hu]; have := h.rk_lt u hu; omega
  · intro u hu0 w hw0 huw
    rcases Finset.mem_insert.1 hu0 with rfl | hu <;> rcases Finset.mem_insert.1 hw0 with rfl | hw
    · rfl
    · rw [hrv, hr w hw] at huw; have := h.rk_lt w hw; omega
    · rw [hrv, hr u hu] at huw; have := h.rk_lt u hu; omega
    · rw [hr u hu, hr w hw] at huw; exact h.inj u hu w hw huw
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [hBv]; exact Finset.mem_insert_self _ _
    · rw [hB u hu]; exact h.mem u hu
  · intro u hu w hw hwu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [hBv] at hw
      have hw := hX ((Finset.mem_insert.1 hw).resolve_left hwu)
      rw [hrv, hr w hw]; exact ⟨Finset.mem_insert_of_mem hw, h.rk_lt w hw⟩
    · rw [hB u hu] at hw
      obtain ⟨h1, h2⟩ := h.sub u hu w hw hwu
      rw [hr u hu, hr w h1]; exact ⟨Finset.mem_insert_of_mem h1, h2⟩
  · intro u hu0 w hw0 huw hlt
    rcases Finset.mem_insert.1 hu0 with rfl | hu <;> rcases Finset.mem_insert.1 hw0 with rfl | hw
    · exact absurd rfl huw.ne
    · rw [hrv, hr w hw] at hlt; have := h.rk_lt w hw; omega
    · rw [hBv]; exact Finset.mem_insert_of_mem (hadj u hu huw)
    · rw [hr u hu, hr w hw] at hlt; rw [hB w hw]; exact h.adj u hu w hw huw hlt
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [hBv, Finset.card_insert_of_notMem hvX]; omega
    · rw [hB u hu]; exact h.size u hu
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [hrv, hBv, Finset.erase_insert hvX]
      rcases Finset.eq_empty_or_nonempty S with hS | ⟨p, hp⟩
      · left; simp [hS]
      · right
        rcases hpar with rfl | ⟨p, hp, hXp⟩
        · exact ⟨p, Finset.mem_insert_of_mem hp, by rw [hr p hp]; exact h.rk_lt p hp, by simp⟩
        · exact ⟨p, Finset.mem_insert_of_mem hp, by rw [hr p hp]; exact h.rk_lt p hp,
            by rw [hB p hp]; exact hXp⟩
    · rw [hr u hu, hB u hu]
      rcases h.par u hu with h0 | ⟨p, hp, h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨p, Finset.mem_insert_of_mem hp, by rw [hr p hp]; exact h1,
          by rw [hB p hp]; exact h2⟩

/-- Append the new vertices of a bag. -/
lemma Elim.addBag {D : Finset V} (hD : D.card ≤ t + 1) : ∀ (n : ℕ) {S : Finset V}
    {B : V → Finset V} {rk : V → ℕ}, Elim G t S B rk → (D \ S).card = n →
    (∀ u ∈ S, ∀ v ∈ D \ S, G.Adj u v → u ∈ D) → (D ∩ S = ∅ ∨ ∃ p ∈ S, D ∩ S ⊆ B p) →
    ∃ B' rk', Elim G t (S ∪ D) B' rk' ∧ (∀ u ∈ S, B' u = B u) ∧
      (D = ∅ ∨ ∃ p ∈ S ∪ D, D ⊆ B' p) := by
  intro n
  induction n with
  | zero =>
    intro S B rk h hn hadj hpar
    have hDS : D ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    rw [Finset.union_eq_left.2 hDS]
    rw [Finset.inter_eq_left.2 hDS] at hpar
    exact ⟨B, rk, h, fun _ _ => rfl, hpar⟩
  | succ n ih =>
    intro S B rk h hn hadj hpar
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (D \ S).card by omega)
    obtain ⟨hvD, hvS⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨B₁, rk₁, h₁, hB₁, hBv⟩ := h.insert hvS (X := D ∩ S) Finset.inter_subset_right (by
        have h1 : D ∩ S ⊆ D.erase v := fun x hx => Finset.mem_erase.2
          ⟨fun e => hvS (e ▸ (Finset.mem_inter.1 hx).2), (Finset.mem_inter.1 hx).1⟩
        have h2 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem hvD] at h2; omega)
      (fun u hu huv => Finset.mem_inter.2 ⟨hadj u hu v hv huv, hu⟩) hpar
    have hDi : D ∩ Insert.insert v S = Insert.insert v (D ∩ S) := by
      rw [Finset.inter_insert_of_mem hvD]
    have hsd : D \ Insert.insert v S = (D \ S).erase v := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    obtain ⟨B₂, rk₂, h₂, hB₂, hp₂⟩ := ih h₁ (by rw [hsd, Finset.card_erase_of_mem hv]; omega)
      (fun u hu w hw huw => by
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hvD
        · rw [hsd] at hw; exact hadj u hu w (Finset.mem_of_mem_erase hw) huw)
      (Or.inr ⟨v, Finset.mem_insert_self _ _, by rw [hDi, hBv]⟩)
    have hun : Insert.insert v S ∪ D = S ∪ D := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | hx) | hx); exacts [Or.inr hvD, Or.inl hx, Or.inr hx]
      · rintro (hx | hx); exacts [Or.inl (Or.inr hx), Or.inr hx]
    rw [hun] at h₂ hp₂
    exact ⟨B₂, rk₂, h₂, fun u hu => (hB₂ u (Finset.mem_insert_of_mem hu)).trans (hB₁ u hu), hp₂⟩

/-- **A tree decomposition gives an elimination order.** -/
theorem exists_elim [Fintype V] (h : TreewidthLE G t) : ∃ B rk, Elim G t univ B rk := by
  classical
  obtain ⟨ι, _, D, hD⟩ := h
  -- grow a connected set of nodes
  have key : ∀ n, 1 ≤ n → n ≤ Fintype.card ι → ∃ J : Finset ι, J.card = n ∧
      (∀ i ∈ J, ∀ j ∈ J, ∃ p : D.tree.Walk i j, ∀ x ∈ p.support, x ∈ J) ∧
      ∃ B rk, Elim G t (J.biUnion D.bag) B rk ∧
        ∀ j ∈ J, D.bag j = ∅ ∨ ∃ p ∈ J.biUnion D.bag, D.bag j ⊆ B p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨r⟩ := D.isTree.1.nonempty
      have h0 : Elim G t (∅ : Finset V) (fun _ => ∅) (fun _ => 0) :=
        ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨B, rk, hB, -, hp⟩ := h0.addBag (hD r) _ rfl (by simp) (Or.inl (by simp))
      rw [Finset.empty_union] at hB hp
      refine ⟨{r}, by simp, ?_, B, rk, by simpa using hB, by simpa using hp⟩
      intro i hi j hj
      obtain rfl := Finset.mem_singleton.1 hi
      obtain rfl := Finset.mem_singleton.1 hj
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ n hn ih =>
      intro hle
      obtain ⟨J, hJ, hcon, B, rk, hB, hp⟩ := ih (by omega)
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
      -- an old neighbor of a new vertex lies in the new bag
      have hnew : ∀ u ∈ J.biUnion D.bag, ∀ v ∈ D.bag l \ J.biUnion D.bag, G.Adj u v →
          u ∈ D.bag l := by
        intro u hu v hv huv
        obtain ⟨hvl, hvJ⟩ := Finset.mem_sdiff.1 hv
        obtain ⟨i, hui, hvi⟩ := D.edge u v huv
        obtain ⟨i₀, hi₀, hui₀⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨p, hp⟩ := walk_in (D.connected v) (i := l) (j := i) hvl hvi
        obtain ⟨q, hq⟩ := walk_in (D.connected u) (i := i) (j := i₀) hui hui₀
        obtain ⟨r, hr⟩ := hcon i₀ hi₀ j hjJ
        exact hq _ (crossing D.isTree (J := (J : Set ι)) hlJ hjJ hlj p
          (fun x hx hxJ => hvJ (Finset.mem_biUnion.2 ⟨x, hxJ, hp x hx⟩)) q r hr).1
      obtain ⟨B', rk', hB', hkeep, hpl⟩ := hB.addBag (hD l) _ rfl hnew (by
        rcases hp j hjJ with h0 | ⟨p, hpS, hpB⟩
        · left
          refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
          have := hold u h1 h2
          rw [h0] at this; exact absurd this (Finset.notMem_empty _)
        · right
          exact ⟨p, hpS, fun u hu => hpB (hold u (Finset.mem_inter.1 hu).1
            (Finset.mem_inter.1 hu).2)⟩)
      have hun : (insert l J).biUnion D.bag = J.biUnion D.bag ∪ D.bag l := by
        rw [Finset.biUnion_insert, Finset.union_comm]
      refine ⟨insert l J, by rw [Finset.card_insert_of_notMem hlJ, hJ], ?_, B', rk',
        by rw [hun]; exact hB', ?_⟩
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
        rw [hun]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hpl
        · rcases hp i hi with h0 | ⟨p, hpS, hpB⟩
          · exact Or.inl h0
          · exact Or.inr ⟨p, Finset.mem_union_left _ hpS, by rw [hkeep p hpS]; exact hpB⟩
  have hpos : 1 ≤ Fintype.card ι := by
    have := D.isTree.1.nonempty
    exact Fintype.card_pos
  obtain ⟨J, hJ, -, B, rk, hB, -⟩ := key _ hpos le_rfl
  have hJu : J = univ := (Finset.card_eq_iff_eq_univ J).1 hJ
  have : J.biUnion D.bag = univ := by
    rw [hJu]
    refine Finset.eq_univ_iff_forall.2 fun v => ?_
    obtain ⟨i, hi⟩ := D.vertex v
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
  rw [this] at hB
  exact ⟨B, rk, hB⟩

end Build

end FracDenom
