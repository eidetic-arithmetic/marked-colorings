/-
Exact order without using isolated vertices. Join a three-colorable filler
to a degree-two port by a bridge. Both the marked graph and the one-edge
test retain the degree bound. The original graph is a retract.
-/
import FracDenom.AppendTriangle
import FracDenom.BoardSight

open SimpleGraph
namespace FracDenom
namespace Bridge
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c : W}

abbrev graph (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (c : W) :=
  (G.sum H) ⊔ edge (Sum.inl a) (Sum.inr c)

def ins (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (c : W) : G →g graph G H a c :=
  ⟨Sum.inl,fun h => Or.inl h⟩

lemma map_back (r : H →g G) (he : G.Adj a (r c)) :
    ∃ y : graph G H a c →g G, Function.LeftInverse y (ins G H a c) := by
  let p : V ⊕ W → V := Sum.elim id r
  refine ⟨⟨p,?_⟩,fun _ => rfl⟩
  rintro x y (h|h)
  · cases x <;> cases y
    · exact h
    · simp at h
    · simp at h
    · exact r.map_adj h
  · rcases (edge_adj ..).mp h with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
    · exact he
    · exact he.symm

lemma colored (ha : TriangleAt G a) (r : H →g (⊤ : SimpleGraph (Fin 3))) (c : W) :
    ∃ p : H →g G, G.Adj a (p c) := by
  obtain ⟨u,v,h1,h2,h3⟩ := ha
  let t : Fin 3 → V := ![a,u,v]
  have ht (i j : Fin 3) (h : i ≠ j) : G.Adj (t i) (t j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact h1 | exact h2 | exact h3 |
        exact h1.symm | exact h2.symm | exact h3.symm
  let e := Equiv.swap (r c) 1
  refine ⟨⟨fun x => t (e (r x)),fun h => ht _ _ (e.injective.ne (r.map_adj h).ne)⟩,?_⟩
  change G.Adj a (t (e (r c)))
  rw [show e (r c) = 1 from Equiv.swap_apply_left ..]
  exact h1

lemma triangles (hg : ∀ v, TriangleAt G v) (hh : ∀ w, TriangleAt H w) :
    ∀ z, TriangleAt (graph G H a c) z := by
  rintro (x|x)
  · obtain ⟨u,v,h1,h2,h3⟩ := hg x
    exact ⟨.inl u,.inl v,Or.inl h1,Or.inl h2,Or.inl h3⟩
  · obtain ⟨u,v,h1,h2,h3⟩ := hh x
    exact ⟨.inr u,.inr v,Or.inl h1,Or.inl h2,Or.inl h3⟩

private theorem filler (m : ℕ) (hm : 5 ≤ m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      Fintype.card W = m ∧ Extensible H ∧ Nonempty (H →g (⊤ : SimpleGraph (Fin 3))) := by
  let K := (⊤ : SimpleGraph (Fin 3))
  have hd (v : Fin 3) : (K.neighborSet v).ncard ≤ 2 := by
    have he := Set.ncard_compl (s := ({v} : Set (Fin 3)))
    simp [K,he]
  have hg : Extensible K :=
    ⟨connected_top,fun v => by
      fin_cases v
      · exact ⟨1,2,by decide,by decide,by decide⟩
      · exact ⟨0,2,by decide,by decide,by decide⟩
      · exact ⟨0,1,by decide,by decide,by decide⟩,
     fun x => (hd x).trans (by decide),0,hd 0⟩
  obtain ⟨U,i,j,H,hN,hE,hR⟩ := hg.pad (m-3) (by omega)
  obtain ⟨_,r,-⟩ := hR.maps
  rw [Fintype.card_fin] at hN
  exact ⟨U,i,j,H,by omega,hE,⟨r⟩⟩

variable [Fintype V] [Fintype W]

lemma degree (hg : DegLE G 4) (hh : DegLE H 4)
    (ha : (G.neighborSet a).ncard ≤ 3) (hc : (H.neighborSet c).ncard ≤ 3) :
    DegLE (graph G H a c) 4 := by
  apply Board.test_degree
  · rintro (x|x)
    · rw [neighborSet_sum_inl]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (hg x)
    · rw [neighborSet_sum_inr]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (hh x)
  · rw [neighborSet_sum_inl]
    exact (Set.ncard_image_le (Set.toFinite _)).trans ha
  · rw [neighborSet_sum_inr]
    exact (Set.ncard_image_le (Set.toFinite _)).trans hc

lemma joined (hg : DegLE (G ⊔ edge a b) 4) (hh : DegLE H 4)
    (ha : (G.neighborSet a).ncard ≤ 2) (hc : (H.neighborSet c).ncard ≤ 3) :
    DegLE (graph G H a c ⊔ edge (.inl a) (.inl b)) 4 := by
  have ht : (G ⊔ edge a b).neighborSet a ⊆ insert b (G.neighborSet a) := by
    rintro x (h|h)
    · exact Or.inr h
    rcases (edge_adj ..).mp h with ⟨⟨_,rfl⟩ | ⟨rfl,rfl⟩,hne⟩
    · exact Or.inl rfl
    · exact (hne rfl).elim
  have hd : ((G ⊔ edge a b).neighborSet a).ncard ≤ 3 :=
    (Set.ncard_le_ncard ht).trans ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ha 1))
  refine DegLE.mono ?_ (degree hg hh hd hc)
  rintro x y ((h|h)|h)
  · left
    cases x <;> cases y
    · exact Or.inl h
    · simp at h
    · simp at h
    · exact h
  · exact Or.inr h
  · rcases (edge_adj ..).mp h with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,hne⟩
    · exact Or.inl (Or.inr ((edge_adj ..).mpr
        ⟨.inl ⟨rfl,rfl⟩,fun e => hne (congrArg Sum.inl e)⟩))
    · exact Or.inl (Or.inr ((edge_adj ..).mpr
        ⟨.inr ⟨rfl,rfl⟩,fun e => hne (congrArg Sum.inl e)⟩))

lemma old_degree (hc : a ≠ b) :
    ((graph G H a c).neighborSet (.inl b)).ncard ≤ (G.neighborSet b).ncard := by
  have hsub : (graph G H a c).neighborSet (.inl b) ⊆ (G.sum H).neighborSet (.inl b) := by
    rintro y (h|h)
    · exact h
    rcases (edge_adj ..).mp h with ⟨⟨e,_⟩ | ⟨e,_⟩,_⟩
    · exact (hc (Sum.inl.inj e.symm)).elim
    · cases e
  apply (Set.ncard_le_ncard hsub).trans
  rw [neighborSet_sum_inl]
  exact Set.ncard_image_le (Set.toFinite _)

lemma left_degree (ha : (G.neighborSet a).ncard ≤ 2) :
    ((graph G H a c).neighborSet (.inl a)).ncard ≤ 3 := by
  have hsub : (graph G H a c).neighborSet (.inl a) ⊆
      insert (.inr c) ((G.sum H).neighborSet (.inl a)) := by
    rintro y (h|h)
    · exact Or.inr h
    rcases (edge_adj ..).mp h with ⟨⟨_,rfl⟩ | ⟨e,_⟩,_⟩
    · exact Or.inl rfl
    · cases e
  apply (Set.ncard_le_ncard hsub).trans
  rw [neighborSet_sum_inl]
  exact (Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right ((Set.ncard_image_le (Set.toFinite _)).trans ha) 1)

theorem pad (h : G.Connected) (ht : ∀ v, TriangleAt G v) (ha : (G.neighborSet a).ncard ≤ 2)
    (hne : a ≠ b) (hj : DegLE (G ⊔ edge a b) 4) (N : ℕ) (hN : Fintype.card V + 5 ≤ N) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (K : SimpleGraph U)
      (i : G →g K) (r : K →g G), Function.LeftInverse r i ∧
      Fintype.card U = N ∧ K.Connected ∧ (∀ x, TriangleAt K x) ∧
      DegLE (K ⊔ edge (i a) (i b)) 4 ∧ (K.neighborSet (i a)).ncard ≤ 3 ∧
      (K.neighborSet (i b)).ncard ≤ (G.neighborSet b).ncard := by
  classical
  obtain ⟨Z,f,d,Y,hZ,hE,⟨q⟩⟩ := filler (N-Fintype.card V) (by omega)
  obtain ⟨v,hv⟩ := hE.tip
  obtain ⟨g,hg⟩ := colored (ht a) q v
  obtain ⟨r,hr⟩ := map_back g hg
  refine ⟨_,inferInstance,inferInstance,_,_,r,hr,?_,h.sum_sup_edge hE.connected,
    triangles ht hE.triangles,joined hj hE.degree ha (hv.trans (by decide)),left_degree ha,old_degree hne⟩
  rw [Fintype.card_sum]; omega

end Bridge
end FracDenom
