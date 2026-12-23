/-
Adding a path permits every sufficiently large order. One more
edge may be drawn between the marks, without exceeding width three.
-/
import FracDenom.BalanceCarry
import FracDenom.GridLink

noncomputable section
open SimpleGraph
namespace FracDenom.Balance

variable {scl : ℕ}
open PlanarEmbed PlanarTileGrid Theta

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {a b c d : V} {n N : ℕ} {P : Rule}

structure Host (scl : ℕ) (P : Rule) (G : SimpleGraph V) (a b c d : V) : Prop where
  first : a ≠ b
  copy : a ≠ c
  other : b ≠ d
  third : a ≠ d
  missing : ¬ G.Adj a b
  plane : IsPlanar (G ⊔ edge a b)
  width : TreewidthLE (G ⊔ edge a b) 3
  degree : DegLE (G ⊔ edge a b) 78
  full : TwoConnected G
  joined : TwoConnected (G ⊔ edge a b)
  lists : RootLists scl P G a b c d

theorem Host.map (h : Host scl P G a b c d) (e : V ≃ W) :
    Host scl P (G.map e.toEmbedding) (e.toEmbedding a) (e.toEmbedding b)
      (e.toEmbedding c) (e.toEmbedding d) := by
  classical
  have he := map_sup_edge G e.toEmbedding h.first
  refine ⟨e.injective.ne h.first,e.injective.ne h.copy,e.injective.ne h.other,
    e.injective.ne h.third,
    fun g => h.missing (map_adj_apply.mp g),?_,?_,?_,h.full.map e,?_,h.lists.map e⟩
  · rw [← he]; exact isPlanar_map _ e.toEmbedding h.plane
  · rw [← he]; exact Halves.width_map h.width e
  · rw [← he]; exact DegLE.map e.toEmbedding h.degree
  rw [← he]; exact h.joined.map e

theorem RootLists.host (h : RootLists scl P G a b c d)
    (ha : a ≠ b) (hc : a ≠ c) (hd : b ≠ d) (h₃ : a ≠ d) (hm : ¬ G.Adj a b)
    (ho : 3 ≤ Fintype.card V) (hh : Survives G) (hp : IsPlanar (G ⊔ edge a b))
    (hw : TreewidthLE (G ⊔ edge a b) 3) (hg : DegLE G 75) (hs : Fintype.card V + 3 ≤ N) :
    ∃ (H : SimpleGraph (Fin N)) (x y z w : Fin N), Host scl P H x y z w := by
  let n := N - Fintype.card V
  have hn : 3 ≤ n := by unfold n; omega
  have he := (Seam.survive_mono hh (show G ≤ G ⊔ edge a b from le_sup_left)).detour ho ha n
  have eq : Fintype.card (Ear.Vertex V n) = N := by
    rw [Fintype.card_sum,Fintype.card_fin]; unfold n; omega
  have ho' : 3 ≤ Fintype.card (Ear.Vertex V n) := by omega
  have hj : (G ⊔ edge a b).Adj a b := .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ha⟩)
  have hb := hg.add_edge a b
  have t : Host scl P (Ear.graph G a b n) (.inl a) (.inl b) (.inl c) (.inl d) := by
    refine ⟨Sum.inl_injective.ne ha,Sum.inl_injective.ne hc,Sum.inl_injective.ne hd,
      Sum.inl_injective.ne h₃,      fun g => hm ((Ear.old_iff (by omega)).mp g),?_,?_,?_,he.full ho',
      (Seam.survive_mono he le_sup_left).full ho',h.pad hn⟩
    · rw [← Ear.graph_join _ _ _ _ ha]
      exact Ear.plane hp hj (by omega)
    · rw [← Ear.graph_join _ _ _ _ ha]
      exact Seam.ear_width hw hj (by decide) n
    rw [← Ear.graph_join _ _ _ _ ha]
    exact Seam.detour_degree (D := 76) (fun i => (hb i).trans (by decide)) n (hb a) (hb b)
  exact ⟨_,_,_,_,_,t.map (Fintype.equivFinOfCardEq eq)⟩


def faceCost (scl n : ℕ) := 4+7*n+unitFee scl*(7+21*n)+3

theorem Scheme.in_face [Supply scl] {x y z : Point} (f : Face x y z) (h : Scheme scl P n)
    (hN : faceCost scl n ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b c d : Fin N), Host scl P G a b c d := by
  obtain ⟨B,u,g,q⟩ := begin_at f
  obtain ⟨C,t⟩ := u.add
  obtain ⟨D,E,b,_,l,a⟩ := h.place.run t.one
  have hc := rim_complete u q t b l
  let s : Site D := ⟨x,b.inc.subset t.one.left⟩
  let R := requests s (rim scl x y z (center x y z) ++ E)
  have hB : B.pts.card = 3 := by
    rw [g]
    simp [f.ne,f.turn.ne,f.swap.turn.ne]
  have ho : 3 ≤ Fintype.card (Site D) := by
    rw [Fintype.card_coe,← hB]
    exact Finset.card_le_card ((t.inc.trans b.inc).subset)
  obtain ⟨W,i,H,k,p⟩ := batch_aux R.length ⊥ R ho (hc.fits.proper s) le_rfl
  have d := root_lists u t b.inc a b.fits s p
  have e (r v : Point) (hr : r ∈ C.pts) (hv : v ∈ C.pts) (hne : r ≠ v) :
      project s r ≠ project s v := by
    rw [Ne,proj_eq _ _ (b.inc.subset hv),project_val _ (b.inc.subset hr)]
    exact hne
  have xy := e _ _ t.one.left t.one.mid f.ne
  have xz := e _ _ t.one.left (t.inc.subset u.right) f.turn.ne
  have xw := e _ _ t.one.left t.one.right f.one.turn.ne
  have yw := e _ _ t.one.mid t.one.right f.one.swap.turn.ne
  have he : (frame D).Adj (project s x) (project s y) := by
    refine ⟨xy,?_⟩
    rw [project_val _ (b.inc.subset t.one.left),project_val _ (b.inc.subset t.one.mid)]
    exact b.inc.keep (t.one.holds (.inl rfl) (.inr (.inl rfl)))
  obtain ⟨h₁,h₂,h₃⟩ := hc.layout s p he
  refine d.host (k.injective.ne xy) (k.injective.ne xz) (k.injective.ne yw)
    (k.injective.ne xw)     (fun h => (p.reflect h).elim) p.order h₁ h₂ h₃ (hc.degree s p) ?_
  have ce : C.pts.card ≤ 4 := by
    rw [t.eq]
    exact (Finset.card_insert_le ..).trans (by omega)
  have co := p.cost
  have hl : R.length = 7 + E.length := by
    unfold R requests
    rw [List.length_map,List.length_append]
    rfl
  rw [Fintype.card_coe,hl] at co
  have := b.count
  have h₁ := b.length
  have h₂ := Nat.mul_le_mul_left (unitFee scl) (show R.length ≤ 7+21*n by omega)
  rw [hl] at h₂
  unfold faceCost at hN
  omega

theorem Scheme.host [Supply scl] (h : Scheme scl P n) (hN : faceCost scl n ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b c d : Fin N), Host scl P G a b c d :=
  h.in_face start hN

theorem Draw.in_face {x y z : Point} (f : Face x y z) (h : Draw P n)
    (hN : 11718 + 35140*n ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b c d : Fin N), Host 32 P G a b c d := by
  apply h.on_scale.in_face f
  simp [faceCost,unitFee]
  omega

theorem Draw.host (h : Draw P n) (hN : 11718 + 35140*n ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b c d : Fin N), Host 32 P G a b c d :=
  h.in_face start hN

end FracDenom.Balance
