/-
The linear factor for raising the base, and the palette at any fold,
including folds with spare symbols.
-/
import FracDenom.Cone

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
noncomputable section
variable {V Ω I : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {s n b k t D : ℕ} (l : ℕ)

lemma slots_eq (v : V) : PortChain.slots G v = (G.neighborSet v).ncard := by
  classical
  unfold PortChain.slots
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  congr 1
  exact Subsingleton.elim _ _

theorem covered_three (h : ∀ v, TriangleAt G v) : Covered G 3 := by
  intro v
  obtain ⟨u,w,hu,hw,he⟩ := h v
  refine ⟨{v,u,w},by simp,?_,?_⟩
  · simp [hu.ne,hw.ne,he.ne]
  · simp [SimpleGraph.isClique_insert,hu,hw,he]

lemma Covered.triangle {G : SimpleGraph V} (h : Covered G b) (hb : 3 ≤ b) (v : V) :
    TriangleAt G v := by
  obtain ⟨K,hv,hc,ht⟩ := h v
  have h1 : 0 < (K.erase v).card := by rw [card_erase_of_mem hv,hc]; omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp h1
  have h2 : 0 < ((K.erase v).erase u).card := by
    rw [card_erase_of_mem hu,card_erase_of_mem hv,hc]; omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp h2
  obtain ⟨hwu,hw⟩ := mem_erase.mp hw
  obtain ⟨huv,hu⟩ := mem_erase.mp hu
  obtain ⟨hwv,hw⟩ := mem_erase.mp hw
  exact ⟨u,w,ht hv hu huv.symm,ht hv hw hwv.symm,ht hu hw hwu.symm⟩

namespace Cone

lemma old_degree (v : V) :
    PortChain.slots (graph G l) (.inl v) ≤ PortChain.slots G v + l := by
  rw [slots_eq,slots_eq]
  have sub : (graph G l).neighborSet (.inl v) ⊆
      Sum.inl '' G.neighborSet v ∪ Sum.inr '' (Set.univ : Set (Fin l)) := by
    rintro (w|i) hw
    · exact Or.inl ⟨w,hw,rfl⟩
    · exact Or.inr ⟨i,Set.mem_univ _,rfl⟩
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]; simp

lemma new_degree (i : Fin l) :
    PortChain.slots (graph G l) (.inr i) ≤ Fintype.card V + l := by
  rw [slots_eq]
  simpa using Set.ncard_le_ncard (Set.subset_univ ((graph G l).neighborSet (.inr i)))

theorem card_le (hd : DegLE G D) :
    Fintype.card (Square.Vertex (graph G l) k t) ≤ (k+t) *
      ((D + 1 + 2*l) * Fintype.card V + l*(l+1)) := by
  have hleft : ∑ v : V, (PortChain.slots (graph G l) (.inl v)+1) ≤
      Fintype.card V * (D+l+1) := by
    rw [← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    apply Finset.sum_le_sum; intro v _
    have h := old_degree G l v
    rw [slots_eq G] at h
    have := hd v
    omega
  have hright : ∑ i : Fin l, (PortChain.slots (graph G l) (.inr i)+1) ≤
      l * (Fintype.card V+l+1) := by
    simpa using (Finset.sum_le_sum (s := (univ : Finset (Fin l)))
      (f := fun i => PortChain.slots (graph G l) (.inr i)+1)
      (g := fun _ => Fintype.card V+l+1) fun i _ => Nat.succ_le_succ (new_degree G l i))
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Fintype.card_fin]
  rw [mul_comm _ (k+t)]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add hleft hright).trans_eq (by ring))

def liftFold (f : Fold G Ω s) : Fold (graph G l) (Ω ⊕ (Fin l × Fin s)) s where
  colors
    | .inl v => (f.colors v).map Function.Embedding.inl
    | .inr i => univ.map ⟨fun j => Sum.inr (i,j),fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩
  size := by
    rintro (v|i) <;> simp [f.size]
  separate := by
    rintro (v|i) (w|j) h
    · exact (Finset.disjoint_map _).mpr (f.separate h)
    · simp [Finset.disjoint_left]
    · simp [Finset.disjoint_left]
    · change i ≠ j at h
      rw [Finset.disjoint_left]
      intro c hc hd
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hc
      obtain ⟨b,_,he⟩ := Finset.mem_map.mp hd
      exact h (congrArg Prod.fst (Sum.inr.inj he.symm))

theorem lift_occurs {a : V} {u : I → V} {z : I → ℕ} (h : Occurs G a u s n z) :
    Occurs (graph G l) (.inl a) (Sum.inl ∘ u) s (n+l*s) z := by
  obtain ⟨Ω,j,j',f,rfl,hf⟩ := h
  refine ⟨_,inferInstance,inferInstance,liftFold G l f,by simp,fun i => ?_⟩
  simp only [Function.comp_apply,Fold.joint,liftFold,← Finset.map_inter,card_map]
  exact hf i

end Cone
end
end FracDenom
