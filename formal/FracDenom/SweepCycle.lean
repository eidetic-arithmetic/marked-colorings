/-
An edge carrying a nonzero circulation cannot be a bridge of
the support. Each distinct side label therefore costs a cycle.
-/
import FracDenom.SweepCount

open SimpleGraph Finset
namespace FracDenom.Sweep

variable {V E : Type} {G : SimpleGraph V} {A : Arrows V E}

def ends (A : Arrows V E) (e : E) := s(A.l e,A.r e)

structure Listed (G : SimpleGraph V) (A : Arrows V E) : Prop where
  adj : ∀ e, G.Adj (A.l e) (A.r e)
  unique : Function.Injective (ends A)

variable [Fintype V] [Fintype E]

theorem contains_cycle (ha : Listed G A) (w : E → ℤ) (hw : Closed A w)
    {e : E} (he : w e ≠ 0) {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) :
    g ≤ (univ.filter fun i => w i ≠ 0).card := by
  classical
  let S := (univ.filter fun i => w i ≠ 0)
  let U := S.image (ends A)
  let H := fromEdgeSet (U : Set (Sym2 V))
  have hadj (j) (hj : w j ≠ 0) : H.Adj (A.l j) (A.r j) :=
    (fromEdgeSet_adj _).mpr ⟨mem_image_of_mem (ends A) (mem_filter.mpr ⟨mem_univ _,hj⟩),
      (ha.adj j).ne⟩
  have hle : H ≤ G := by
    intro i j hij
    obtain ⟨f,_,hf⟩ := mem_image.mp (show s(i,j) ∈ U from ((fromEdgeSet_adj _).mp hij).1)
    change s(i,j) ∈ G.edgeSet
    rw [← hf]
    exact ha.adj f
  have hcard : H.edgeFinset.card ≤ S.card := by
    apply le_trans (b := U.card) _ card_image_le
    apply card_le_card
    intro z hz
    rw [mem_edgeFinset,show H = fromEdgeSet U from rfl,edgeSet_fromEdgeSet] at hz
    exact hz.1
  have hcy : ¬H.IsAcyclic := by
    intro hf
    have hb := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hf (hadj _ he))
    let J := H.deleteEdges {ends A e}
    let P (v : V) := J.Reachable (A.l e) v
    have h₁ : P (A.l e) := Reachable.rfl
    have h₂ : ¬P (A.r e) := hb
    have hz : ∀ j ∈ (univ : Finset E), j ≠ e → signed A P w j = 0 := by
      intro j _ hn
      by_cases hj : w j = 0
      · simp [signed,hj]
      have hh : J.Adj (A.l j) (A.r j) := deleteEdges_adj.mpr ⟨hadj j hj,ha.unique.ne hn⟩
      have hp : P (A.l j) ↔ P (A.r j) :=
        ⟨fun h => Reachable.trans h hh.reachable,fun h => Reachable.trans h hh.symm.reachable⟩
      by_cases hx : P (A.r j) <;> simp [signed,hp,hx]
    have ht := no_flux A hw P
    rw [sum_eq_single e hz (by simp)] at ht
    simp [signed,h₁,h₂,he] at ht
  unfold IsAcyclic at hcy
  push Not at hcy
  obtain ⟨v,p,hp⟩ := hcy
  have hu := (hg.trans (egirth_anti hle)).trans hp.egirth_le_length
  exact (ENat.natCast_le_natCast.mp hu).trans (hp.isTrail.length_le_card_edgeFinset.trans hcard)

theorem cycles (ha : Listed G A) (B : Bank A) (hc : ∀ z, Closed A (B.jump z))
    (o : V) {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (he : Fintype.card V ≤ Fintype.card E) :
    g * (Fintype.card E + 2 - Fintype.card V) ≤ 2 * Fintype.card E := by
  apply B.girth o he
  intro z hz
  obtain ⟨e,hh⟩ := B.occurs.mp hz
  exact contains_cycle ha _ (hc z) hh hg

end FracDenom.Sweep
