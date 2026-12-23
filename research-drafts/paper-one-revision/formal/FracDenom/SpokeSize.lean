/-
One order budget pays for either of two adjacent path lengths.
The choice between them can be made on the unpadded graph.
-/
import FracDenom.SpokeTransport
import FracDenom.SpokeProduct

open SimpleGraph
namespace FracDenom.Spokes
open Theta (Input NoBridge)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {a c : V}
    {h j N : ℕ} {R : ℝ}

theorem count_aux (hd : DegLE G 4) :
    G.edgeSet.ncard ≤ 2*Fintype.card V := by
  classical
  have hm : 2*G.edgeSet.ncard ≤ 4*Fintype.card V := by
    rw [← coe_edgeFinset,Set.ncard_coe_finset,← sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _ : V, 4 := Finset.sum_le_sum fun i _ => by
        rw [← card_neighborSet_eq_degree,Set.fintypeCard_eq_ncard]; exact hd _
      _ = _ := by simp [mul_comm]
  omega

theorem room [Fintype G.edgeSet] (hd : DegLE G 4) (hh : 0 < h)
    (hn : (12*Fintype.card V+12)*h ≤ N) :
    Fintype.card (Site G h h) + (6*h+1) ≤ N := by
  have hs : G.edgeFinset.card ≤ 2*Fintype.card V := by
    rw [edgeFinset_card,Set.fintypeCard_eq_ncard];exact count_aux hd
  have he := Nat.mul_le_mul_left (2*h) hs
  rw [size h hh]
  nlinarith

variable [DecidableEq V]

theorem budget [Fintype (G ⊔ edge a c).edgeSet] (hh : 0 < h)
    (t : Input G a c R) (hk : NoBridge G) (hn : (12*Fintype.card V+12)*h ≤ N) :
    ∃ (K : SimpleGraph (Fin N)) (o x y : Fin N),
      Output h K o x y R ∧
      fracChromaticNumber (K ⊔ edge x y) = fracChromaticNumber (graph (G ⊔ edge a c) h h) := by
  classical
  let n := N-Fintype.card (Site (G ⊔ edge a c) h h)
  have hu := room t.degree hh hn
  obtain ⟨K,o,x,y,hK,hp⟩ := construct (n := n) hh t hk (by unfold n;omega)
  have ho : Fintype.card (Ear.Vertex (Site (G ⊔ edge a c) h h) n) = N := by
    rw [Fintype.card_sum,Fintype.card_fin]; unfold n;omega
  let f := Fintype.equivFinOfCardEq ho
  refine ⟨_,_,_,_,hK.map f,?_⟩
  have hm : (K ⊔ edge x y).map f.toEmbedding = K.map f.toEmbedding ⊔ edge (f x) (f y) :=
    map_sup_edge _ _ hK.ne
  rw [← hm,(Ladder.renumber (K ⊔ edge x y) f).chi,hp]

theorem choose_length [Fintype (G ⊔ edge a c).edgeSet] (hh : 0 < h)
    (t : Input G a c R) (hk : NoBridge G) (hn : (12*Fintype.card V+12)*(h+1) ≤ N) :
    ∃ (j : ℕ) (K : SimpleGraph (Fin N)) (o x y : Fin N),
      (j = h ∨ j = h+1) ∧ Output j K o x y R ∧ Large (K ⊔ edge x y) R ∧
      (j:ℝ) ≤ 1/(fracChromaticNumber (K ⊔ edge x y)-2) := by
  let H := G ⊔ edge a c
  have e : H.Adj a c := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,t.ne⟩)
  have hl : ∃ j : ℕ, (j = h ∨ j = h+1) ∧ Large (graph H j j) R := by
    rcases consecutive e hh (sub_pos.mp t.rises) t.small with x|x
    · exact ⟨h,Or.inl rfl,x⟩
    exact ⟨h+1,Or.inr rfl,x⟩
  obtain ⟨j,hj,hx⟩ := hl
  have hp : 0 < j := by omega
  have hN := (Nat.mul_le_mul_left (12*Fintype.card V+12) (show j ≤ h+1 by omega)).trans hn
  obtain ⟨K,o,x,y,hK,he⟩ := budget hp t hk hN
  refine ⟨j,K,o,x,y,hj,hK,?_,?_⟩
  · unfold Large;rw [he];exact hx
  rw [he];exact near_three e hp (sub_pos.mp t.rises).le

theorem start (hN : Theta.onset ≤ N/h) (hh : 0 < h) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (K : SimpleGraph U) (x y : U),
      Input K x y (Theta.rate (N/h)) ∧ NoBridge K ∧ (12*Fintype.card U+12)*h ≤ N := by
  obtain ⟨m,G,a,b,hm,t⟩ := Theta.source hN
  obtain ⟨U,u,d,K,x,y,hU,hk,hc⟩ := t.core
  rw [Fintype.card_fin] at hU
  exact ⟨U,u,d,K,x,y,hk,hc,(Nat.le_div_iff_mul_le hh).mp (by omega)⟩

end FracDenom.Spokes
