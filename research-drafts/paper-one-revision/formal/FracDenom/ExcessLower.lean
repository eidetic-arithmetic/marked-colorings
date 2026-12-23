/-
At the full order, spend the cycle budget on the switched graph
and the remaining vertices on a path. Only the original vertices
can have degree greater than two.
-/
import FracDenom.ThetaStrong

open SimpleGraph Finset
namespace FracDenom.Excess
open Theta PlanarEmbed

variable {V : Type} [Fintype V] {n N r : ℕ}

theorem count (K : SimpleGraph (V ⊕ Fin n)) (h : DegLE K 3)
    (hh : ∀ k, (K.neighborSet (.inr k)).ncard ≤ 2) :
    2*K.edgeSet.ncard ≤ 3*Fintype.card V+2*n := by
  classical
  rw [← coe_edgeFinset,Set.ncard_coe_finset,← sum_degrees_eq_twice_card_edges,Fintype.sum_sum_type]
  calc
    _ ≤ (∑ _ : V, 3) + ∑ _ : Fin n, 2 := by
      apply Nat.add_le_add <;> apply sum_le_sum <;> intro i _ <;>
        rw [← card_neighborSet_eq_degree,Set.fintypeCard_eq_ncard]
      · exact h _
      · exact hh i
    _ = _ := by simp [mul_comm]

theorem low [DecidableEq V] {K : SimpleGraph V} {x y : V} {p q : ℕ} {w : ℝ} (h : Output K x y w)
    (hq : 0 < q) (he : fracChromaticNumber (K ⊔ edge x y) = (p:ℝ)/q) :
    q < 4*(p-2*q) ∧ w ≤ Real.log q ∧ w - Real.log 4 ≤ Real.log (p-2*q : ℕ) := by
  have ht := h.rises
  rw [he] at ht
  have hi := (lt_div_iff₀ (by positivity : (0:ℝ) < q)).mp (sub_pos.mp ht)
  have hp : 9*q < 4*p := by exact_mod_cast (show 9*(q:ℝ)<4*p by linarith)
  have hc : q < 4*(p-2*q) := by omega
  have hm := h.denom (p:ℤ) q hq (by simpa using he)
  refine ⟨hc,hm,?_⟩
  have hx : (q:ℝ) ≤ 4*↑(p-2*q : ℕ) := by exact_mod_cast hc.le
  have hd : 0 < p-2*q := by omega
  have hl := hm.trans (Real.log_le_log (by positivity) hx)
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  linarith

theorem attain (hr : onset ≤ r) (hN : r ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (x y : W),
      Fintype.card W = N ∧ Output H x y (rate r) ∧
      TwoConnected H ∧ TwoConnected (H ⊔ edge x y) ∧
      2*H.edgeSet.ncard+2 ≤ 2*N+r ∧ 2*(H ⊔ edge x y).edgeSet.ncard+2 ≤ 2*N+r ∧
      ∀ p q : ℕ, 0 < q → fracChromaticNumber (H ⊔ edge x y) = (p:ℝ)/q →
        q < 4*(p-2*q) ∧ rate r ≤ Real.log q ∧ rate r - Real.log 4 ≤ Real.log (p-2*q : ℕ) := by
  obtain ⟨m,G,a,b,hm,h⟩ := source hr
  obtain ⟨U,u,d,K,i,j,hU,hk,hc⟩ := h.core
  rw [Fintype.card_fin] at hU
  let n := N-12*Fintype.card U
  have hn : 8 ≤ n := by unfold n; omega
  obtain ⟨t,ht,h'⟩ := hk.replace
  let H := Ear.graph (net K t) (i,8) (i,9) n
  let x : Ear.Vertex (Site U) n := .inl (point t i j)
  let y : Ear.Vertex (Site U) n := .inl (point t j i)
  have he : Output H x y (rate r) := h'.path rfl rfl i hn
  have hs : H ⊔ edge x y = Ear.graph (net (K ⊔ edge i j) t) (i,8) (i,9) n := by
    unfold H x y
    rw [← Ear.graph_join _ _ _ _ h'.ne,← net_join]
  have hh : 2*(H ⊔ edge x y).edgeSet.ncard+2 ≤ 2*N+r := by
    have h₂ := count (H ⊔ edge x y) he.degree (by
      rw [hs]
      intro k
      exact (Set.ncard_le_ncard (Ear.new_neighbors k)).trans
        ((Set.ncard_insert_le ..).trans (by simp)))
    rw [order] at h₂
    unfold n at h₂
    omega
  have hl := Set.ncard_le_ncard (edgeSet_mono (le_sup_left (a := H) (b := edge x y)))
  refine ⟨_,inferInstance,inferInstance,H,x,y,?_,he,retained hc (ht.mono le_sup_left) i hn,
    ?_,by omega,hh,fun _ _ hq e => low he hq e⟩
  · rw [Fintype.card_sum,order,Fintype.card_fin]; unfold n; omega
  rw [hs]; exact retained (hc.mono le_sup_left) ht i hn

end FracDenom.Excess
