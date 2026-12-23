/-
An arbitrary number of spare vertices, all used in one path of
the switch. The same path works in both settings.
-/
import FracDenom.EarPlane
import FracDenom.EarConnect
import FracDenom.EarDegree
import FracDenom.EarReturn
import FracDenom.EarGirth

open SimpleGraph
namespace FracDenom.Theta

variable {V : Type} {G : SimpleGraph V} {a b : V} {t : Slots V} {r : ℝ} {n : ℕ}

theorem NoBridge.connected (h : NoBridge G) (a : V) : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨a,fun y => h a a (G.Reachable a) (fun _ _ e _ hp => hp.trans e.reachable)
    a y .rfl⟩

structure TwoConnected [Fintype V] (G : SimpleGraph V) : Prop where
  order : 3 ≤ Fintype.card V
  connected : G.Connected
  delete : ∀ z, (G.induce {x | x ≠ z}).Connected

variable [Fintype V]

theorem retained (h : NoBridge G) (ht : Assigned G t) (v : V) (hn : 8 ≤ n) :
    TwoConnected (Ear.graph (net G t) (v,8) (v,9) n) := by
  have he : (net G t).Adj (v,8) (v,9) := local_iff.mpr (by decide)
  have hc := connected (h.connected v) t
  have hc' := Ear.connected he.ne hc n
  have hs := Ear.survives he.ne hc (survives h ht) n
  have hne := ((Ear.includeOld _ (v,8) (v,9) n).map_adj he).ne
  let _ : Nontrivial (Ear.Vertex (Site V) n) := ⟨_,_,hne⟩
  refine ⟨by rw [Fintype.card_sum,Fintype.card_fin]; omega,hc',fun z => ?_⟩
  obtain ⟨x,hx⟩ := hc'.preconnected.exists_adj_of_nontrivial z
  exact hs.connected hx

variable [DecidableEq V]

theorem Output.path {x y : Site V} (h : Output (net G t) x y r)
    (he : x = point t a b) (hf : y = point t b a) (v : V) (hn : 8 ≤ n) :
    Output (Ear.graph (net G t) (v,8) (v,9) n) (.inl x) (.inl y) r := by
  subst x y
  let K := net (G ⊔ edge a b) t
  have hK : K = net G t ⊔ edge (point t a b) (point t b a) := net_join G t a b
  have hj : K.Adj (v,8) (v,9) := local_iff.mpr (by decide)
  have hd : DegLE K 3 := hK.symm ▸ h.degree
  have hw : 8 ≤ K.egirth := by rw [hK]; exact h.wide
  have hm : Ear.graph (net G t) (v,8) (v,9) n ⊔
      edge (.inl (point t a b)) (.inl (point t b a)) = Ear.graph K (v,8) (v,9) n := by
    rw [hK,Ear.graph_join _ _ _ _ h.ne]
  have hr : fracChromaticNumber (Ear.graph K (v,8) (v,9) n) = fracChromaticNumber
      (net G t ⊔ edge (point t a b) (point t b a)) := by
    rw [← hK]
    exact (Ear.returns (G ⊔ edge a b) t v (by omega)).chi
  refine ⟨fun e => h.ne (Sum.inl.inj e),fun e => h.missing ((Ear.old_iff (by omega)).mp e),
    ?_,?_,?_,(Ear.returns G t v (by omega)).chi.trans h.before,?_,?_⟩ <;> rw [hm]
  · exact Ear.plane (by rw [hK]; exact h.plane) hj (by omega)
  · exact Ear.degree n hd hj.ne (Ear.spare _ _ _ _ (.inl rfl)) (Ear.spare _ _ _ _ (.inr rfl))
  · have he := Ear.wide (g := 8) (G := K) (v,8) (v,9) (by simpa using hw) hn
    simpa using he
  · rw [hr]; exact h.rises
  · rw [hr]; exact h.small

theorem Input.path (h : Input G a b r) (hc : NoBridge G) (hn : 8 ≤ n) :
    ∃ (H : SimpleGraph (Ear.Vertex (Site V) n)) (x y : Ear.Vertex (Site V) n),
      Output H x y r ∧ TwoConnected H ∧ TwoConnected (H ⊔ edge x y) := by
  obtain ⟨t,ht,h'⟩ := h.replace
  refine ⟨_,_,_,h'.path rfl rfl a hn,retained hc (ht.mono le_sup_left) a hn,?_⟩
  rw [← Ear.graph_join _ _ _ _ h'.ne,← net_join]
  exact retained (hc.mono le_sup_left) ht a hn

end FracDenom.Theta
