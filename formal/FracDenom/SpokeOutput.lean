/-
One internal link switches the price. The detour uses every
spare vertex and preserves 2-connectivity in both settings.
-/
import FracDenom.SpokeCycle
import FracDenom.SpokeBounds
import FracDenom.SpokeDetour
import FracDenom.SpokePlane
import FracDenom.SpokeSurvive
import FracDenom.LadderOutput

open SimpleGraph
namespace FracDenom.Spokes
open Theta (TwoConnected Input NoBridge)

variable {V : Type} [Fintype V] [DecidableEq V]
    {h n : ℕ} {G : SimpleGraph V} {a c : V} {R : ℝ}

structure Output (h : ℕ) (G : SimpleGraph V) (o x y : V) (R : ℝ) : Prop where
  ne : x ≠ y
  missing : ¬ G.Adj x y
  off : Off (G ⊔ edge x y) o
  degree : Away (G ⊔ edge x y) o 5
  wide : ((6*h+1:ℕ) : ℕ∞) ≤ (G ⊔ edge x y).egirth
  loop : Two.Loop G (3*h)
  first : TwoConnected G
  second : TwoConnected (G ⊔ edge x y)
  before : fracChromaticNumber G = base h h
  rises : 0 < fracChromaticNumber (G ⊔ edge x y)-base h h
  small : 9*h*(fracChromaticNumber (G ⊔ edge x y)-base h h) ≤ 2*Real.exp (-R)

theorem construct [Fintype (G ⊔ edge a c).edgeSet] (hh : 0 < h) (t : Input G a c R)
    (hk : NoBridge G) (hn : 6*h+1 ≤ n) :
    ∃ (K : SimpleGraph (Ear.Vertex (Site (G ⊔ edge a c) h h) n)) (o x y : Ear.Vertex (Site (G ⊔ edge a c) h h) n),
      Output h K o x y R ∧
      fracChromaticNumber (K ⊔ edge x y) = fracChromaticNumber (graph (G ⊔ edge a c) h h) := by
  classical
  let _ : Nontrivial V := ⟨a,c,t.ne⟩
  let H := G ⊔ edge a c
  let l : H.edgeSet := ⟨s(a,c),Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,t.ne⟩)⟩
  have he : Excludes G l := Excludes.switch t.ne t.missing
  have hc := hk.connected a
  have hc' := hc.mono (show G ≤ H from le_sup_left)
  obtain ⟨j,ej⟩ := hc.preconnected.exists_adj_of_nontrivial a
  have e : H.Adj a j := Or.inl ej
  let x := left h h l
  let y := right h h l
  let A := opened h h l
  let T := graph H h h
  have heq : A ⊔ edge x y = T := restore h hh l
  have hxy : T.Adj x y := across hh l
  obtain ⟨u,hu⟩ := left_inner (m := h) hh l
  obtain ⟨v,hv⟩ := right_inner (m := h) hh l
  have hx : x ≠ hub := by unfold x; rw [hu]; simp [hub]
  have hy : y ≠ hub := by unfold y; rw [hv]; simp [hub]
  have hdx : (T.neighborSet x).ncard ≤ 2 := by
    unfold x; rw [hu]; exact (roads H h h).inner_degree _ u
  have hdy : (T.neighborSet y).ncard ≤ 2 := by
    unfold y; rw [hv]; exact (roads H h h).inner_degree _ v
  have hm : Ear.graph A x y n ⊔ edge (.inl x) (.inl y) = Ear.graph T x y n := by
    rw [← Ear.graph_join _ _ _ _ hxy.ne,heq]
  have ht : TwoConnected T := robust hc'
  have hs : Theta.Survives T := survives hc'
  have hA : Theta.Survives (A ⊔ edge x y) := by rw [heq]; exact hs
  have ho : 3 ≤ Fintype.card (Ear.Vertex (Site H h h) n) := by
    rw [Fintype.card_sum]; exact ht.order.trans (Nat.le_add_right ..)
  have hd : 2*(2*h+h) ≤ n+1 := by omega
  have hb : fracChromaticNumber (Ear.graph A x y n) = base h h :=
    (detour_price ej hh hd (he.equivalent hh hh ej) x y).trans
      ((threshold hh ej).mpr (by rw [three hh]; exact t.before))
  have hf : fracChromaticNumber (Ear.graph T x y n) = fracChromaticNumber T :=
    detour_price e hh hd (fun _ _ => Iff.rfl) x y
  obtain ⟨hl,hr⟩ := transfer hh e (sub_pos.mp t.rises)
  refine ⟨Ear.graph A x y n,.inl hub,.inl x,.inl y,?_,by rw [hm]; exact hf⟩
  refine ⟨fun hz => hxy.ne (Sum.inl.inj hz),
    fun hz => missing h h l ((Ear.old_iff (by omega)).mp hz),?_,?_,?_,
    walk_map (Ear.includeOld A x y n) (he.loop ej hh),
    (hA.detour ht.order hxy.ne n).full ho,?_,hb,?_,?_⟩ <;> rw [hm]
  · exact (planar t.plane hc' hh hh).ear hxy hx hy (by omega)
  · exact (degree t.degree (by decide)).ear (by decide) hdx hdy hxy.ne n
  · apply Ear.wide x y _ hn
    simpa only [show width h h = 6*h+1 by unfold width;omega] using girth H hh h
  · exact (Ear.survives hxy.ne ht.connected hs n).full ho
  · rw [hf]; exact hl
  rw [hf]; exact hr.trans (by linarith [t.small])

end FracDenom.Spokes
