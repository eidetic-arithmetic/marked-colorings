/-
A single slot assignment and straight-line drawing serve every
spanning subgraph, including one-edge deletions.
-/
import FracDenom.ThetaLayout
import FracDenom.ThetaStructure

open SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed PlanarDeg4Embed

variable {V : Type} {G : SimpleGraph V} {t : Slots V} {f : V → Pt} {F : Site V → Pt}
    {ε : ℝ} {x y u v : Site V} {a b : V} {r : Pt}

theorem edge_form (e : (net G t).Adj x y) :
    (x.1 = y.1 ∧ block.Adj x.2 y.2) ∨
      (∃ a b, G.Adj a b ∧ x = point t a b ∧ y = point t b a) := by
  rcases e with h|⟨e,he,hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨_,_,e,Prod.ext rfl he,Prod.ext rfl hf⟩

namespace Layout
variable (h : Layout G t f F ε)
include h

theorem local_segment (e : x.1 = y.1) (hr : r ∈ ClosedSeg (F x) (F y)) :
    distSq (f x.1) r ≤ ε^2 :=
  near_seg hr (h.bound x.1 x.2) (by rw [e]; exact h.bound y.1 y.2)

theorem no_third (e : (net G t).Adj x y) (hu : u ≠ x) (hv : u ≠ y) :
    F u ∉ ClosedSeg (F x) (F y) := by
  intro he
  rcases edge_form e with ⟨a,b⟩|⟨a,b,d,rfl,rfl⟩
  · have hh := h.safe.solo (h.local_segment a he) (h.bound u.1 u.2)
    obtain ⟨i,m⟩ := x
    obtain ⟨j,n⟩ := y
    obtain ⟨k,p⟩ := u
    change i = j at a
    change i = k at hh
    subst j k
    exact (h.cell i).2.1 m n p b (fun h => hu (by rw [h])) (fun h => hv (by rw [h])) he
  · rcases h.touches d he (h.bound u.1 u.2) with ⟨_,e⟩|⟨_,e⟩
    · exact hu (h.injective e)
    · exact hv (h.injective e)

theorem clip_cell (e : G.Adj a b) (he : u.1 = v.1) (d : (net G t).Adj u v)
    (ha : Apart (point t a b) (point t b a) u v) :
    Disjoint (Clip F t a b) (ClosedSeg (F u) (F v)) := by
  apply Set.disjoint_left.mpr
  intro r hr hs
  rcases h.touches e hr (h.local_segment he hs) with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact h.no_third d ha.1 ha.2.1 hs
  · exact h.no_third d ha.2.2.1 ha.2.2.2 hs

theorem no_cross (e : (net G t).Adj x y) (d : (net G t).Adj u v)
    (ha : Apart x y u v) :
    Disjoint (ClosedSeg (F x) (F y)) (ClosedSeg (F u) (F v)) := by
  rcases edge_form e with ⟨ex,ey⟩|⟨a,b,ea,rfl,rfl⟩ <;>
    rcases edge_form d with ⟨eu,ev⟩|⟨c,l,ec,rfl,rfl⟩
  · apply Set.disjoint_left.mpr
    intro r hr hs
    have hh := h.safe.solo (h.local_segment ex hr) (h.local_segment eu hs)
    obtain ⟨i,m⟩ := x
    obtain ⟨j,n⟩ := y
    obtain ⟨k,p⟩ := u
    obtain ⟨z,q⟩ := v
    change i = j at ex
    change k = z at eu
    change i = k at hh
    subst j z k
    exact Set.disjoint_left.mp ((h.cell i).2.2 m n p q ey ev
      (fun he => ha.1 (by rw [he])) (fun he => ha.2.1 (by rw [he]))
      (fun he => ha.2.2.1 (by rw [he])) (fun he => ha.2.2.2 (by rw [he]))) hr hs
  · exact (h.clip_cell ec ex e ha.flip).symm
  · exact h.clip_cell ea eu d ha
  · apply Set.disjoint_left.mpr
    intro r hr hs
    rcases h.separate_clips ea ec hr hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ha.1 rfl
    · exact ha.2.1 rfl

theorem drawing : IsStraightLineEmbedding (net G t) F :=
  ⟨h.injective,fun _ _ _ => h.no_third,fun _ _ _ _ e d a b c l => h.no_cross e d ⟨a,b,c,l⟩⟩

end Layout

theorem plane [Fintype V] (hp : IsPlanar G) (hd : DegLE G 4) :
    ∃ t : Slots V, Assigned G t ∧ ∃ F : Site V → Pt,
      ∀ H : SimpleGraph V, H ≤ G → IsStraightLineEmbedding (net H t) F := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨ε,hε⟩ := radius hf
  obtain ⟨θ,t,ht,hθ,he⟩ := choose_angles hf hd
  let S (x : V) (p : Port) := circlePt (f x) ε (θ x p)
  let F (z : Site V) := place (S z.1) z.2
  have h : Layout G t f F ε := by
    refine ⟨hf,hε,fun x => ((hθ x).quad (f x) hε.pos).embedding,fun x i => ?_,?_⟩
    · exact disk (S := S x) (fun p => (distSq_circlePt ..).le) i
    · intro x y e
      change place (S x) (pin (t x y)) = _
      rw [at_corner,← he x y e]
  have hg := h.drawing
  refine ⟨t,ht,F,fun H hu => ⟨hg.1,?_,?_⟩⟩
  · exact fun x y z e => hg.2.1 x y z (net_mono hu e)
  · exact fun x y u v e d => hg.2.2 x y u v (net_mono hu e) (net_mono hu d)

theorem planar [Fintype V] (hp : IsPlanar G) (hd : DegLE G 4) :
    ∃ t : Slots V, Assigned G t ∧ IsPlanar (net G t) := by
  obtain ⟨t,ht,F,hF⟩ := plane hp hd
  exact ⟨t,ht,F,hF G le_rfl⟩

end FracDenom.Theta
