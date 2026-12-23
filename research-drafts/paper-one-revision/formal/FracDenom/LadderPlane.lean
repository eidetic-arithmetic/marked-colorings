/-
Transfer the clipped edges of the three-path drawing unchanged.
The interiors of the vertex disks use the bilinear drawing instead.
-/
import FracDenom.LadderDraw
import FracDenom.LadderGirth
import FracDenom.ThetaPlane

open SimpleGraph
namespace FracDenom.Ladder
open PlanarEmbed PlanarDeg4Embed
open Theta (Pt Port Slots Assigned near_seg Apart radius choose_angles)

variable {D : ℕ} {V : Type} {G : SimpleGraph V} {t : Slots V} {f : V → Pt}
    {F : Site D V → Pt} {J : Theta.Site V → Pt} {ε : ℝ} {x y u v : Site D V} {a b : V} {r : Pt}

structure Layout (D : ℕ) (G : SimpleGraph V) (t : Slots V) (f : V → Pt)
    (F : Site D V → Pt) (J : Theta.Site V → Pt) (ε : ℝ) : Prop where
  outer : Theta.Layout G t f J ε
  cell : ∀ x, IsStraightLineEmbedding (block D) (fun i => F (x,i))
  bound : ∀ x i, distSq (f x) (F (x,i)) ≤ ε^2
  port : ∀ x y, F (point D t x y) = J (Theta.point t x y)

def Clip (D : ℕ) (F : Site D V → Pt) (t : Slots V) (x y : V) :=
  ClosedSeg (F (point D t x y)) (F (point D t y x))

namespace Layout
variable (h : Layout D G t f F J ε)
include h

theorem clips (a b : V) : Clip D F t a b = Theta.Clip J t a b := by
  rw [Clip,h.port,h.port]
  rfl

theorem touches (e : G.Adj a b) (hr : r ∈ Clip D F t a b) (hu : distSq (f u.1) r ≤ ε^2) :
    (u.1 = a ∧ r = F (point D t a b)) ∨ (u.1 = b ∧ r = F (point D t b a)) := by
  rw [h.clips] at hr
  rw [h.port,h.port]
  exact h.outer.touches e hr hu

theorem injective : Function.Injective F := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have h₁ := h.bound x i
  rw [he] at h₁
  have := h.outer.safe.solo h₁ (h.bound y j)
  subst y
  exact Prod.ext rfl ((h.cell x).1 he)

theorem local_segment (e : x.1 = y.1) (hr : r ∈ ClosedSeg (F x) (F y)) :
    distSq (f x.1) r ≤ ε^2 :=
  near_seg hr (h.bound x.1 x.2) (by rw [e]; exact h.bound y.1 y.2)

theorem no_third (e : (net D G t).Adj x y) (hu : u ≠ x) (hv : u ≠ y) :
    F u ∉ ClosedSeg (F x) (F y) := by
  intro he
  rcases edge_form e with ⟨a,b⟩|⟨a,b,d,rfl,rfl⟩
  · have hh := h.outer.safe.solo (h.local_segment a he) (h.bound u.1 u.2)
    obtain ⟨i,m⟩ := x
    obtain ⟨j,n⟩ := y
    obtain ⟨k,p⟩ := u
    change i = j at a
    change i = k at hh
    subst j k
    exact (h.cell i).2.1 m n p b (fun h => hu (by rw [h])) (fun h => hv (by rw [h])) he
  · rcases h.touches (u := u) d he (h.bound u.1 u.2) with ⟨_,e⟩|⟨_,e⟩
    · exact hu (h.injective e)
    · exact hv (h.injective e)

theorem clip_cell (e : G.Adj a b) (he : u.1 = v.1) (d : (net D G t).Adj u v)
    (ha : Apart (point D t a b) (point D t b a) u v) :
    Disjoint (Clip D F t a b) (ClosedSeg (F u) (F v)) := by
  apply Set.disjoint_left.mpr
  intro r hr hs
  rcases h.touches (u := u) e hr (h.local_segment he hs) with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact h.no_third d ha.1 ha.2.1 hs
  · exact h.no_third d ha.2.2.1 ha.2.2.2 hs

theorem no_cross (e : (net D G t).Adj x y) (d : (net D G t).Adj u v)
    (ha : Apart x y u v) :
    Disjoint (ClosedSeg (F x) (F y)) (ClosedSeg (F u) (F v)) := by
  rcases edge_form e with ⟨ex,ey⟩|⟨a,b,ea,rfl,rfl⟩ <;>
    rcases edge_form d with ⟨eu,ev⟩|⟨c,l,ec,rfl,rfl⟩
  · apply Set.disjoint_left.mpr
    intro r hr hs
    have hh := h.outer.safe.solo (h.local_segment ex hr) (h.local_segment eu hs)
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
    change r ∈ Clip D F t a b at hr
    change r ∈ Clip D F t c l at hs
    rw [h.clips] at hr hs
    rcases h.outer.separate_clips ea ec hr hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ha.1 rfl
    · exact ha.2.1 rfl

theorem drawing : IsStraightLineEmbedding (net D G t) F :=
  ⟨h.injective,fun _ _ _ => h.no_third,fun _ _ _ _ e d a b c l => h.no_cross e d ⟨a,b,c,l⟩⟩

end Layout

set_option maxHeartbeats 500000 in
theorem plane [Fintype V] (hD : 0 < D) (hp : IsPlanar G) (hd : DegLE G 4) :
    ∃ t : Slots V, Assigned G t ∧ ∃ F : Site D V → Pt,
      ∀ H : SimpleGraph V, H ≤ G → IsStraightLineEmbedding (net D H t) F := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨ε,hε⟩ := radius hf
  obtain ⟨θ,t,ht,hθ,he⟩ := choose_angles hf hd
  let S (x : V) (p : Port) := circlePt (f x) ε (θ x p)
  let J (z : Theta.Site V) := Theta.place (S z.1) z.2
  let F (z : Site D V) := place (S z.1) z.2
  have hJ : Theta.Layout G t f J ε := by
    refine ⟨hf,hε,fun x => ((hθ x).quad (f x) hε.pos).embedding,fun x i => ?_,?_⟩
    · exact Theta.disk (S := S x) (fun p => (distSq_circlePt ..).le) i
    · intro x y e
      change Theta.place (S x) (Theta.pin (t x y)) = _
      rw [Theta.at_corner,← he x y e]
  have h : Layout D G t f F J ε := by
    refine ⟨hJ,fun x => drawing (S := S x) hD ((hθ x).quad (f x) hε.pos),fun x i => ?_,?_⟩
    · exact disk hD (S := S x) (fun p => (distSq_circlePt ..).le) i
    · exact fun x y => (place_corner hD (S x) (t x y)).trans (Theta.at_corner (S x) (t x y)).symm
  have hg := h.drawing
  refine ⟨t,ht,F,fun H hu => ⟨hg.1,?_,?_⟩⟩
  · exact fun x y z e => hg.2.1 x y z (net_mono hu e)
  · exact fun x y u v e d => hg.2.2 x y u v (net_mono hu e) (net_mono hu d)

theorem planar [Fintype V] (hD : 0 < D) (hp : IsPlanar G) (hd : DegLE G 4) :
    ∃ t : Slots V, Assigned G t ∧ IsPlanar (net D G t) := by
  obtain ⟨t,ht,F,hF⟩ := plane hD hp hd
  exact ⟨t,ht,F,hF G le_rfl⟩

end FracDenom.Ladder
