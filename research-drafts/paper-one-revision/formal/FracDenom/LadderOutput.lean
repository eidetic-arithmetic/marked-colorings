/-
Keep both exact odd girths and the ordinary girth bound through
padding and final renumbering. The before and after settings use
one common vertex set and a single distinguished nonedge.
-/
import FracDenom.LadderEar
import FracDenom.LadderRatio
import FracDenom.LadderOdd
import FracDenom.LadderPlane
import FracDenom.ThetaStrong

open SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned NoBridge TwoConnected Input)
open PlanarEmbed PlanarTileGrid

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {m D n : ℕ} {R : ℝ}
    {a b : V} {t : Slots V}

theorem back (h : Retracts G H) (hg : Two.First G m) : Two.First H m := by
  obtain ⟨i,r,_⟩ := h.maps
  obtain ⟨x,p,hp⟩ := hg.1
  refine ⟨⟨_,p.map i,by rw [Walk.length_map,hp]⟩,?_⟩
  rintro k ⟨y,q,hq⟩
  exact hg.2 k ⟨_,q.map r,by rw [Walk.length_map,hq]⟩

theorem renumber (G : SimpleGraph V) (e : V ≃ W) : Retracts G (G.map e.toEmbedding) := by
  let i : G →g G.map e.toEmbedding :=
    ⟨e,fun h => (map_adj ..).mpr ⟨_,_,h,rfl,rfl⟩⟩
  have hr (x y : W) (h : (G.map e.toEmbedding).Adj x y) : G.Adj (e.symm x) (e.symm y) := by
    obtain ⟨a,b,ha,rfl,rfl⟩ := (map_adj ..).mp h
    simpa using ha
  exact ⟨i,⟨e.symm,fun h => hr _ _ h⟩,e.left_inv⟩

theorem denominator (D : ℕ) {x : ℝ} (hx : 0 < x-base D)
    (hr : (3*D+1)*(x-base D) ≤ Real.exp (-R))
    (p : ℤ) (q : ℕ) (hq : 0 < q) (he : x = p/q) : R ≤ Real.log q := by
  have hb : (3*D+1)*base D = (6*(D:ℝ)+3) := by unfold base; field_simp; ring
  have hh : (3*D+1)*x = (((3*D+1)*p:ℤ):ℝ)/q := by rw [he]; push_cast; ring
  have hp : (0:ℝ) < 3*D+1 := by positivity
  have hu := denom_ge (b := 6*D+3) (ε := Real.exp (-R)) (x := (3*D+1)*x)
    (by push_cast; linarith [mul_pos hp hx]) (by push_cast; linarith) hq hh
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),one_mul] at hu
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hu

variable [Fintype V] [DecidableEq V]

structure Output (D : ℕ) (G : SimpleGraph V) (a b : V) (R : ℝ) : Prop where
  ne : a ≠ b
  missing : ¬ G.Adj a b
  plane : IsPlanar (G ⊔ edge a b)
  degree : DegLE (G ⊔ edge a b) 3
  wide : ((4*D+4:ℕ) : ℕ∞) ≤ (G ⊔ edge a b).egirth
  odd : Two.First G (3*D+1)
  extra : Two.First (G ⊔ edge a b) (3*D+1)
  before : fracChromaticNumber G = base D
  rises : 0 < fracChromaticNumber (G ⊔ edge a b)-base D
  small : (3*D+1)*(fracChromaticNumber (G ⊔ edge a b)-base D) ≤ Real.exp (-R)

theorem replacement (hd : 0 < D) (h : Input G a b R) :
    ∃ t : Slots V, Assigned (G ⊔ edge a b) t ∧ Output D (net D G t) (point D t a b) (point D t b a) R := by
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨t,ht,hp⟩ := planar hd h.plane h.degree
  obtain ⟨hl,hu⟩ := transfer hd ht h.rises h.small
  refine ⟨t,ht,fun e => h.ne (congrArg Prod.fst e),fun e => h.missing (point_iff.mp e),?_,?_,?_,
    odd_girth hd (ht.mono le_sup_left),?_,(threshold hd (ht.mono le_sup_left)).mpr h.before,?_,?_⟩ <;>
    rw [← net_join]
  · exact hp
  · exact Ladder.degree hd ht
  · exact girth hd ht
  · exact odd_girth hd ht
  · exact hl
  · exact hu

theorem Output.map [Fintype W] [DecidableEq W] (h : Output D G a b R) (e : V ≃ W) :
    Output D (G.map e.toEmbedding) (e a) (e b) R := by
  let _ : Nonempty V := ⟨a⟩
  have hm : (G ⊔ edge a b).map e.toEmbedding = G.map e.toEmbedding ⊔ edge (e a) (e b) :=
    map_sup_edge G e.toEmbedding h.ne
  have hr := renumber (G ⊔ edge a b) e
  refine ⟨e.injective.ne h.ne,?_,?_,?_,?_,back (renumber G e) h.odd,?_,
    (renumber G e).chi.trans h.before,?_,?_⟩
  · intro ha
    obtain ⟨u,v,hg,h₁,h₂⟩ := (SimpleGraph.map_adj _ _ _ _).mp ha
    exact h.missing ((e.injective h₁) ▸ (e.injective h₂) ▸ hg)
  all_goals rw [← hm]
  · exact isPlanar_map _ e.toEmbedding h.plane
  · exact DegLE.map e.toEmbedding h.degree
  · exact Paste.wide_map h.wide e.toEmbedding
  · exact back hr h.extra
  · rw [hr.chi]; exact h.rises
  · rw [hr.chi]; exact h.small

end FracDenom.Ladder
