/-
Exact vertex counts, complete price intervals, and exact coverage
everywhere, at any prescribed reduced slope strictly above two.
-/
import FracDenom.SlideSize

open SimpleGraph
namespace FracDenom.Rings
open Base3

structure Realization (p k u v L : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : V) : Prop extends Band p k u v L G x y where
  connected : G.Connected
  distinct : x ≠ y
  apart : ¬ G.Adj x y
  degree : DegLE G (30*p)
  joined : DegLE (G ⊔ edge x y) (30*p+1)

variable {p k u v L N : ℕ} (h : Ratio p k)
include h

theorem combine [NeZero p] {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {x a : V} {b y : W}
    (e : Charges p k u v G x a) (hc : G.Connected) (hd : DegLE G (15*p))
    (hx : x ≠ a) (hg : Covered p k G) (z : Slider p k L (fun s => k*(s/k+1)) H b y) :
    Realization p k u v L (Series.graph G H a b) (Series.left V b x) (Series.right a b y) := by
  have hd' : DegLE (Series.graph G H a b) (30*p) :=
    Series.degree (DegLE.of_le (by omega) hd) z.degree (by
      have := hd a
      have := z.first
      omega)
  exact ⟨release h e hg z,Series.connected _ _ _ _ hc z.connected,
    Series.apart a b z.distinct.symm,Series.separated hx z.distinct.symm,hd',hd'.add_edge _ _⟩

noncomputable def budget (p k v L : ℕ) : ℝ :=
  570000000*p*(forcingSize v+forcingSize L) + 580000000*p*k*forcingSize L

theorem interval (hv : 0 < v) (hu : u ≤ v) (hr : u.Coprime v) (hL : 0 < L) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Realization p k u v L G x y ∧ (Fintype.card V:ℝ) ≤ budget p k v L := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  obtain ⟨V,i,j,G,x,a,e,hc,hd,hx,hg,hV⟩ := pin_size h hv hu hr L
  obtain ⟨W,l,r,H,b,y,z,hW⟩ := slide_size h hL
  refine ⟨_,inferInstance,inferInstance,_,_,_,combine h e hc hd hx hg z,?_⟩
  have he : (Fintype.card (Series.Vertex V b):ℝ)+1 = Fintype.card V+(Fintype.card W:ℝ) :=
    by exact_mod_cast Series.order (V := V) b
  unfold budget
  linarith

theorem interval_order (hv : 0 < v) (hu : u ≤ v) (hr : u.Coprime v) (hL : 0 < L)
    (hN : budget p k v L + p ≤ (N:ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (J : SimpleGraph U) (x y : U),
      Fintype.card U = N ∧ Realization p k u v L J x y := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  obtain ⟨V,i,j,G,x,a,e,hc,hd,hx,hg,hV⟩ := pin_size h hv hu hr L
  obtain ⟨W,l,r,H,b,y,z,hW⟩ := slide_size h hL
  have hn : Fintype.card V + Fintype.card W + p ≤ N := by
    unfold budget at hN
    have hn' : (Fintype.card V:ℝ) + Fintype.card W + p ≤ N := by linarith
    exact_mod_cast hn'
  let m := N+1 - (Fintype.card V+Fintype.card W)
  obtain ⟨U,i',j',J,c,w,hU,hj⟩ := pad h L (m := m) (by unfold m; omega)
  refine ⟨_,inferInstance,inferInstance,_,_,_,?_,combine h e hc hd hx hg (z.series hj)⟩
  have := Series.order (V := W) c
  have := Series.order (V := V) (Series.left W c b)
  unfold m at hU
  omega

end FracDenom.Rings
