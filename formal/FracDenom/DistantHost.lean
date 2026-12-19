/-
A fixed quadratic host for every graph on the labels. The horizon
of the freedom immediately above threshold is superexponential in
the number of labels at every fixed prescribed girth.
-/
import FracDenom.DistantRates
import FracDenom.GirthRise

open SimpleGraph Finset
namespace FracDenom.Distant
open Rings Girth

def quota (p : ℕ) := 2*(bound p + (2*allowance p+1))

variable {V U W : Type} [Fintype V] {p k g L N : ℕ} (h : Ratio p k)

include h

theorem assemble [Fintype W] [DecidableEq W] (V : Type) [Fintype V] (hl : 0 < L)
    {H : SimpleGraph W} {x y : W} (e : Band p k 1 1 L H x y)
    (hc : H.Connected) (hw : g ≤ H.egirth) (hd : DegLE H (2*allowance p+1)) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U)
      (B : Mount V (Bool × V) U p k g (quota p)),
      Fintype.card U + 3 = 2*(order p g (Fintype.card V)+Fintype.card W) ∧ FreeTips B L := by
  obtain ⟨T,i,j,ht,⟨C⟩⟩ := cell h g V
  obtain ⟨A,ha⟩ := arm C h hl e hc hw hd
  obtain ⟨B,hb⟩ := fork ha
  rw [quota,two_mul]
  refine ⟨_,inferInstance,inferInstance,direct B,?_,clear h hb⟩
  have hm := Series.order (V := T) x
  have hn := Series.order (V := Series.Vertex T x) (A.port none)
  omega

theorem host (V : Type) [Fintype V] (g : ℕ) (hl : 0 < L) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U)
      (B : Mount V (Bool × V) U p k g (quota p)),
      (Fintype.card (V × U):ℝ) ≤
        (Fintype.card V:ℝ)*2*(order p g (Fintype.card V)+budget p k 1 L*layers p g) ∧
      FreeTips B L := by
  obtain ⟨T,i,j,G,x,y,e,hm⟩ := interval h (v := 1) one_pos (u := 1) le_rfl (by decide) hl
  obtain ⟨W,i',j',H,a,b,c,hw,r⟩ := build h e one_pos g
  obtain ⟨U,l,n,B,hu,hb⟩ := assemble h V hl r.toBand r.connected
    (r.wide.trans (egirth_anti le_sup_left)) (DegLE.of_le (Nat.le_succ _) r.degree)
  refine ⟨U,l,n,B,?_,hb⟩
  have hu' : (Fintype.card U:ℝ) ≤ 2*((order p g (Fintype.card V):ℝ)+
      (Fintype.card T:ℝ)*layers p g) := by
    rw [hw] at hu
    exact_mod_cast (Nat.le_add_right _ 3).trans_eq hu
  rw [Fintype.card_prod,Nat.cast_mul,mul_assoc]
  gcongr
  exact hu'.trans (by gcongr)

theorem quadratic (V : Type) [Fintype V]
    (hN : 2*(p*layers p g)*layers p g ≤ Fintype.card V)
    (ht : 2*threshold p k*layers p g ≤ Fintype.card V) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U)
      (B : Mount V (Bool × V) U p k g (quota p)) (L : ℕ),
      Fintype.card U + 3 = 2*(order p g (Fintype.card V)+Fintype.card V) ∧
      1 ≤ L ∧ (Fintype.card V:ℝ)*Real.log (Fintype.card V) /
        (480000000000*(p:ℝ)*k*layers p g) ≤ Real.log L ∧ FreeTips B L := by
  obtain ⟨L,hl,hq,hr⟩ := high_girth h hN ht
  obtain ⟨W,i,j,H,x,y,hw,hc,_,_,hd,hg,e,_⟩ := hr 1 1 one_pos le_rfl (by decide) hl
  obtain ⟨U,l,n,B,hu,hb⟩ := assemble h V hl e hc (hg.trans (egirth_anti le_sup_left))
    (DegLE.mono le_sup_left hd)
  rw [hw] at hu
  exact ⟨U,l,n,B,L,hu,hl,hq,hb⟩

end FracDenom.Distant
