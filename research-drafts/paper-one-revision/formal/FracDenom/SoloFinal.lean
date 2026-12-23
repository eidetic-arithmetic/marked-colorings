/-
A single disagreement at every sufficiently large vertex budget.
All four edge settings have logarithmic girth and the same first
tight fold, fractional price and eventual prices.
-/
import FracDenom.SoloClock
import FracDenom.SoloSquare
import FracDenom.GuardOrder

open SimpleGraph
namespace FracDenom.Solo
open Branch Radix

variable {A : Type} {n g N : ℕ}

theorem exact_order [Fintype A] (G : Grid A n) (hn : 1 ≤ n) (ho : scale n % 2 = 1)
    (hg : (cap 8+1)^g ≤ Fintype.card A) (hN : 15000000*(n+1) ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F H : SimpleGraph V) (x y u v : V),
      Fintype.card V = N ∧ Edits F H x y u v (scale n) 90901 g := by
  obtain ⟨L,hl,hc,hr⟩ := timer G hn ho
  obtain ⟨U,i,j,P,hu,hp⟩ := (compile hl (output A)).precise g
  have hv : Fintype.card (Alphabet (Radix.Wire A)) = 2+(4*Fintype.card A+2+3) := by
    change Fintype.card (Bool ⊕ Radix.Wire A ⊕ Fin 3) = _
    rw [Fintype.card_sum,Fintype.card_sum,wire_size,Fintype.card_bool,
      Fintype.card_fin]
  rw [hv] at hu
  have he := hu.trans ((fee G.area hg hc).trans hN)
  let t := N-Fintype.card U
  refine ⟨Long U t,inferInstance,inferInstance,_,_,_,_,_,_,?_,Guard.degree_eq ▸ (hr.edits hp).more t⟩
  rw [add_order,Nat.add_sub_of_le he]

theorem logarithmic (N : ℕ) (hN : 60000000^2 ≤ N) :
    ∃ (q : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G H : SimpleGraph V) (x y u v : V),
      Fintype.card V = N ∧ Edits G H x y u v q 90901 (Guard.girth N) ∧
      1 < q ∧ (N:ℝ)*Real.log N ≤ 120000000*Real.log q ∧ q ≤ atomBound N := by
  have ht : 16*15000000^2 ≤ N := hN
  obtain ⟨h,n,he,hn,hc,hu,hb⟩ := Radix.select (by decide : 1 ≤ 15000000) ht
  obtain ⟨L⟩ := exists_grid he
  have hg : (cap 8+1)^Guard.girth N ≤ Fintype.card (Walsh.Addr h) := by
    rw [half_card]
    have hf : Radix.height (cap 8) N = Guard.girth N := by
      unfold Radix.height Guard.girth
      rw [show cap 8+1 = 90900 by decide]
    rw [← hf]
    exact fits _ (by omega) hu
  obtain ⟨hq,ho⟩ := odd_scale he hn
  obtain ⟨V,i,j,G,H,x,y,u,v,hv,hf⟩ := exact_order L hn ho hg hc
  refine ⟨scale n,V,i,j,G,H,x,y,u,v,hv,hf,hq,?_,hv ▸ hf.bound⟩
  convert money (by decide : 1 ≤ 15000000) ht hb using 1
  norm_num

end FracDenom.Solo
