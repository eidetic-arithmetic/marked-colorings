/-
The same register supplies both the target and the control.
The number of distinct assignments in the control is at most 2r.
-/
import FracDenom.GuardGrid

open Finset SimpleGraph
namespace FracDenom.Guard
open Branch Radix

variable {A : Type} {n m g N u : ℕ}

theorem fee_le (h : m*m = n+1) (hg : (cap 8+1)^g ≤ m) (hu : u ≤ cost m n) :
    fee 6 g (4*m+2) (4*m+2) (2*(n+1)) (cost m n) u ≤ 30000000*(n+1) := by
  have he : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have hm : m ≤ m*m := Nat.le_mul_of_pos_left m he
  have ha : (2*(4*m+2+(4*m+2)+3)+3)*(cap 8+1)^g ≤ 33*(n+1) := by
    apply le_trans (Nat.mul_le_mul_left _ hg)
    nlinarith only [h,hm]
  have hc := cost_le h
  unfold fee price work
  rw [show (6:ℕ)+2 = 8 by decide]
  omega

theorem degree_eq : cap 8+2 = 90901 := by decide

theorem exact_order [Fintype A] (G : Grid A n) (hn : 1 ≤ n)
    (hg : (cap 8+1)^g ≤ Fintype.card A) (hN : 30000000*(n+1) ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ Runs H x y (entry G.Program (output A)) (scale n) 90901 g := by
  obtain ⟨L,hl,hc,hr⟩ := G.rare hn
  obtain ⟨U,i,j,H,x,y,hu,hp⟩ := hr.realize hl G.compile (output A) g
  rw [wire_size] at hu
  have he := hu.trans ((fee_le G.area hg hc).trans hN)
  let t := N-Fintype.card U
  refine ⟨Long U t,inferInstance,inferInstance,_,_,_,?_,degree_eq ▸ hp.more t⟩
  rw [add_order,Nat.add_sub_of_le he]

def girth (N : ℕ) := Nat.log (90900^4) N

theorem growing (N : ℕ) (hN : 120000000^2 ≤ N) :
    ∃ q : ℕ, 0 < q ∧ (N:ℝ)*Real.log N ≤ 240000000*Real.log q ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V) (F : Table),
        Fintype.card V = N ∧ Runs G x y F q 90901 (girth N) ∧
        (∃ z, F q z) ∧ ∀ s z, F s z → q*z = s := by
  have ht : 16*30000000^2 ≤ N := hN
  obtain ⟨h,n,he,hn,hc,hu,hb⟩ := Radix.select (by decide : 1 ≤ 30000000) ht
  obtain ⟨L⟩ := exists_grid he
  have hg : (cap 8+1)^girth N ≤ Fintype.card (Walsh.Addr h) := by
    rw [half_card]
    have hf : Radix.height (cap 8) N = girth N := by
      unfold Radix.height girth
      rw [show cap 8+1 = 90900 by decide]
    rw [← hf]
    exact fits _ (by omega) hu
  obtain ⟨V,i,j,G,x,y,hv,hf⟩ := exact_order L hn hg hc
  refine ⟨scale n,scale_pos n,?_,V,i,j,G,x,y,_,hv,hf,?_,?_⟩
  · convert money (by decide : 1 ≤ 30000000) ht hb using 1
    norm_num
  · obtain ⟨σ,hσ⟩ := L.witness hn
    exact ⟨_,σ,hσ,rfl⟩
  · rintro s _ ⟨σ,hσ,rfl⟩
    exact Grid.marked hσ

end FracDenom.Guard
