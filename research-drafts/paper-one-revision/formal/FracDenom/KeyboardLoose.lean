/-
Weakening one edge of the triangle by a diamond adds one unit of allowance.
-/
import FracDenom.AmplifierAction

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Excess Seam
variable {Ω : Type} [DecidableEq Ω] {s d q : ℕ}
    {X Y C D W E U V : State Ω s}

def Loose (X Y C W D : State Ω s) (d : ℕ) :=
  apart Y C ∧ #(Y.val ∩ D.val) ≤ d ∧ apart C D ∧ apart W D ∧ apart W X

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem relax (D Y : State Ω s) :
    #(Y.val ∩ D.val) ≤ d ↔ ∃ E U V, apart Y E ∧ apart U V ∧ apart D U ∧
      apart D V ∧ apart E U ∧ apart E V := by
  constructor
  · intro a
    obtain ⟨F,h,g,t⟩ := Switch.away D.property Y.property (by omega) (Nat.zero_le _)
    let E : State Ω s := ⟨F,h⟩
    have v : dist D E ≤ d := by
      rw [inter_comm] at a
      exact t.trans (by omega)
    obtain ⟨U,V,w⟩ := (diamond l D E).mp v
    exact ⟨E,U,V,Disjoint.symm (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp g)),w⟩
  rintro ⟨E,U,V,t,w⟩
  rw [inter_comm]
  exact (small t).trans ((swap E D).trans_le ((diamond l D E).mpr ⟨U,V,w⟩))

theorem loose_bound (v : Loose X Y C W D d) :
    dist C W ≤ dist X Y + d + d := by
  obtain ⟨hc,hd,u,t,k⟩ := v
  obtain ⟨L,hl,j⟩ := extend l (show Disjoint (Y.val \ D.val) (C.val ∪ D.val) from
      disjoint_union_right.mpr ⟨hc.mono_left sdiff_subset,sdiff_disjoint⟩)
    ((card_le_card sdiff_subset).trans_eq Y.property) ((card_union_le ..).trans
      (by rw [C.property,D.property]; omega))
  have f : dist Y L ≤ d := by
    apply le_trans _ hd
    refine card_le_card ?_
    intro a g
    obtain ⟨y,w⟩ := mem_sdiff.mp g
    exact mem_inter.mpr ⟨y,Classical.byContradiction fun h => w (hl (mem_sdiff.mpr ⟨y,h⟩))⟩
  obtain ⟨c,r⟩ := disjoint_union_right.mp j
  exact (reset_bound l (show Reset X L C W D from ⟨c,r,u,t,k⟩)).trans
    (Nat.add_le_add_right ((Amplifier.triangle X Y L).trans (Nat.add_le_add_left f _)) _)

theorem loose_complete (w : dist C W ≤ (q+2)*d) :
    ∃ X Y D : State Ω s, dist X Y ≤ q*d ∧ Loose X Y C W D d := by
  obtain ⟨P,A,D,m,h,i,j,k,b⟩ := (plus l C W (q+1)).mp w
  obtain ⟨X,z,u⟩ := extend l (show Disjoint (A.val \ W.val) (C.val ∪ W.val) from
      disjoint_union_right.mpr ⟨h.mono_left sdiff_subset,sdiff_disjoint⟩)
    ((card_le_card sdiff_subset).trans_eq A.property) ((card_union_le ..).trans
      (by rw [C.property,W.property]; omega))
  have v : dist A X ≤ d+q*d := by
    refine le_trans ?_ ((small b (Y := A)).trans (m.trans (by rw [Nat.succ_mul,add_comm])))
    refine card_le_card ?_
    intro a g
    obtain ⟨t,r⟩ := mem_sdiff.mp g
    exact mem_inter.mpr ⟨t,Classical.byContradiction fun e => r (z (mem_sdiff.mpr ⟨t,e⟩))⟩
  obtain ⟨F,hf,ha,hx,hs⟩ := Switch.middle A.property X.property (r := d) (t := q*d) v
  let Y : State Ω s := ⟨F,hf⟩
  obtain ⟨c,w⟩ := disjoint_union_right.mp u
  refine ⟨X,Y,D,(swap X Y).trans_le hx,(disjoint_union_left.mpr ⟨h,c⟩).mono_left hs,?_,
    j,k,w.symm⟩
  exact (small i.symm).trans ha

end FracDenom.Keyboard
