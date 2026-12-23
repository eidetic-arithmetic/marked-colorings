/-
On the first two marks prescribe a whole interval. On the second
and third prescribe the count one. The latter is independent of the
first list and will determine exactly which folds are tight.
-/
import FracDenom.BalanceHost
import FracDenom.BalanceBounds
import FracDenom.DyadPeriod

noncomputable section
open SimpleGraph Finset
namespace FracDenom.Balance

open Excess Halves FixedTrim

variable {V Ω : Type} [Fintype Ω] [DecidableEq Ω] {d x y t N k j : ℕ}
    {a b c w : V} {G : SimpleGraph V}

def visible (d x y : ℕ) := node (interval d x y) idle (interval d 1 1)

theorem visible_draw (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ y) (hy : y ≤ 96*d) :
    Draw (visible d x y) (549+268*t) :=
  ((interval_draw hd ht hx hy).node Draw.nil
    (interval_draw hd ht (le_refl 1) (by omega))).grow (by omega)

theorem visible_host (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ y) (hy : y ≤ 96*d)
    (hn : 20000000+10000000*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b c w : Fin N), Host 32 (visible d x y) G a b c w :=
  (visible_draw hd ht hx hy).host (by omega)

theorem choose_third (hn : 2*k ≤ Fintype.card Ω) (hj : j ≤ k) (Y : State Ω k) :
    ∃ W : State Ω k, meet Y W = j := by
  have h := card_sdiff_add_card_eq_card (subset_univ Y.val)
  rw [Y.property,card_univ] at h
  obtain ⟨A,ha,ea⟩ := exists_subset_card_eq (show j ≤ Y.val.card by rw [Y.property]; exact hj)
  obtain ⟨B,hb,eb⟩ := exists_subset_card_eq (show k-j ≤ (univ \ Y.val).card by omega)
  have hd : Disjoint Y.val B := disjoint_left.mpr fun _ u v => (mem_sdiff.mp (hb v)).2 u
  refine ⟨⟨A ∪ B,by rw [card_union_of_disjoint (hd.mono_left ha),ea,eb]; omega⟩,?_⟩
  change (Y.val ∩ (A ∪ B)).card = _
  rw [inter_union_distrib_left,inter_eq_right.mpr ha,disjoint_iff_inter_eq_empty.mp hd,
    union_empty,ea]

def Named (G : SimpleGraph V) (a b : V) (n k x y : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (j : ℕ), Fintype.card Ω = n*j →
    ∀ X Y : State Ω (k*j),
    (∃ F : Fold G Ω (k*j), F.colors a = X.val ∧ F.colors b = Y.val) ↔
    x*j ≤ meet X Y ∧ meet X Y ≤ y*j

variable {scl : ℕ}

theorem RootLists.count (h : RootLists scl (visible d x y) G a b c w)
    (hn : Fintype.card Ω = (8*scl)*d*j) (F : Fold G Ω ((3*scl)*d*j)) :
    F.joint a c = (3*scl)*d*j ∧ F.joint b w = 1*j ∧ x*j ≤ F.joint a b ∧ F.joint a b ≤ y*j := by
  let R := fun i => (⟨F.colors i,F.size i⟩ : State Ω ((3*scl)*d*j))
  have hr : Seam.Valid G apart R := fun _ _ g => F.separate g
  rw [mul_assoc (8*scl)] at hn
  obtain ⟨ha,Z,g,_,q⟩ := h.read hn (Nat.mul_assoc _ _ _) R hr
  refine ⟨F.joint_full.mpr (congrArg Subtype.val ha),?_,g j rfl⟩
  exact le_antisymm (q j rfl).2 (q j rfl).1

theorem RootLists.named (h : RootLists scl (visible d x y) G a b c w) (hs : 0 < scl) (hd : 0 < d) :
    Named G a b ((8*scl)*d) ((3*scl)*d) x y := by
  intro Ω _ _ j hn X Y
  constructor
  · rintro ⟨F,u,v⟩
    have g := (h.count hn F).2.2
    rwa [Fold.joint,u,v] at g
  rintro ⟨u,v⟩
  have hj : j ≤ (3*scl)*d*j := by
    simpa using Nat.mul_le_mul_right j (show 1 ≤ (3*scl)*d from Nat.succ_le_of_lt (by positivity))
  obtain ⟨W,hw⟩ := choose_third (by rw [hn,mul_assoc (8*scl),mul_assoc (3*scl),mul_assoc 8,mul_assoc 3]; omega : 2*((3*scl)*d*j) ≤ Fintype.card Ω) hj Y
  have hh : (visible d x y).holds true (d*j) X Y W :=
    ⟨X,⟨j,rfl,u,v⟩,trivial,j,rfl,by rw [hw,one_mul],by rw [hw,one_mul]⟩
  rw [mul_assoc (8*scl)] at hn
  obtain ⟨L,hL,ha,hb,_⟩ := h.fill hn (Nat.mul_assoc _ _ _) X Y W hh
  exact ⟨⟨fun i => (L i).val,fun i => (L i).property,fun _ _ e => hL e⟩,
    congrArg Subtype.val ha,congrArg Subtype.val hb⟩

theorem RootLists.pins (h : RootLists scl (visible d x y) G a b c w) :
    Forced G a c ((8*scl)*d) ((3*scl)*d) ((3*scl)*d) ∧ Forced G b w ((8*scl)*d) ((3*scl)*d) 1 :=
  ⟨fun _ _ F => (h.count (Fintype.card_fin _) F).1,
    fun _ _ F => (h.count (Fintype.card_fin _) F).2.1⟩

end FracDenom.Balance
