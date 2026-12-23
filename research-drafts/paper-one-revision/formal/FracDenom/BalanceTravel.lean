/-
Between two arbitrary end lists with the same intersection count,
six links suffice. The counts alternate between two specified values
inside the distinguished list, and between their complements outside.
-/
import FracDenom.BalanceTests

open Finset
namespace FracDenom.Balance
open Excess Halves
open Ladder (Trip)

variable {Ω : Type} [DecidableEq Ω] {n k m a b r : ℕ} {S U V : Finset Ω}

structure Leap (S : Finset Ω) (a b : ℕ) (U V : Finset Ω) : Prop where
  source : U ⊆ S
  target : V ⊆ S
  size : U.card = a
  size' : V.card = a
  middle : ∃ P ⊆ S, P.card = b ∧ Disjoint U P ∧ Disjoint P V

theorem travel (hu : U ⊆ S) (hv : V ⊆ S) (eu : U.card = a) (ev : V.card = a)
    (room : a+b+r ≤ S.card) (near : (V \ U).card ≤ n*r) :
    Trip (Leap S a b) n U V := by
  induction n generalizing U with
  | zero =>
    have h : V ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have he := eq_of_subset_of_card_le h (by omega)
    rw [he]
    exact Ladder.Trip.nil _ _
  | succ n ih =>
    let i := min (V \ U).card r
    obtain ⟨R,hr,er⟩ := exists_subset_card_eq (min_le_left (V \ U).card r)
    change R.card = i at er
    have hrv := hr.trans sdiff_subset
    have hru : Disjoint R U := disjoint_left.mpr fun _ h g => (mem_sdiff.mp (hr h)).2 g
    have he := card_sdiff_add_card_inter V U
    obtain ⟨P,hp,hpu,ep⟩ := exists_subsuperset_card_eq
      (inter_subset_right (s₁ := V) (s₂ := U))
      (show (V ∩ U).card ≤ a-i by unfold i; omega)
      (by omega)
    have hpv : V ∩ P = V ∩ U := Subset.antisymm
      (inter_subset_inter (Subset.refl _) hpu) (subset_inter inter_subset_left hp)
    have hq : (R ∪ P).card = a := by
      rw [card_union_of_disjoint (hru.mono_right hpu)]; unfold i at *; omega
    have ha : R ∪ P ⊆ S := union_subset (hrv.trans hv) (hpu.trans hu)
    have hc := card_sdiff_add_card_eq_card (union_subset (hrv.trans hv) hu)
    rw [card_union_of_disjoint hru] at hc
    obtain ⟨M,hm,em⟩ := exists_subset_card_eq
      (show b ≤ (S \ (R ∪ U)).card by unfold i at *; omega)
    obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp (show Disjoint M (R ∪ U)
      from disjoint_left.mpr fun _ h g => (mem_sdiff.mp (hm h)).2 g)
    refine Ladder.Trip.cons (y := R ∪ P)
      ⟨hu,ha,eu,hq,M,hm.trans sdiff_subset,em,h₂.symm,
        disjoint_union_right.mpr ⟨h₁,h₂.mono_right hpu⟩⟩ (ih ha hq ?_)
    have hj := card_sdiff_add_card_inter V (R ∪ P)
    rw [inter_union_distrib_left,inter_eq_right.mpr hrv,hpv,
      card_union_of_disjoint (hru.mono_right inter_subset_right)] at hj
    rw [Nat.succ_mul] at near
    unfold i at *
    omega

def Hop (A : State Ω k) (a b : ℕ) (U V : State Ω k) :=
  meet A U = a ∧ meet A V = a ∧
    ∃ P : State Ω k, meet A P = b ∧ apart U P ∧ apart P V

theorem split {A : Finset Ω} (h : Leap A a b U V) {U' V' T : Finset Ω}
    (g : Leap T (k-a) (k-b) U' V') (ht : Disjoint A T) (hb : b ≤ k)
    {C P Q : State Ω k} (hc : C.val = A) (hp : P.val = U ∪ U') (hq : Q.val = V ∪ V') :
    Hop C a b P Q := by
  obtain ⟨X,hx,ex,ux,xv⟩ := h.middle
  obtain ⟨Y,hy,ey,uy,yv⟩ := g.middle
  have sum (I J : Finset Ω) (hi : I ⊆ A) (hj : J ⊆ T) :
      (A ∩ (I ∪ J)).card = I.card := by
    rw [inter_union_distrib_left,inter_eq_right.mpr hi,
      disjoint_iff_inter_eq_empty.mp (ht.mono_right hj),union_empty]
  refine ⟨?_,?_,⟨X ∪ Y,by rw [card_union_of_disjoint (ht.mono hx hy)]; omega⟩,?_,?_,?_⟩
  · rw [meet,hc,hp,sum _ _ h.source g.source,h.size]
  · rw [meet,hc,hq,sum _ _ h.target g.target,h.size']
  · change (C.val ∩ (X ∪ Y)).card = _
    rw [hc,sum _ _ hx hy,ex]
  · change Disjoint P.val (X ∪ Y)
    rw [hp]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨ux,ht.mono h.source hy⟩,
       disjoint_union_right.mpr ⟨ht.symm.mono g.source hx,uy⟩⟩
  change Disjoint (X ∪ Y) Q.val
  rw [hq]
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨xv,ht.mono hx g.target⟩,
     disjoint_union_right.mpr ⟨ht.symm.mono hy h.target,yv⟩⟩

theorem six [Fintype Ω] (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (A P Q : State Ω k) (hp : meet A P = a) (hq : meet A Q = a)
    (ha : 28*m ≤ a ∧ a ≤ 36*m) (hab : a+b = 64*m) :
    ∃ L R : State Ω k, Hop A a b P L ∧ Hop A a b L R ∧ Hop A a b R Q := by
  let T := univ \ A.val
  have ht : T.card = 160*m := by
    have h := card_sdiff_add_card_eq_card (subset_univ A.val)
    rw [card_univ,A.property] at h
    unfold T; omega
  have hd : Disjoint A.val T := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  have hT (B : State Ω k) (h : meet A B = a) :
      (T ∩ B.val).card = k-a := by
    rw [show T ∩ B.val = B.val \ A.val by ext; simp [T,and_comm]]
    have e := card_sdiff_add_card_inter B.val A.val
    rw [B.property,inter_comm] at e
    unfold meet at h
    omega
  have un (B : State Ω k) : B.val = A.val ∩ B.val ∪ T ∩ B.val := by
    ext; simp [T]; tauto
  have h₁ := hT P hp
  have h₂ := hT Q hq
  unfold meet at hp hq
  obtain ⟨f,hf₀,hf₃,hf⟩ := travel (inter_subset_left (s₁ := A.val) (s₂ := P.val))
    (inter_subset_left (s₁ := A.val) (s₂ := Q.val)) hp hq (b := b) (n := 3) (r := 24*m)
    (by rw [A.property]; omega) ((card_le_card sdiff_subset).trans (by omega))
  obtain ⟨g,hg₀,hg₃,hg⟩ := travel (inter_subset_left (s₁ := T) (s₂ := P.val))
    (inter_subset_left (s₁ := T) (s₂ := Q.val)) h₁ h₂ (b := k-b) (n := 3) (r := 24*m)
    (by omega) ((card_le_card sdiff_subset).trans (by omega))
  have mid (i) (hi : i < 3) : (f i ∪ g i).card = k := by
    rw [card_union_of_disjoint (hd.mono (hf i hi).source (hg i hi).source),
      (hf i hi).size,(hg i hi).size]
    omega
  let L : State Ω k := ⟨_,mid 1 (by decide)⟩
  let R : State Ω k := ⟨_,mid 2 (by decide)⟩
  have hb : b ≤ k := by omega
  exact ⟨L,R,split (hf 0 (by decide)) (hg 0 (by decide)) hd hb rfl
      (by rw [hf₀,hg₀]; exact un _) rfl,
    split (hf 1 (by decide)) (hg 1 (by decide)) hd hb rfl rfl rfl,
    split (hf 2 (by decide)) (hg 2 (by decide)) hd hb rfl rfl
      (by change Q.val = f 3 ∪ g 3; rw [hf₃,hg₃]; exact un _)⟩

end FracDenom.Balance
