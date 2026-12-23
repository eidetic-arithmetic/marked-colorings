/-
Every subset of the edges of a template with a spare symbol
must give a different setting. A complete bipartite template gives
the quadratic lower bound at every rational base above two.
-/
import FracDenom.DistantProbe

open SimpleGraph Finset
namespace FracDenom.Distant
open Rings

variable {V W X Y : Type} [Fintype W] {p k : ℕ} {G J : SimpleGraph W} {m : V → W}

theorem Detects.capacity [Fintype V] (h : Detects p k G J m) (hk : 0 < k)
    {T : SimpleGraph V} (f : Fold T (Fin p) k) {o : Fin p} (ho : ∀ x, o ∉ f.colors x) :
    T.edgeSet.ncard ≤ J.edgeSet.ncard := by
  classical
  let F (S : Set T.edgeSet) := fromEdgeSet (Subtype.val '' S)
  have ht (S : Set T.edgeSet) : F S ≤ T := by
    rw [show F S = _ from rfl,← fromEdgeSet_edgeSet T]
    exact fromEdgeSet_mono (Set.image_subset_range _ _ |>.trans (by simp))
  have hs (S : Set T.edgeSet) (i : T.edgeSet) : i.val ∈ (F S).edgeSet ↔ i ∈ S := by
    obtain ⟨i,hi⟩ := i
    induction i using Sym2.ind with
    | _ x y =>
      change (F S).Adj x y ↔ _
      rw [show F S = fromEdgeSet _ from rfl,fromEdgeSet_adj]
      have hn : x ≠ y := (show T.Adj x y from hi).ne
      exact ⟨fun ⟨⟨j,hj,e⟩,_⟩ => (Subtype.ext e : j = ⟨_,hi⟩) ▸ hj,
        fun h => ⟨⟨⟨_,hi⟩,h,rfl⟩,hn⟩⟩
  have hm (S : Set T.edgeSet) (x y) : Meet p k (F S) x y ↔ ¬(F S).Adj x y :=
    probe (f.pull id (fun _ _ e => ht S e)) hk ho x y
  choose K hK hr using fun S => h (F S)
  let code (S : Set T.edgeSet) : Set J.edgeSet := {e | e.val ∈ (K S).edgeSet}
  have hi : Function.Injective code := by
    intro S S' he
    have he' : K S = K S' := by
      apply edgeSet_injective
      ext e
      by_cases ha : e ∈ J.edgeSet
      · exact Set.ext_iff.mp he ⟨e,ha⟩
      · exact iff_of_false (fun h => ha (edgeSet_mono (hK S) h))
          (fun h => ha (edgeSet_mono (hK S') h))
    have hF : F S = F S' := by
      ext x y
      apply not_iff_not.mp
      rw [← hm,← hm,← hr,← hr S',he']
    ext i
    rw [← hs S,← hs S',hF]
  have hh := Fintype.card_le_of_injective code hi
  rw [Fintype.card_set,Fintype.card_set,Nat.pow_le_pow_iff_right (by decide)] at hh
  simpa only [Set.fintypeCard_eq_ncard] using hh

def cross (X Y : Type) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

theorem Detects.lower [Fintype X] [Fintype Y] {m : X ⊕ Y → W}
    (h : Detects p k G J m) (hr : Ratio p k) :
    Fintype.card X * Fintype.card Y ≤ J.edgeSet.ncard := by
  classical
  obtain ⟨A,B,ha,hb,hd⟩ := two_sets (s := k) (Ω := Fin p) (by rw [Fintype.card_fin]; exact hr.room.le)
  have hl : (A ∪ B).card < Fintype.card (Fin p) := by
    rw [Fintype.card_fin,card_union_of_disjoint hd,ha,hb,← two_mul]
    exact hr.room
  have hne : ∃ o, o ∉ A ∪ B := by
    by_contra! h
    exact hl.not_ge (card_univ.symm.trans_le (card_le_card (fun x _ => h x)))
  obtain ⟨o,ho⟩ := hne
  have ho' := not_or.mp (mt mem_union.mpr ho)
  let f : Fold (cross X Y) (Fin p) k :=
    ⟨Sum.elim (fun _ => A) (fun _ => B),by rintro (_|_); exact ha; exact hb,by
      rintro (_|_) (_|_) e
      · exact False.elim e
      · exact hd
      · exact hd.symm
      · exact False.elim e⟩
  apply le_trans _ (h.capacity hr.den f (o := o) (by rintro (_|_); exact ho'.1; exact ho'.2))
  let u (a : X × Y) : (cross X Y).edgeSet := ⟨s(.inl a.1,.inr a.2),True.intro⟩
  rw [← Set.fintypeCard_eq_ncard,← Fintype.card_prod]
  apply Fintype.card_le_of_injective u
  intro i j he
  have e := congrArg Subtype.val he
  change s(Sum.inl i.1, Sum.inr i.2) = s(Sum.inl j.1, Sum.inr j.2) at e
  simpa [Sym2.eq_iff,Prod.ext_iff] using e

theorem Detects.matching [Fintype X] [Fintype Y] {m : X ⊕ Y → W}
    (h : Detects p k G J m) (hr : Ratio p k) (hd : DegLE J 1) :
    2*(Fintype.card X * Fintype.card Y) ≤ Fintype.card W :=
  (Nat.mul_le_mul_left _ (h.lower hr)).trans hd.matching_size

end FracDenom.Distant
