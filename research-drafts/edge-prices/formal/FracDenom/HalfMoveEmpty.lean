/-
When there is no common neighbor, increasing distance costs at most one name per two steps.
-/
import FracDenom.HalfMoveRule

open Finset SimpleGraph
namespace FracDenom.HalfMove

open scoped Classical
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n z j k m : ℕ}


variable {d : ℕ}

lemma empty_count [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω s) (t : EmptyCore G a b) :
    #(vacant f a b) + (2*s - f.joint a b) = Fintype.card Ω := by
  have h : vacant f a b = univ \ (f.colors a ∪ f.colors b) := by
    ext o
    simp [vacant,not_or]
    exact fun _ _ i p q => (t i p q).elim
  have l := card_union_add_card_inter (f.colors a) (f.colors b)
  rw [f.size,f.size] at l
  rw [h,Fold.joint,show 2*s- #(f.colors a ∩ f.colors b) = #(f.colors a ∪ f.colors b)
      by omega,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

theorem move_empty (u : a ≠ b) (e : ¬ G.Adj a b) (t : EmptyCore G a b)
    (q : pairCount G a b s n (s-d)) (l : d+j ≤ s) :
    pairCount G a b s (max (s+d+j) (n+(j+1)/2)) (s-(d+j)) := by
  obtain ⟨Ω,i,r,f,rfl,p⟩ := q
  have b1 : f.joint a b = s-d := p ()
  have w := best u e (f := f) (j := j) (by omega)
  rw [b1,Nat.sub_sub] at w
  exact w.pad (by have := empty_count f t; omega)

theorem bound (u : a ≠ b) (e : ¬ G.Adj a b) (t : EmptyCore G a b)
    (q : pairCount G a b s n (s-d)) (l : d+j ≤ s)
    (h : LeastPalette G a (Direct.single b) s (fun _ => s-(d+j)) m) :
    m ≤ max (s+d+j) (n+(j+1)/2) :=
  h.2 _ (move_empty u e t q l)

theorem join [Fintype V] [DecidableEq V] (u : a ≠ b) (e : ¬ G.Adj a b)
    (t : EmptyCore G a b) (s : ℕ) :
    foldPrice (G ⊔ edge a b) s ≤ max (2*s) (foldPrice G s + (s+1)/2) := by
  obtain ⟨Ω,i,card,⟨f⟩⟩ := foldPrice.has G s
  let z := f.joint a b
  have k : z ≤ s := f.joint_le a b
  have q : pairCount G a b s (Fintype.card Ω) (s-(s-z)) :=
    ⟨Ω,i,inferInstance,f,rfl,fun _ => (Nat.sub_sub_self k).symm⟩
  have w := move_empty u e t q (j := z) (by omega)
  rw [Nat.sub_add_cancel k,tsub_self] at w
  apply foldPrice.le.mpr
  rw [← pairCount.join_iff u]
  exact w.pad (by omega)

end FracDenom.HalfMove
