/-
Distinct fresh letters pay in distinct names outside the diagonal.
-/
import FracDenom.WholeRepeat

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger
open Majority
variable {G H : I → I → Finset Ω} {d d' : X} {a' : Ω}
variable {E : Type} [Fintype E] {e : E → K} {D : E → X}
variable (p : Color I t κ m L) (q : Packing κ m g v)

structure Extras (κ : X → K) (v : U → I → X) (e : E → K) (D : E → X) : Prop where
  inj : Function.Injective D
  fresh : ∀ j, Fresh v (D j)
  key : ∀ j, κ (D j) = e j

include p q in
theorem budget (z : Extras κ v e D) (f : Frame U I) (pick : E → U)
    (hp : ∀ j, e j = g (pick j)) :
    (∑ j, one (cube L v) (pick j) f) + 2 ≤ Fintype.card I := by
  let Z i := L (rows v f i)
  let B j := echoes (feed L v f (pick j) (D j))
  have hl (i) : (Z i).card = t := p.lists ((q.board f).panel i)
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint Z :=
    fun _ _ _ _ n => p.apart ((q.board f).panel _) ((q.board f).panel _) ((q.board f).apart n)
  have hu : (univ.biUnion Z).card = Fintype.card I*t := by
    rw [card_biUnion hd,sum_const_nat fun i _ => hl i,card_univ]
  have he (j) : κ (D j) = g (pick j) := (z.key j).trans (hp j)
  have hb : (↑(univ : Finset E) : Set E).PairwiseDisjoint B :=
    fun i _ j _ n => separate p q (z.fresh i) (he i) (z.fresh j) (he j) (z.inj.ne n) f
  have hs : univ.biUnion B ⊆ (univ.biUnion Z)ᶜ := by
    intro a ha
    obtain ⟨j,_,h⟩ := mem_biUnion.mp ha
    apply mem_compl.mpr
    intro hn
    obtain ⟨i,_,his⟩ := mem_biUnion.mp hn
    exact no_row p q (z.fresh j) (he j) (f:=f) h i his
  have ht := card_le_card hs
  rw [card_biUnion hb,card_compl,hu] at ht
  have hz := (sum_le_sum (fun j _ => charge p q (z.fresh j) (he j) f)).trans ht
  have := p.names
  have := p.size
  omega

end FracDenom.Whole
