/-
Repetition counts agree with the two assignment weights even when two normal rows are all that remain.
-/
import FracDenom.MajorityArms
import FracDenom.MajorityClass

open Finset SimpleGraph
namespace FracDenom.Majority

open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U V : I → Finset Ω}
variable {i j : I} {t r b : ℕ} {a : Ω}
open Blocks Median
variable {G : I → I → Finset Ω} {R C : I → Finset Ω}

theorem repeats (p : Grid t G) (hc : 3 ≤ Fintype.card I)
    (hs : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I)
    (v : Charges G R C) (hv : ∀ ⦃i j⦄, i ≠ j → Disjoint (R i) (R j))
    (hR : Minimum (fun i => (R i).card) r) (hC : Minimum (fun j => (C j).card) b) :
    r+b=t ∧ Minimum (fun i => (echoes (G i)).card) r ∧
      Minimum (fun j => (echoes fun i => G i j).card) b := by
  have hr (i) : (echoes (G i)).card ≤ (R i).card := by
    apply card_le_card
    intro a ha
    obtain ⟨j,k,hn,hj,hk⟩ := echo_mem.mp ha
    by_contra he
    exact Finset.disjoint_left.mp (v.distinct hn) ((mem_union.mp (v.cover i j hj)).resolve_left he)
      ((mem_union.mp (v.cover i k hk)).resolve_left he)
  have hq (j) : (echoes fun i => G i j).card ≤ (C j).card := by
    apply card_le_card
    intro a ha
    obtain ⟨i,k,hn,hi,hk⟩ := echo_mem.mp ha
    by_contra he
    exact Finset.disjoint_left.mp (hv hn) ((mem_union.mp (v.cover i j hi)).resolve_right he)
      ((mem_union.mp (v.cover k j hk)).resolve_right he)
  have ht (i j) : t ≤ (echoes (G i)).card + (echoes fun k => G k j).card :=
    arms (U := G i) (V := fun k => G k j) (i := j) (j := i) hc hs (p.size i)
      (fun k => p.size _ _) rfl (fun _ _ h g => p.apart (Ne.symm g) h)
  have hs' : r+b ≤ t := by
    by_contra! he
    have htot : mass (fun i => (R i).card) + mass (fun j => (C j).card) = Fintype.card Ω :=
      v.total
    rw [hR.sum,hC.sum] at htot
    have ha := Nat.mul_le_mul_left (Fintype.card I) (show t+1 ≤ r+b from he)
    rw [mul_add,mul_add,mul_one] at ha
    omega
  obtain ⟨i,hi⟩ := hR.eq
  obtain ⟨j,hj⟩ := hC.eq
  have h₁ := (hr i).trans_eq hi
  have h₂ := (hq j).trans_eq hj
  have h₃ := ht i j
  refine ⟨by omega,⟨?_,i,by omega⟩,⟨?_,j,by omega⟩⟩
  · intro u
    have := ht u j
    omega
  intro u
  have := ht i u
  omega

end FracDenom.Majority
