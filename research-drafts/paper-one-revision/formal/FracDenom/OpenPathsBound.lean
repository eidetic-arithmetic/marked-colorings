/-
Summing the open paths rules out nine or more low letters in an ordinary cover.
-/
import FracDenom.OpenPathsAllocate

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}


noncomputable def paid (W : Finset V) (M : Finset I) (F B' : I → Finset (Finset V))
    (G : Finset (Finset V)) := M.biUnion (fun i => charge W G (F i) (B' i))

theorem paid_le : paid W M F B' G ⊆ opened W G := by
  intro e h
  obtain ⟨_,_,l⟩ := mem_biUnion.mp h
  exact (mem_filter.mp l).1

theorem Allocation.sum_charge (p : Allocation W M F E B' G) :
    (paid W M F B' G).card = ∑ i ∈ M, (charge W G (F i) (B' i)).card :=
  card_biUnion fun _ h _ k n => charge_sep (p.apart h k n)

theorem Allocation.total (p : Allocation W M F E B' G) :
    3*(leftOver G (tri W)).card + 10*G.card ≤ 30*M.card+(paid W M F B' G).card := by
  have k := sum_le_sum (s:=M) fun i h => (p.pick i h).pay p.base (p.sub i h) (p.own i h)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,p.edges,sum_const,smul_eq_mul,
    ← p.sum_charge] at k
  have := p.covers
  omega

theorem Allocation.combined (p : Allocation W M F E B' G) :
    3*(tri W).card + paths W G + (opened W G).card + 10*G.card ≤
      30*M.card+(paid W M F B' G).card + 3*(G.card*(W.card-2)) := by
  have := p.total
  have := count p.base
  omega

theorem Allocation.estimate (p : Allocation W M F E B' G) :
    3*W.card.choose 3 + 18*G.card ≤ 30*(W.card-4) + 6*W.card + 3*(G.card*(W.card-2)) := by
  have k := p.combined
  rw [tri,card_powersetCard,p.number] at k
  have := pressure p.base
  have := card_le_card (paid_le (W:=W) (M:=M) (F:=F) (B':=B') (G:=G))
  omega

theorem ceiling {w r : ℕ} (b : r ≤ (w-4)*3)
    (h : 3*w.choose 3 + 18*r ≤ 30*(w-4) + 6*w + 3*(r*(w-2))) : w ≤ 8 := by
  by_contra! k
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 9 ≤ w)
  have t := Nat.descFactorial_eq_factorial_mul_choose (9+d) 3
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,show Nat.factorial 3 = 6 by decide,
    mul_one] at t
  rw [show 9+d-0 = 9+d by omega,show 9+d-1 = 8+d by omega,show 9+d-2 = 7+d by omega] at t
  rw [show 9+d-4 = 5+d by omega] at b h
  rw [show 9+d-2 = 7+d by omega] at h
  have v := Nat.mul_le_mul_left (1+d) b
  linarith only [t,h,v,Nat.zero_le (d*d*d),Nat.zero_le (d*d),Nat.zero_le d]

theorem Cover.small (c : Cover W M F) : W.card ≤ 8 := by
  obtain ⟨E,B,G,p⟩ := c.assign
  have h := p.limit
  rw [c.number] at h
  exact ceiling h p.estimate

theorem Allocation.exact (p : Allocation W M F E B' G) (w : W.card = 8) :
    (∀ x ∈ W, freq G x = 2 ∨ freq G x = 3) ∧ paid W M F B' G = opened W G := by
  have k := p.combined
  rw [tri,card_powersetCard,p.number,w] at k
  have v := pressure p.base
  rw [w] at v
  have b := paid_le (W:=W) (M:=M) (F:=F) (B':=B') (G:=G)
  have := card_le_card b
  norm_num [Nat.choose] at k
  exact ⟨fun _ h => balanced p.base (by rw [w]; omega) h,eq_of_subset_of_card_le b (by omega)⟩

end FracDenom.OpenPaths
