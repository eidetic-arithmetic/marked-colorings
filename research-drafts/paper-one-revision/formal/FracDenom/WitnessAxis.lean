/-
The least repetition count on a column is the row maximum, attained at least twice.
-/
import FracDenom.WitnessSupply

open Finset SimpleGraph
namespace FracDenom.Witness


open Majority Median Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {G : I → I → Finset Ω}
variable {t b r : ℕ}


noncomputable def axis (G : I → I → Finset Ω) :=
  sInf (Set.range fun i => (echoes fun j => G i j).card)

structure Reading (t : ℕ) (G : I → I → Finset Ω) : Prop where
  sum : axis G + axis (fun i j => G j i) = t
  bound : ∀ j, t - (echoes fun i => G i j).card ≤ axis G
  attain : ∀ j, ∃ k, j ≠ k ∧ t - (echoes fun i => G i k).card = axis G

omit [Fintype I] in
theorem infimum {P : I → ℕ} (h : Minimum P r) : sInf (Set.range P) = r := by
  obtain ⟨i,hi⟩ := h.eq
  have hl := Nat.sInf_le (s:=Set.range P) (Set.mem_range_self i)
  obtain ⟨j,hj⟩ := Nat.sInf_mem (show (Set.range P).Nonempty from ⟨_,i,rfl⟩)
  have := h.low j
  omega

theorem reading (p : Grid t G) (hc : 3 ≤ Fintype.card I)
    (hs : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I) : Reading t G := by
  obtain ⟨R,C,u,v⟩ := supplied p hc
  obtain ⟨r,hr⟩ := minimum hc (fun i => (R i).card)
  obtain ⟨b,hb⟩ := minimum hc (fun j => (C j).card)
  obtain ⟨he,hy,hz⟩ := repeats p hc hs u v hr hb
  have hg : axis G = r := infimum hy
  have hu : mass (fun i => (R i).card) + mass (fun j => (C j).card) = Fintype.card Ω := u.total
  rw [hr.sum,hb.sum] at hu
  rw [← he,mul_add] at hs
  refine ⟨(congrArg₂ (· + ·) hg (infimum hz)).trans he,?_,?_⟩
  · intro j
    have := hz.low j
    omega
  intro j
  obtain ⟨k,hk,ek⟩ := two_rows hb (by omega) j
  have ha : (echoes fun i => G i k) ⊆ C k := by
    intro a ha
    obtain ⟨s,l,hn,ha,ha'⟩ := echo_mem.mp ha
    by_contra hn'
    exact Finset.disjoint_left.mp (v hn)
      ((mem_union.mp (u.cover s k ha)).resolve_right hn')
      ((mem_union.mp (u.cover l k ha')).resolve_right hn')
  have h := card_le_card ha
  have := hz.low k
  exact ⟨k,hk,by omega⟩

end FracDenom.Witness
