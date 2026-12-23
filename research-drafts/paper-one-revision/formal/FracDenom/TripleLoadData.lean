/-
Covers with extra demand at prescribed letters.
-/
import FracDenom.OpenPathsMixed

open Finset
namespace FracDenom.TripleLoad

open Triples OpenPaths
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}


noncomputable def occ (M : Finset I) (F : I → Finset (Finset V)) (e : Finset V) :=
  M.filter (fun i => e ∈ F i)

@[simp] theorem occ_iff : i ∈ occ M F e ↔ i ∈ M ∧ e ∈ F i := mem_filter

noncomputable def need (d : V → ℕ) (e : Finset V) := 1 + ∑ x ∈ e, d x
noncomputable def extra (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    (e : Finset V) := (occ M F e).card - need d e
noncomputable def slack (W : Finset V) (M : Finset I) (F : I → Finset (Finset V))
    (d : V → ℕ) := ∑ e ∈ tri W, extra M F d e
noncomputable def deg (M : Finset I) (F : I → Finset (Finset V)) (x : V) :=
  ∑ i ∈ M, freq (F i) x

structure Load (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    : Prop where
  wide : 7 ≤ W.card
  full : ∀ i ∈ M, Full W (F i)
  meet : ∀ ⦃e⦄, e ∈ tri W → need d e ≤ (occ M F e).card
  number : M.card+4 ≤ W.card + ∑ x ∈ W, d x

theorem Load.use (p : Load W M F d) (l : e ∈ tri W) : ∃ i ∈ M, e ∈ F i := by
  have h := p.meet l
  unfold need at h
  obtain ⟨i,k⟩ := card_pos.mp (show 0 < (occ M F e).card by omega)
  exact ⟨i,occ_iff.mp k⟩

theorem Load.count (p : Load W M F d) (l : e ∈ tri W) :
    (occ M F e).card = need d e + extra M F d e := (Nat.add_sub_of_le (p.meet l)).symm

theorem through_one (h : x ∈ W) : freq (tri W) x = (W.card-1).choose 2 := by
  have r : (atLetter (tri W) x).image (·.erase x) = pairs (W.erase x) := by
    ext f
    constructor
    · intro k
      obtain ⟨e,l,rfl⟩ := mem_image.mp k
      obtain ⟨a,b⟩ := at_iff.mp l
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ (down a),size (tri_del a b)⟩
    intro k
    have t := tri_add (mem_powersetCard.mpr
      ⟨(down k).trans (erase_subset ..),size k⟩) h
      (show x ∉ f from fun u => (mem_erase.mp (down k u)).1 rfl)
    exact mem_image.mpr ⟨_,at_iff.mpr ⟨t,mem_insert_self ..⟩,
      erase_insert fun u => (mem_erase.mp (down k u)).1 rfl⟩
  have s := congrArg Finset.card r
  rwa [card_image_of_injOn (erase_inj (fun _ i => (at_iff.mp i).2)),
    pairs,card_powersetCard,card_erase_of_mem h] at s

theorem sum_need {S : Finset (Finset V)} (s : S ⊆ tri W) (d : V → ℕ) :
    ∑ e ∈ S, need d e = S.card + ∑ x ∈ W, freq S x * d x := by
  have q (e) (i : e ∈ S) :
      ∑ x ∈ e, d x = ∑ x ∈ W, if x ∈ e then d x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (down (s i))]
  simp only [need,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl q,sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]; rfl

theorem total_need (W : Finset V) (d : V → ℕ) :
    ∑ e ∈ tri W, need d e =
      W.card.choose 3 + (W.card-1).choose 2 * ∑ x ∈ W, d x := by
  rw [sum_need (W:=W) Subset.rfl,mul_sum]
  refine congrArg₂ (· + ·) (card_powersetCard ..) (sum_congr rfl ?_)
  intro x h
  rw [through_one h]

end FracDenom.TripleLoad
