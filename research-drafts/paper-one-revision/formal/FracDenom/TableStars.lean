/-
For a sufficiently large alphabet, a maximum family of
pairwise a-intersecting t-sets contains a common a-set.
We need only an elementary estimate on the alphabet size.
-/
import FracDenom.TableRank
import FracDenom.SelectBlock

open Finset
namespace FracDenom.Interpolation
open Selection
variable {Ω : Type} [DecidableEq Ω] {U T X Y : Finset Ω}
    {A : Finset (Finset Ω)} {t a n : ℕ}

def column (U : Finset Ω) (t : ℕ) (T : Finset Ω) :=
  (U.powersetCard t).filter (T ⊆ ·)

@[simp] theorem mem_column :
    X ∈ column U t T ↔ X ∈ U.powersetCard t ∧ T ⊆ X :=
  mem_filter

theorem column_size (ht : T ∈ U.powersetCard a) (ha : a ≤ t) :
    (column U t T).card = (U.card-a).choose (t-a) := by
  obtain ⟨h,e⟩ := mem_powersetCard.mp ht
  rw [column,card_filter_powersetCard_subset T U t h (e.trans_le ha),e]

theorem rare (ha : a < t) (hn : t+2^t*t*t < n) :
    2^t*(t*((n-(a+1)).choose (t-(a+1)))) < (n-a).choose (t-a) := by
  have h₁ : n-(a+1)+1 = n-a := by omega
  have h₂ : t-(a+1)+1 = t-a := by omega
  have h := Nat.add_one_mul_choose_eq (n-(a+1)) (t-(a+1))
  rw [h₁,h₂] at h
  have hu : 2^t*t*(t-a) < n-a := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le t a)) (by omega)
  have hp : 0 < (n-(a+1)).choose (t-(a+1)) := Nat.choose_pos (by omega)
  apply lt_of_mul_lt_mul_right (a := t-a)
  calc
    _ = 2^t*t*(t-a)*(n-(a+1)).choose (t-(a+1)) := by ring
    _ < _ := (Nat.mul_lt_mul_of_pos_right hu hp).trans_eq h
  exact Nat.zero_le _

theorem smaller_column (hU : A ⊆ U.powersetCard t)
    (hi : ∀ X ∈ A, ∀ Y ∈ A, a ≤ (X ∩ Y).card)
    (ht : T ∈ U.powersetCard a) (ha : a < t)
    (hD : ∃ D ∈ A, ¬T ⊆ D) :
    (A.filter (T ⊆ ·)).card ≤ t*((U.card-(a+1)).choose (t-(a+1))) := by
  obtain ⟨D,hd,hn⟩ := hD
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (hU hd)
  obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp ht
  let B := fun x => column U t (insert x T)
  have hs : A.filter (T ⊆ ·) ⊆ (D \ T).biUnion B := by
    intro X hx
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    have hl : ¬D ∩ X ⊆ T := fun e => hn
      ((eq_of_subset_of_card_le e (h₄.trans_le (hi D hd X hh))).symm.subset.trans
        inter_subset_left)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hl
    obtain ⟨hv,hu⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hv,hx'⟩,
      mem_column.mpr ⟨hU hh,insert_subset hu he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans
    (sum_cap _ ((card_le_card sdiff_subset).trans_eq h₂) ?_))
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  exact (column_size (mem_powersetCard.mpr
    ⟨insert_subset (h₁ hx) h₃,by rw [card_insert_of_notMem hx',h₄]⟩) ha).le

end FracDenom.Interpolation
