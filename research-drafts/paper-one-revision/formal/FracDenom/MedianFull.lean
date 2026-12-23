/-
A single wide row forces each row to have one varying name, read identically in every row.
-/
import FracDenom.MedianCharges

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω I J : Type} [DecidableEq Ω] {t c : ℕ} {F : I → J → Finset Ω}
    {A : I → Finset Ω} {B : J → Finset Ω}
variable [Fintype I] [Fintype J] [Fintype Ω]

theorem Grid.full (h : Grid t F) (hn : Fintype.card Ω = Fintype.card I*t+1)
    (hk : Fintype.card J = Fintype.card I+1) {i : I} (hu : ¬ Narrow t (F i)) :
    ∃ f : J → Ω, Function.Injective f ∧ ∀ i, ∃ S : Finset Ω, S.card+1 = t ∧
      ∀ j, f j ∉ S ∧ F i j = insert (f j) S := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨A,B,hb⟩ := h.charges
  obtain ⟨ha,hc⟩ := hb.exact h hn hk hu
  choose f hf using fun j => card_eq_one.mp (hc j)
  have hm (j) : f j ∈ B j := by simp [hf]
  refine ⟨f,?_,fun k => ⟨A k,ha k,fun j => ⟨disjoint_right.mp (hb.apart k j) (hm j),?_⟩⟩⟩
  · intro j k hj
    by_contra he
    exact disjoint_left.mp (hb.distinct he) (hm j) (hj.symm ▸ hm k)
  have he := eq_of_subset_of_card_le (hb.cover k j)
    (by rw [card_union_of_disjoint (hb.apart k j),h.size,hc,ha])
  rw [he,hf,union_comm,singleton_union]

omit [Fintype I] [Fintype Ω] in
theorem distinct_wide {S : Finset Ω} {f : J → Ω} {U : J → Finset Ω} (hf : Function.Injective f)
    (hs : S.card+1 = t) (hu : ∀ j, f j ∉ S ∧ U j = insert (f j) S)
    (he : 3 ≤ Fintype.card J) : ¬ Narrow t U := by
  rintro ⟨T,ht,h⟩
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let Z := univ.image f
  have hv : Z.card = Fintype.card J := by unfold Z; rw [card_image_of_injective _ hf,card_univ]
  have hl : S ⊆ T := (subset_insert (f j) S).trans (by rw [← (hu j).2]; exact h j)
  have hz : Z ⊆ T := by
    intro v e
    obtain ⟨i,-,rfl⟩ := mem_image.mp e
    exact h i (by rw [(hu i).2]; simp)
  have hd : Disjoint S Z := by
    refine disjoint_right.mpr ?_
    intro v e
    obtain ⟨i,-,rfl⟩ := mem_image.mp e
    exact (hu i).1
  have hh := card_le_card (union_subset hl hz)
  rw [card_union_of_disjoint hd,hv] at hh
  omega

theorem Grid.spread (h : Grid t F) (hn : Fintype.card Ω = Fintype.card I*t+1)
    (hk : Fintype.card J = Fintype.card I+1) (he : 3 ≤ Fintype.card J)
    {i : I} (hu : ¬ Narrow t (F i)) (k : I) : ¬ Narrow t (F k) := by
  obtain ⟨f,hf,hv⟩ := h.full hn hk hu
  obtain ⟨S,hs,hj⟩ := hv k
  exact distinct_wide hf hs hj he

end FracDenom.Median
