/-
Induct downwards over a fixed subset. At each step one prescribed letter can be released.
-/
import FracDenom.MedianExtend

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω α : Type} [DecidableEq Ω] [DecidableEq α] {s t : ℕ} {d : α} {H K T : Finset α}
variable {X Y Z : Cell α s} {U : Cell α s → Finset Ω} {P Q : Cell α s → List Ω}

theorem Wider.closed (w : Wider U H d P Q) (f : Flat U)
    (c : Closed U (insert d H) P) (hh : H.card < s) : Closed U H Q := by
  refine ⟨w.clean,?_⟩
  intro X Y hx hy T ht hi hj
  by_cases he : d ∈ X.val
  · rw [w.old X he]
    by_cases hf : d ∈ Y.val
    · rw [w.old Y hf]
      exact c.glue (insert_subset he hx) (insert_subset hf hy) ht hi hj
    exact (w.reach Y hy hf X (insert_subset he hx) (contained hi hj ht he hf)).symm
  by_cases hf : d ∈ Y.val
  · rw [w.old Y hf]
    exact w.reach X hx he Y (insert_subset hf hy) (contained hj hi ht hf he)
  exact w.fresh f hx hy he hf hi hj ht hh

theorem Flat.on_cone [Fintype α] (f : Flat U) (h : s ≤ Fintype.card α)
    {H : Finset α} (hh : H.card ≤ s) : ∃ P, Closed U H P := by
  rcases hh.eq_or_lt with he|he
  · exact ⟨_,closed_end U he⟩
  have ht : H ≠ univ := fun eq => (he.trans_le h).ne (by rw [eq,card_univ])
  obtain ⟨d,hd⟩ : ∃ d, d ∉ H := by
    by_contra! hn
    exact ht (eq_univ_of_forall hn)
  obtain ⟨P,hp⟩ := f.on_cone h (H := insert d H) (by rw [card_insert_of_notMem hd]; omega)
  obtain ⟨Q,hq⟩ := widen f hp he hd
  exact ⟨Q,hq.closed f hp he⟩
termination_by s-H.card
decreasing_by rw [card_insert_of_notMem hd]; omega

def edges (X Y : Cell α s) := Disjoint X.val Y.val

theorem Flat.track [Fintype α] (f : Flat U) (h : Fintype.card α = 2*s+1) :
    ∃ P, Track edges U P := by
  obtain ⟨P,hp⟩ := f.on_cone (by omega) (H := ∅) (by simp)
  refine ⟨P,hp.clean,?_⟩
  intro X Y Z hx hy a b ha hb he
  have hc : (Z.valᶜ).card = s+1 := by rw [card_compl,h,Z.property]; omega
  exact hp.glue (empty_subset X.val) (empty_subset Y.val) hc
    (fun _ hu => mem_compl.mpr (disjoint_left.mp hx hu))
    (fun _ hu => mem_compl.mpr (disjoint_left.mp hy hu))
    ha hb he

theorem linked [Fintype α] (h : Fintype.card α = 2*s+1) :
    Link (edges (s := s) (α := α)) := by
  refine ⟨fun e => Disjoint.symm e,?_,?_⟩
  · intro X
    obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show s ≤ (X.valᶜ).card by
      rw [card_compl,h,X.property]; omega)
    exact ⟨⟨T,he⟩,disjoint_right.mpr (fun _ hu => mem_compl.mp (ht hu))⟩
  intro β g hg
  apply exchanges
  intro X Y he
  obtain ⟨Z,hz,hh⟩ := exists_subset_card_eq (show s ≤ ((X.val ∪ Y.val)ᶜ).card by
    rw [card_compl,h]; omega)
  have hd : Disjoint (X.val ∪ Y.val) Z := disjoint_right.mpr (fun _ hu => mem_compl.mp (hz hu))
  exact hg X Y ⟨Z,hh⟩ (hd.mono_left subset_union_left) (hd.mono_left subset_union_right)

end FracDenom.Median
