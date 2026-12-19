/-
Fix the exterior symbols globally. A palette P of 3t+d symbols contains
the first two bins and t symbols from the third. The third bin's surplus
is never used as an input symbol.
-/
import FracDenom.CircleBalance
import FracDenom.CircleRead

open Finset
namespace FracDenom.Rings

variable {p k s t n d : ℕ} [NeZero p] {m : ZMod p → ℕ}
    {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {c : Ω → ZMod p} {P C W : Finset Ω}

structure Stock (m : ZMod p → ℕ) (c : Ω → ZMod p) (P : Finset Ω) (t d : ℕ) : Prop where
  size : ∀ i, (bins c {i}).card = m i
  card : P.card = 3*t+d
  guard : ∀ o, c o = 0 ∨ c o = 1 → o ∈ P
  inside : P ⊆ pool c

variable (h : Ratio p k)

lemma distinct (h : Ratio p k) :
    (0 : ZMod p) ≠ 1 ∧ (0 : ZMod p) ≠ 2 ∧ (1 : ZMod p) ≠ 2 := by
  have h1 : (1 : ZMod p).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (show 1 < p by have := h.three; omega))
  simp only [ne_eq,← (ZMod.val_injective p).eq_iff,ZMod.val_zero,h1,two_val h]
  decide

include h in
theorem stock (b : Balanced p k s t n d m) :
    ∃ (c : Fin n → ZMod p) (P : Finset (Fin n)), Stock m c P t d := by
  obtain ⟨c,-,hc⟩ := list_of_counts m b.total
  have hs (i) : (bins c {i}).card = m i := by
    rw [bins,hc (· ∈ ({i} : Finset (ZMod p)))]
    simp [Finset.sum_filter]
  obtain ⟨e,f,g⟩ := distinct h
  obtain ⟨R,hr,hR⟩ := exists_subset_card_eq (b.third.trans_eq (hs 2).symm)
  let B := bins c {0,1}
  have hb : B.card = t+(t+d) := by
    rw [show B = bins c {0,1} from rfl,bin_sum,sum_pair e,hs,hs,b.first,b.second]
  have hd : Disjoint B R := by
    refine (show Disjoint B (bins c {2}) from ?_).mono_right hr
    rw [Finset.disjoint_left]
    intro o ho ho'
    rw [mem_bins,mem_singleton] at ho'
    simp [B,ho',Ne.symm f,Ne.symm g] at ho
  refine ⟨c,B ∪ R,hs,?_,fun o ho => mem_union_left _ ?_,?_⟩
  · rw [card_union_of_disjoint hd,hb,hR]; omega
  · simpa [B] using ho
  · intro o ho
    rw [pool,mem_bins,active]
    rcases mem_union.mp ho with ho | ho
    · simp only [B,mem_bins,mem_insert,mem_singleton] at ho
      simp only [mem_insert,mem_singleton]; tauto
    · simp [show c o = 2 from mem_singleton.mp (mem_bins.mp (hr ho))]

/-- The first and third labeled subsets of P. All remaining symbols of
P go into the middle bin. -/
def paint (c : Ω → ZMod p) (P C W : Finset Ω) (o : Ω) : ZMod p :=
  if o ∈ P then if o ∈ C then 0 else if o ∈ W then 2 else 1 else c o

structure Parts (P C W : Finset Ω) (t : ℕ) : Prop where
  fst : C ⊆ P
  snd : W ⊆ P
  left : C.card = t
  right : W.card = t
  disj : Disjoint C W

namespace Stock
variable (q : Stock m c P t d) (u : Parts P C W t)

omit [Fintype Ω] [NeZero p] in
lemma on {o} (ho : o ∈ P) : paint c P C W o ∈ active p := by
  simp only [paint,ite_eq_left ho]
  split_ifs <;> simp [active]

omit [Fintype Ω] [NeZero p] in
lemma outside {o} (ho : o ∉ P) : paint c P C W o = c o := ite_eq_right ho

include h q u

theorem first : bins (paint c P C W) {0} = C := by
  obtain ⟨e,f,-⟩ := distinct h
  ext o
  rw [mem_bins,mem_singleton,paint]
  by_cases ha : o ∈ P
  · rw [ite_eq_left ha]; split_ifs <;> simp_all only [iff_self,Ne.symm e,Ne.symm f]
  · rw [ite_eq_right ha]
    exact iff_of_false (fun ho => ha (q.guard o (Or.inl ho))) (fun ho => ha (u.fst ho))

omit u in
theorem second : bins (paint c P C W) {1} = P \ (C ∪ W) := by
  obtain ⟨e,-,g⟩ := distinct h
  ext o
  rw [mem_bins,mem_singleton,paint,mem_sdiff,mem_union]
  by_cases ha : o ∈ P
  · rw [ite_eq_left ha]; split_ifs <;> simp_all only [Ne.symm g] <;> tauto
  · rw [ite_eq_right ha]
    exact iff_of_false (fun ho => ha (q.guard o (Or.inr ho))) (fun ho => ha ho.1)

theorem third : bins (paint c P C W) {2} = W ∪ (pool c \ P) := by
  obtain ⟨-,f,g⟩ := distinct h
  ext o
  rw [mem_bins,mem_singleton,paint,mem_union,mem_sdiff,pool,mem_bins,active]
  by_cases ha : o ∈ P
  · rw [ite_eq_left ha]
    by_cases hb : o ∈ C
    · simp [hb,ha,f,Finset.disjoint_left.mp u.disj hb]
    · by_cases hw : o ∈ W <;> simp [ha,hb,hw,g]
  · have hc : c o ≠ 0 := fun ho => ha (q.guard o (Or.inl ho))
    have hd : c o ≠ 1 := fun ho => ha (q.guard o (Or.inr ho))
    have hw : o ∉ W := fun ho => ha (u.snd ho)
    simp [ha,hc,hd,hw]

theorem size_paint (b : Balanced p k s t n d m) (i : ZMod p) :
    (bins (paint c P C W) {i}).card = m i := by
  by_cases h0 : i = 0
  · rw [h0,first h q u,u.left,b.first]
  by_cases h1 : i = 1
  · rw [h1,second h q,card_sdiff_of_subset (union_subset u.fst u.snd),
      card_union_of_disjoint u.disj,u.left,u.right,q.card,b.second]
    omega
  by_cases h2 : i = 2
  · obtain ⟨e,f,g⟩ := distinct h
    have hp : (pool c).card = t + (t+d+m 2) := by
      rw [pool,bin_sum,active,sum_insert (by simp [e,f]),sum_pair g,q.size,q.size,q.size,
        b.first,b.second]
    have hd : Disjoint W (pool c \ P) := disjoint_left.mpr
      (fun _ hw ho => (mem_sdiff.mp ho).2 (u.snd hw))
    rw [h2,third h q u,card_union_of_disjoint hd,card_sdiff_of_subset q.inside,hp,u.right,q.card]
    have := b.third
    omega
  have hi : i ∉ active p := by simp [active,h0,h1,h2]
  suffices bins (paint c P C W) {i} = bins c {i} by rw [this,q.size]
  ext o
  rw [mem_bins,mem_singleton,mem_bins,mem_singleton]
  by_cases ha : o ∈ P
  · exact iff_of_false (fun he => hi (he ▸ on ha)) (fun he => hi (he ▸ mem_bins.mp (q.inside ha)))
  · rw [outside ha]

end Stock
end FracDenom.Rings
