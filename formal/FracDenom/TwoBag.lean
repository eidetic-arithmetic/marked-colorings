/-
Extend an arbitrary assignment on any part of a bag of size
at most three, preserving every symbol that has been prescribed.
-/
import FracDenom.TwoClosed

open Finset
namespace FracDenom.Two

variable {V Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {n : ℕ} {a : V → ℕ} {D : Lengths V} {i j k : V}
    {S B : Finset V} {X Y : V → Finset Ω}

structure On (n : ℕ) (a : V → ℕ) (D : Lengths V) (S : Finset V)
    (X : V → Finset Ω) : Prop where
  size : ∀ i ∈ S, (X i).card = a i
  compare : ∀ i ∈ S, ∀ j ∈ S, Allows n D i j (dist (X i) (X j))

omit [Fintype Ω] in
theorem On.restrict (r : On n a D B X) (e : S ⊆ B) : On n a D S X :=
  ⟨fun i hi => r.size i (e hi),fun i hi j hj => r.compare i (e hi) j (e hj)⟩

omit [Fintype Ω] in
theorem On.congr (r : On n a D S X) (he : ∀ i ∈ S, Y i = X i) : On n a D S Y := by
  constructor
  · intro i hi; rw [he i hi,r.size i hi]
  · intro i hi j hj; rw [he i hi,he j hj]; exact r.compare _ hi _ hj

namespace Closed
variable (h : Closed n a D) (hn : Fintype.card Ω = n)
include h hn

theorem add_one (hs : S.card ≤ 2) (r : On n a D S X) (k : V) :
    ∃ C : Finset Ω, C.card = a k ∧ ∀ i ∈ S, Allows n D i k (dist (X i) C) := by
  classical
  by_cases he : S = ∅
  · obtain ⟨C,_,hc⟩ := exists_subset_card_eq (show a k ≤ (univ : Finset Ω).card by
      rw [card_univ,hn]; exact h.room _)
    exact ⟨C,hc,by simp [he]⟩
  have ht : ∃ i ∈ S, ∃ j ∈ S, ∀ v ∈ S, v = i ∨ v = j := by
    have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    rcases (show S.card = 1 ∨ S.card = 2 by omega) with he'|he'
    · obtain ⟨i,rfl⟩ := card_eq_one.mp he'
      exact ⟨i,by simp,i,by simp,by simp⟩
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp he'
      exact ⟨i,by simp,j,by simp,by simp⟩
  obtain ⟨i,hi,j,hj,he⟩ := ht
  obtain ⟨C,hc,ha,hb⟩ := h.extend_pair hn (r.size i hi) (r.size j hj) (r.compare i hi j hj) k
  refine ⟨C,hc,fun v hv => ?_⟩
  rcases he v hv with rfl|rfl
  · exact ha
  · exact hb

theorem bag (hs : S ⊆ B) (hb : B.card ≤ 3) (r : On n a D S X) :
    ∃ Y, On n a D B Y ∧ ∀ i ∈ S, Y i = X i := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B ⊆ S
    · exact ⟨X,r.restrict he,fun _ _ => rfl⟩
    obtain ⟨k,hk,hk'⟩ := not_subset.mp he
    have hs' : S ⊆ B.erase k := subset_erase.mpr ⟨hs,hk'⟩
    obtain ⟨Y,hr,hy⟩ := ih _ (erase_ssubset hk) hs' ((card_erase_le ..).trans hb)
    obtain ⟨C,hc,hu⟩ := h.add_one hn (by rw [card_erase_of_mem hk]; omega) hr k
    let Z := Function.update Y k C
    have hz (v) (hv : v ∈ B.erase k) : Z v = Y v := Function.update_of_ne (mem_erase.mp hv).1 _ _
    have ht : Z k = C := Function.update_self ..
    refine ⟨Z,⟨?_,?_⟩,fun v hv => (hz v (hs' hv)).trans (hy v hv)⟩
    · intro i hi
      by_cases e : i = k
      · rw [e,ht,hc]
      · rw [hz _ (mem_erase.mpr ⟨e,hi⟩),hr.size _ (mem_erase.mpr ⟨e,hi⟩)]
    · intro i hi j hj
      by_cases e : i = k
      · rw [e,ht]
        by_cases e' : j = k
        · rw [e',ht,self]; exact h.same _
        · have hm := mem_erase.mpr ⟨e',hj⟩
          rw [hz j hm,comm]
          exact h.flip (hu _ hm)
      have hm := mem_erase.mpr ⟨e,hi⟩
      rw [hz i hm]
      by_cases e' : j = k
      · rw [e',ht]; exact hu _ hm
      have hj' := mem_erase.mpr ⟨e',hj⟩
      rw [hz j hj']
      exact hr.compare _ hm _ hj'

end Closed
end FracDenom.Two
