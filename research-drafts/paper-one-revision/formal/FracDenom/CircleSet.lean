/-
A maximal-size class in the circular graph consists exactly of the
intervals containing one bin. The proof pairs two potential starting
positions at each nonzero displacement.
-/
import FracDenom.CircleArc

open Finset SimpleGraph
namespace FracDenom.Rings

variable {p k : ℕ} [NeZero p] {A : Finset (ZMod p)}
    {a b : ZMod p} (h : Ratio p k) (hi : (circle p k).IsIndepSet (A : Set (ZMod p)))

private def pick (A : Finset (ZMod p)) (k : ℕ) (a : ZMod p) (i : ℕ) : ZMod p :=
  if a-i ∈ A then a-i else a-i+k

include h hi

private lemma covers (ha : a ∈ A) : A ⊆ (range k).image (pick A k a) := by
  intro b hb
  have hd : ¬ Disjoint (arc k a) (arc k b) := fun he =>
    let e := adj_of_disjoint h.den he
    hi ha hb e.ne e
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨i,h1,rfl⟩ := mem_arc.mp hz
  obtain ⟨j,h2,he⟩ := mem_arc.mp hz'
  by_cases hh : i ≤ j
  · have e : a-((j-i:ℕ):ZMod p) = b := by
      rw [Nat.cast_sub hh]; linear_combination -he
    exact mem_image.mpr ⟨j-i,mem_range.mpr (by omega),by simp [pick,e,hb]⟩
  · let d := k-(i-j)
    have e : a-(d:ZMod p)+k = b := by
      rw [show d=k-(i-j) by rfl,Nat.cast_sub (by omega : i-j ≤ k),Nat.cast_sub (by omega : j ≤ i)]
      linear_combination -he
    have hn : a-(d:ZMod p) ∉ A := by
      intro hm
      have hj := jump h (a-d) (n := k) le_rfl (by have := h.room; omega)
      rw [e] at hj
      exact hi hm hb hj.ne hj
    exact mem_image.mpr ⟨d,mem_range.mpr (by unfold d; omega),by simp [pick,hn,e]⟩

lemma indep_bound : A.card ≤ k := by
  rcases A.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  · exact (card_le_card (covers h hi ha)).trans (card_image_le.trans_eq (card_range _))

private lemma final_position (ha : a ∈ A) : ∃ z ∈ A, z+1 ∉ A := by
  have he : ∃ i : ℕ, a+i ∉ A := by
    have hj := jump h a (n := k) le_rfl (by have := h.room; omega)
    exact ⟨k,fun hn => hi ha hn hj.ne hj⟩
  let i := Nat.find he
  have hn : a+i ∉ A := Nat.find_spec he
  have hp : 0 < i := by
    by_contra! h'
    exact hn (by simpa [Nat.eq_zero_of_le_zero h'])
  refine ⟨a+↑(i-1 : ℕ),?_,?_⟩
  · exact Classical.byContradiction (Nat.find_min he (show i-1 < i by omega))
  · rw [add_assoc,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
    exact hn

theorem indep_star (hc : A.card = k) : ∃ z : ZMod p, ∀ a, a ∈ A ↔ z ∈ arc k a := by
  obtain ⟨a,ha⟩ := card_pos.mp (h.den.trans_eq hc.symm)
  obtain ⟨z,hz,hn⟩ := final_position h hi ha
  have he := eq_of_subset_of_card_le (covers h hi hz)
    (card_image_le.trans ((card_range _).le.trans hc.ge))
  have hall (i) (hi' : i < k) : pick A k z i ∈ A :=
    he.ge (mem_image_of_mem (pick A k z) (mem_range.mpr hi'))
  have hits (i : ℕ) (hi' : i < k) : z-i ∈ A := by
    have hi'' : i ≤ k-1 := by omega
    induction hi'' using Nat.decreasingInduction with
    | self =>
      by_contra hm
      have hw := hall _ hi'
      simp only [pick,hm,↓reduceIte] at hw
      rw [Nat.cast_sub h.den,Nat.cast_one,
        show z-(k-1:ZMod p)+k=z+1 by abel] at hw
      exact hn hw
    | of_succ i he' ih =>
      by_contra hm
      have hw := hall _ hi'
      simp only [pick,hm,↓reduceIte] at hw
      have hj := jump h (z-↑(i+1:ℕ)) (n := k+1) (by omega) (by have := h.room; omega)
      rw [show z-↑(i+1:ℕ)+↑(k+1:ℕ)=z-i+k by push_cast; abel] at hj
      exact hi (ih (by omega)) hw hj.ne hj
  refine ⟨z,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · rw [he] at hx
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hx
    exact mem_arc.mpr ⟨i,mem_range.mp hj,by simp [pick,hits i (mem_range.mp hj)]⟩
  · obtain ⟨i,hj,rfl⟩ := mem_arc.mp hx
    simpa using hits i hj

end FracDenom.Rings
