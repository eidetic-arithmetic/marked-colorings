/-
One real unit is split among the classes over each anchor position.
Rounding these weights up costs at most the number of supported
columns minus the number of positions.
-/
import FracDenom.Words

open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace FracDenom
variable {V I C : Type} [Fintype C] [DecidableEq V] {s : ℕ}

structure LetterCover (G : SimpleGraph V) (a : V) (b : I → V) (w : Fin s → I → Bool)
    (J : C → Finset V) (tag : C → Fin s) (x : C → ℝ) : Prop where
  indep : ∀ c, G.IsIndepSet (J c : Set V)
  marks : ∀ c, a ∈ J c → ∀ i, b i ∈ J c ↔ w (tag c) i = true
  nonneg : ∀ c, 0 ≤ x c
  cover : ∀ v, v ≠ a → (s : ℝ) ≤ ∑ c ∈ univ.filter (fun c => v ∈ J c), x c
  unit : ∀ j, ∑ c ∈ univ.filter (fun c => a ∈ J c ∧ tag c = j), x c = 1

namespace LetterCover
noncomputable section
variable {G : SimpleGraph V} {a : V} {b : I → V} {w : Fin s → I → Bool}
    {J : C → Finset V} {tag : C → Fin s} {x : C → ℝ}
    (h : LetterCover G a b w J tag x)
include h

lemma anchor : ∑ c ∈ univ.filter (fun c => a ∈ J c), x c = (s : ℝ) := by
  rw [← sum_fiberwise _ tag]
  simp_rw [Finset.filter_filter,h.unit]
  simp

lemma one (c : C) (hc : a ∈ J c) : x c ≤ 1 := by
  rw [← h.unit (tag c)]
  exact single_le_sum (fun d _ => h.nonneg d) (mem_filter.mpr ⟨mem_univ _,hc,rfl⟩)

lemma select (j : Fin s) : ∃ c, a ∈ J c ∧ tag c = j ∧ 0 < ⌈x c⌉₊ := by
  by_contra! hn
  have hh : ∑ c ∈ univ.filter (fun c => a ∈ J c ∧ tag c = j), x c ≤ 0 := by
    apply sum_nonpos
    intro c hc
    obtain ⟨-,ha,ht⟩ := mem_filter.mp hc
    exact le_of_not_gt fun hx => (hn c ha ht).not_gt (Nat.ceil_pos.mpr hx)
  rw [h.unit] at hh
  norm_num at hh

open Classical in
lemma ceil_cost :
    ((∑ c, ⌈x c⌉₊ : ℕ) : ℝ) + s ≤ ∑ c, x c + (Loads.support x).card := by
  have hb (c) : (⌈x c⌉₊ : ℝ) + (if a ∈ J c then x c else 0) ≤
      x c + (if x c ≠ 0 then 1 else 0) := by
    by_cases hz : x c = 0
    · simp [hz]
    rw [ite_eq_left (show x c ≠ 0 from hz)]
    by_cases ha : a ∈ J c
    · have hu : ⌈x c⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using h.one c ha)
      have hur : (⌈x c⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hu
      simp only [ha,↓reduceIte]; linarith
    · simp only [ha,↓reduceIte,add_zero]; exact (Nat.ceil_lt_add_one (h.nonneg c)).le
  have hs := Finset.sum_le_sum (s := univ) fun c _ => hb c
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,h.anchor] at hs
  simpa [Loads.support] using hs

lemma toWord : WordOccurs G a b w (∑ c, ⌈x c⌉₊) := by
  classical
  let A := Σ c, Fin ⌈x c⌉₊
  let D (v) : Finset A := univ.filter fun k => v ∈ J k.1
  have hd : ∀ ⦃v z⦄, G.Adj v z → Disjoint (D v) (D z) := by
    intro v z e; rw [Finset.disjoint_left]
    intro o hv hz
    exact h.indep o.1 (mem_filter.mp hv).2 (mem_filter.mp hz).2 e.ne e
  have hc (v) : s ≤ (D v).card := by
    have he : (D v).card = ∑ c ∈ univ.filter (fun c => v ∈ J c), ⌈x c⌉₊ := by
      unfold D A
      rw [Finset.card_filter,Fintype.sum_sigma,Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by by_cases h : v ∈ J c <;> simp [h]
    have hl : (s : ℝ) ≤ ∑ c ∈ univ.filter (fun c => v ∈ J c), x c := by
      by_cases hv : v = a
      · subst v; exact h.anchor.ge
      · exact h.cover v hv
    rw [he]
    exact_mod_cast hl.trans (Finset.sum_le_sum fun c _ => Nat.le_ceil (x c))
  choose t ht hj hp using h.select
  let e (j) : A := ⟨t j,⟨0,hp j⟩⟩
  have hi : Function.Injective e := by
    intro j k h'
    exact (hj j).symm.trans ((congrArg tag (congrArg Sigma.fst h')).trans (hj k))
  obtain ⟨f,hf⟩ := Fold.trim_keep D hc hd (univ.image e)
    (by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin])
  have hm (j : Fin s) (v) : e j ∈ f.colors v ↔ v ∈ J (t j) := by
    rw [hf _ (mem_image_of_mem e (mem_univ j))]
    simp [D,e]
  refine ⟨A,inferInstance,inferInstance,f,by simp [A,Fintype.card_sigma],
    e,hi,fun j => (hm j _).mpr (ht j),fun j i => ?_⟩
  rw [hm,h.marks _ (ht j),hj]


variable [Fintype V]

theorem sparse : ∃ y, LetterCover G a b w J tag y ∧ ∑ c, y c ≤ ∑ c, x c ∧
    (Loads.support y).card ≤ (Fintype.card V - 1) + s := by
  classical
  let R := {v : V // v ≠ a} ⊕ Fin s
  let M : R → C → ℝ := Sum.elim (fun v c => if v.1 ∈ J c then 1 else 0)
    (fun j c => if a ∈ J c ∧ tag c = j then 1 else 0)
  obtain ⟨y,hy,hc⟩ := Loads.sparsify M x h.nonneg
  refine ⟨y,⟨h.indep,h.marks,hy.nonneg,fun v hv => ?_,fun j => ?_⟩,hy.total,?_⟩
  · refine (h.cover v hv).trans_eq ?_
    simpa only [Loads.value,M,Sum.elim_inl,ite_mul,one_mul,zero_mul,Finset.sum_filter]
      using (hy.same (.inl ⟨v,hv⟩)).symm
  · refine Eq.trans ?_ (h.unit j)
    simpa only [Loads.value,M,Sum.elim_inr,ite_mul,one_mul,zero_mul,Finset.sum_filter]
      using hy.same (.inr j)
  · have he : Fintype.card {v : V // v ≠ a} = Fintype.card V - 1 := by
      simp
    simpa only [R,Fintype.card_sum,Fintype.card_fin,he] using hc

/-- The rounding loss is independent of both the number of marks
and the number of named positions. -/
theorem round : ∃ n, WordOccurs G a b w n ∧
    (n : ℝ) ≤ ∑ c, x c + ((Fintype.card V - 1 : ℕ) : ℝ) := by
  obtain ⟨y,hy,ht,hk⟩ := h.sparse
  have he : ((Loads.support y).card : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) + s := by
    exact_mod_cast hk
  exact ⟨_,hy.toWord,by linarith [hy.ceil_cost]⟩

end
end LetterCover
end FracDenom
