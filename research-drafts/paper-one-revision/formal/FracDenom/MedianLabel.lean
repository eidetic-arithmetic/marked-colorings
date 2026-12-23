/-
A wide row has a unique name for each letter, determined by comparison against any different choice.
-/
import FracDenom.MedianTriple

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω : Type} [DecidableEq α] [DecidableEq Ω] {t c : ℕ}
    {U V : α → Finset Ω} {E A B : Finset α} {x y z : α} {a b : Ω}

def Label (U : α → Finset Ω) (E : Finset α) (x : α) (a : Ω) :=
  ∀ y ∈ E, y ≠ x → U x \ U y = {a}

omit [DecidableEq α] in
theorem witness {E : Finset α} (h : 1 < E.card) (x : α) : ∃ y ∈ E, y ≠ x := by
  obtain ⟨y,hy,z,hz,hn⟩ := one_lt_card.mp h
  by_cases he : y = x
  · subst y; exact ⟨_,hz,hn.symm⟩
  exact ⟨_,hy,he⟩

omit [DecidableEq α] in
theorem Label.eq (h : Label U E x a) (g : Label U E x b) (he : 1 < E.card) : a = b := by
  obtain ⟨y,hy,hn⟩ := witness he x
  exact singleton_inj.mp ((h y hy hn).symm.trans (g y hy hn))

omit [DecidableEq α] in
theorem Label.mem (h : Label U E x a) (he : 1 < E.card) : a ∈ U x := by
  obtain ⟨y,hy,hn⟩ := witness he x
  exact (mem_sdiff.mp (show a ∈ U x \ U y by rw [h y hy hn]; simp)).1

omit [DecidableEq α] in
theorem Label.away (h : Label U E x a) (hy : y ∈ E) (hn : y ≠ x) : a ∉ U y :=
  (mem_sdiff.mp (show a ∈ U x \ U y by rw [h y hy hn]; simp)).2

omit [DecidableEq α] in
theorem fan_letter {S : Finset Ω} {f : A → Ω} (hf : Function.Injective f)
    (hu : ∀ i : A, f i ∉ S ∧ U i.val = insert (f i) S)
    (hx : x ∈ A) : Label U A x (f ⟨_,hx⟩) := by
  intro y hy he
  let i : A := ⟨x,hx⟩
  let j : A := ⟨y,hy⟩
  have hn : f i ≠ f j := fun h => he ((congrArg (fun a : A => a.val) (hf h)).symm)
  change U i.val \ U j.val = {f i}
  rw [(hu i).2,(hu j).2]
  ext b
  simp only [mem_sdiff,mem_insert,mem_singleton]
  have := (hu i).1
  grind

theorem Tests.label (h : Tests c t U E) (u : Active c t U E) (hx : x ∈ E) :
    ∃ a, Label U E x a := by
  obtain ⟨y,hy,hn⟩ := witness (by have := h.room; have := h.enough; omega : 1 < E.card) x
  obtain ⟨A,ha,hb,hx',hy',-⟩ := h.three hx hy hy
  obtain ⟨f,hf,S,-,hu⟩ := h.fan u ha hb
  refine ⟨f ⟨_,hx'⟩,?_⟩
  intro z hz he
  obtain ⟨B,hb',hv,h1,h2,h3⟩ := h.three hx hy hz
  obtain ⟨g,hg,T,-,hw⟩ := h.fan u hb' hv
  rw [fan_letter hg hw h1 z h3 he,← fan_letter hg hw h1 y h2 hn,fan_letter hf hu hx' y hy' hn]

end FracDenom.Median
