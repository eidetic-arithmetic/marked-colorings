/-
A coloring on all unordered pairs of two blocks, with the other blocks following one row.
-/
import FracDenom.EdgeGridClassify
import FracDenom.WitnessAxis

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}
variable [Fintype Ω] {F : I → Finset V → Finset Ω}
variable {α β : ℕ} {l : Ω → Option (V ⊕ I)}

structure Array (t : ℕ) (F : I → Finset V → Finset Ω) : Prop where
  size : 3 ≤ Fintype.card I
  double : Fintype.card V = 2*Fintype.card I
  names : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I
  lists : ∀ r e, e.card = 2 → (F r e).card = t
  apart : ∀ ⦃r s e f⦄, e.card = 2 → f.card = 2 → r ≠ s → Disjoint e f →
    Disjoint (F r e) (F s f)

noncomputable def trace (F : I → Finset V → Finset Ω) (o : Ω) (r : I) :=
  (pairs (univ : Finset V)).filter fun e => o ∈ F r e

omit [Fintype I] [Fintype Ω] in
theorem mem_trace : e ∈ trace F o r ↔ e.card = 2 ∧ o ∈ F r e := by
  simp [trace,mem_powersetCard]

theorem Array.cross (p : Array t F) (o : Ω) (n : r ≠ s) :
    Cross (trace F o r) (trace F o s) := by
  intro e h f k
  obtain ⟨i,u⟩ := mem_trace.mp h
  obtain ⟨j,v⟩ := mem_trace.mp k
  exact meet_iff.mpr fun g => disjoint_left.mp (p.apart i j n g) u v

def Marks (F : I → Finset V → Finset Ω) (o : Ω) : Option (V ⊕ I) → Prop
  | some (.inl x) => ∀ r, Through (trace F o r) x
  | some (.inr r) => ∀ s, (trace F o s).Nonempty → r = s
  | none => Free (trace F o)

theorem Array.marks (p : Array t F) (o : Ω) : ∃ w, Marks F o w := by
  by_cases h : ∃ b, ∀ r, Through (trace F o r) b
  · obtain ⟨b,l⟩ := h
    exact ⟨some (.inl b),l⟩
  by_cases k : ∃ r, ∀ s, (trace F o s).Nonempty → r = s
  · obtain ⟨r,l⟩ := k
    exact ⟨some (.inr r),l⟩
  refine ⟨none,show Free (trace F o) from ⟨fun he => (mem_trace.mp he).1,
    fun n => p.cross o n,?_,?_⟩⟩
  · intro b
    by_contra! j
    exact h ⟨b,fun r _ he => j r _ he⟩
  intro r
  by_contra! j
  apply k
  refine ⟨r,fun s hs => ?_⟩
  by_contra n
  exact hs.ne_empty (j s (Ne.symm n))

noncomputable def tags (l : Ω → Option (V ⊕ I)) (w : Option (V ⊕ I)) :=
  univ.filter fun o => l o = w

omit [Fintype I] [Fintype V] in
theorem mem_tags {w : Option (V ⊕ I)} : o ∈ tags l w ↔ l o = w := by simp [tags]

theorem tag_total (l : Ω → Option (V ⊕ I)) :
    (∑ x, (tags l (some (.inl x))).card) + (∑ r, (tags l (some (.inr r))).card) +
      (tags l none).card = Fintype.card Ω := by
  have h := card_eq_sum_card_fiberwise (s:=univ) (f:=l) (t:=univ) (fun _ _ => mem_univ _)
  rw [Fintype.sum_option,Fintype.sum_sum_type,card_univ] at h
  change Fintype.card Ω = (tags l none).card +
    ((∑ x, (tags l (some (.inl x))).card) + ∑ r, (tags l (some (.inr r))).card) at h
  omega

end FracDenom.EdgeGrid
