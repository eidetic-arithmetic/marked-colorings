/-
A wide row remains wide when one of its available letters is replaced.
-/
import FracDenom.MedianFull

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω : Type} [DecidableEq α] [DecidableEq Ω] {t c : ℕ}
    {U V : α → Finset Ω} {E A B : Finset α} {x y z : α} {a b : Ω}

def Wide (t : ℕ) (U : α → Finset Ω) (A : Finset α) : Prop :=
  ¬ Narrow t (fun i : A => U i.val)

def Fan (t : ℕ) (U : α → Finset Ω) (A : Finset α) : Prop :=
  ∃ f : A → Ω, Function.Injective f ∧ ∃ S : Finset Ω, S.card+1 = t ∧
    ∀ i : A, f i ∉ S ∧ U i.val = insert (f i) S

structure Tests (c t : ℕ) (U : α → Finset Ω) (E : Finset α) : Prop where
  enough : 3 ≤ c
  room : c+1 ≤ E.card
  size : ∀ x ∈ E, (U x).card = t
  full : ∀ A ⊆ E, A.card = c+1 → Wide t U A → Fan t U A

def Active (c t : ℕ) (U : α → Finset Ω) (E : Finset α) :=
  ∃ A ⊆ E, A.card = c+1 ∧ Wide t U A

omit [DecidableEq α] [DecidableEq Ω] in
theorem Wide.mono (h : Wide t U A) (hs : A ⊆ B) : Wide t U B := by
  rintro ⟨T,ht,hg⟩
  exact h ⟨T,ht,fun i => hg ⟨_,hs i.property⟩⟩

omit [DecidableEq α] in
theorem Fan.wide (h : Fan t U A) (hs : B ⊆ A) (hb : 3 ≤ B.card) : Wide t U B := by
  obtain ⟨f,hf,S,he,hu⟩ := h
  let g (i : B) : A := ⟨i.val,hs i.property⟩
  have hg : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun x : A => (x.val : α)) e)
  exact distinct_wide (hf.comp hg) he (fun j => hu (g j)) (by simpa using hb)

theorem Tests.step (h : Tests c t U E) (ha : A ⊆ E) (he : A.card = c+1)
    (hb : B.card = c+1) (hn : (A ∪ B).card ≤ c+1+1) (hw : Wide t U A) : Wide t U B := by
  have hl := card_union_add_card_inter A B
  have ht := h.enough
  exact ((h.full A ha he hw).wide (B := A ∩ B) inter_subset_left (by omega)).mono inter_subset_right

theorem Tests.all (h : Tests c t U E) {A : Finset α} (ha : A ⊆ E) (he : A.card = c+1)
    (hu : Wide t U A) (hb : B ⊆ E) (hv : B.card = c+1) : Wide t U B := by
  by_cases eq : A = B
  · exact eq ▸ hu
  obtain ⟨a,b,C,hc,hk,hl,-,hg⟩ := Palettes.closer (he.trans hv.symm) eq
  have hw := h.step ha he (hk.trans he) (hc.close.union (hk.trans he)) hu
  exact h.all (hg.trans (union_subset ha hb)) (hk.trans he) hw hb hv
termination_by (A \ B).card

theorem Tests.fan (h : Tests c t U E) (u : Active c t U E) (hb : B ⊆ E)
    (hv : B.card = c+1) : Fan t U B := by
  obtain ⟨A,ha,he,hu⟩ := u
  exact h.full _ hb hv (h.all ha he hu hb hv)

end FracDenom.Median
