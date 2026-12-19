/-
A coloring using only the indicated letters has constant multiplicity
within each factor. Its named alphabet splits as a disjoint union of
whole copies of the factor alphabets.
-/
import FracDenom.ProductLetters

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I Ω : Type} {p k s t : ℕ} {P : I → Layer p k} {i : I}
    [Nonempty I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

structure Reading (f : Fold (graph P) Ω s) where
  atName : Ω → Name P
  exact : ∀ o, Exact (P (atName o).1)
  rule : ∀ o v, o ∈ f.colors v ↔ shows (atName o) v

variable (h : Ratio p k) {f : Fold (graph P) Ω s}

omit [DecidableEq I] in
include h in
theorem reading [Fintype I] (q : Fold (graph P) Ω (k*t)) (hn : Fintype.card Ω = p*t) :
    Nonempty (Reading q) := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  choose z hz b hb using fun o => star h q hn o
  exact ⟨⟨fun o => ⟨z o,b o⟩,hz,hb⟩⟩

namespace Reading
variable (r : Reading f)

def copies (z : Name P) := Fintype.card {o // r.atName o = z}

theorem copies_eq {u v : Point P} {a b : Letter (P i)} (m : Move i a b u v) :
    r.copies ⟨i,a⟩ = (f.colors u \ f.colors v).card := by
  rw [copies,Fintype.card_subtype]
  congr 1
  ext o
  simp only [mem_filter,mem_univ,true_and,mem_sdiff,r.rule,m.drops]

include h

theorem uniform (a b : Letter (P i)) : r.copies ⟨i,a⟩ = r.copies ⟨i,b⟩ := by
  by_cases e : a = b
  · rw [e]
  obtain ⟨u,v,m⟩ := exchange h (i := i) e
  rw [r.copies_eq m,r.copies_eq m.flip]
  have hu := card_sdiff_add_card_inter (f.colors u) (f.colors v)
  have hv := card_sdiff_add_card_inter (f.colors v) (f.colors u)
  rw [f.size] at hu
  rw [f.size,inter_comm] at hv
  omega

omit [DecidableEq I] [Fintype Ω] [DecidableEq Ω] in
theorem unique (q : Reading f) : r.atName = q.atName := by
  funext o
  exact separate_names h (fun v => (r.rule o v).symm.trans (q.rule o v))

theorem counts : ∃ m : I → ℕ, (∀ z, r.copies z = m z.1) ∧ ∀ i, m i ≠ 0 → Exact (P i) := by
  let b (i) := ((P i).start h).some
  let m (i) := r.copies ⟨i,b i⟩
  refine ⟨m,fun z => r.uniform h z.2 (b z.1),fun i hi => ?_⟩
  obtain ⟨⟨o,ho⟩⟩ := Fintype.card_pos_iff.mp (show 0 < r.copies ⟨i,b i⟩ from
    Nat.pos_of_ne_zero hi)
  have he := r.exact o
  rw [ho] at he
  exact he

end Reading

abbrev Copies {I : Type} {p k : ℕ} (P : I → Layer p k) (m : I → ℕ) :=
  Σ z : Name P, Fin (m z.1)

include h in
theorem split [Fintype I] (f : Fold (graph P) Ω (k*t)) (hn : Fintype.card Ω = p*t) :
    ∃ (m : I → ℕ) (e : Copies P m ≃ Ω), (∀ i, m i ≠ 0 → Exact (P i)) ∧
      ∀ u v, e u ∈ f.colors v ↔ shows u.1 v := by
  obtain ⟨r⟩ := reading h f hn
  obtain ⟨m,hm,he⟩ := r.counts h
  let g (z : Name P) : {o // r.atName o = z} ≃ Fin (m z.1) := Fintype.equivFinOfCardEq (hm z)
  let e : Copies P m ≃ Ω :=
    (Equiv.sigmaCongrRight (fun z => (g z).symm)).trans (Equiv.sigmaFiberEquiv r.atName)
  refine ⟨m,e,he,?_⟩
  intro u v
  have hu : r.atName (e u) = u.1 := ((g u.1).symm u.2).property
  rw [r.rule,hu]

end FracDenom.Palettes
