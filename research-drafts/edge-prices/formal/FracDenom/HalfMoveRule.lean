/-
Quantitative displacement and a coverage obstruction in every cheapest fold.
-/
import FracDenom.HalfMoveBuild

open Finset SimpleGraph
namespace FracDenom.HalfMove

open scoped Classical
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n z j k m : ℕ}

variable [DecidableEq Ω] {f : Fold G Ω s} {T E H : Finset Ω}

variable [Fintype Ω]


noncomputable def vacant (f : Fold G Ω s) (a b : V) : Finset Ω :=
  univ.filter fun o => o ∉ f.colors a ∧ o ∉ f.colors b ∧
    ∀ v, G.Adj a v → G.Adj b v → o ∉ f.colors v

omit [DecidableEq Ω] [Fintype Ω] in
def EmptyCore (G : SimpleGraph V) (a b : V) := ∀ v, G.Adj a v → ¬ G.Adj b v

lemma available (t : T ⊆ vacant f a b) : Available f a b T := by
  refine ⟨Finset.disjoint_left.mpr (fun _ g => (mem_filter.mp (t g)).2.1),
    Finset.disjoint_left.mpr (fun _ g => (mem_filter.mp (t g)).2.2.1),?_⟩
  intro v l r
  exact Finset.disjoint_left.mpr (fun _ g => (mem_filter.mp (t g)).2.2.2 v l r)

theorem move (u : a ≠ b) (e : ¬ G.Adj a b) (l : j ≤ f.joint a b)
    (v : k ≤ #(vacant f a b)) (w : k ≤ j/2) :
    pairCount G a b s (Fintype.card Ω+(j-k)) (f.joint a b-j) := by
  obtain ⟨T,q,h⟩ := exists_subset_card_eq v
  have g : 2*#T+(j-2*k) = j := by omega
  obtain ⟨E,H,p⟩ := select u e (available q) (g.le.trans l)
  refine ⟨_,inferInstance,inferInstance,moved p,?_,fun _ => ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  rw [overlap,g]

theorem best (u : a ≠ b) (e : ¬ G.Adj a b) (l : j ≤ f.joint a b) :
    pairCount G a b s (Fintype.card Ω+(j-min #(vacant f a b) (j/2))) (f.joint a b-j) :=
  move u e l (min_le_left ..) (min_le_right ..)

theorem forced (u : a ≠ b) (e : ¬ G.Adj a b) (l : 2 ≤ f.joint a b)
    (h : ¬ pairCount G a b s (Fintype.card Ω+1) (f.joint a b-2)) :
    ∀ o, o ∉ f.colors a → o ∉ f.colors b →
      ∃ v, G.Adj a v ∧ G.Adj b v ∧ o ∈ f.colors v := by
  intro o i t
  by_contra! q
  have v : o ∈ vacant f a b := mem_filter.mpr ⟨mem_univ _,i,t,q⟩
  exact h (move u e l (card_pos.mpr ⟨o,v⟩) (by decide))

end FracDenom.HalfMove
