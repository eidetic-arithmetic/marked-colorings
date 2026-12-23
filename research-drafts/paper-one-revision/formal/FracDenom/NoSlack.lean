/-
A synchronized second vertex detects overcoverage even at a vertex
lying on no triangle. Trim the set at the first vertex in every possible
way while leaving the second fixed.
-/
import FracDenom.ColorInduction
import FracDenom.Fold
import FracDenom.SmallPiece

open Finset

namespace FracDenom

variable {V Ω : Type} {G : SimpleGraph V} {s b : ℕ} {v w : V}

def NoSlack (G : SimpleGraph V) (b : ℕ) (v : V) : Prop :=
  ∀ s, 0 < s → ∀ C : V → Finset (Fin (b*s)), (∀ x, s ≤ (C x).card) →
    (∀ ⦃x y⦄, G.Adj x y → Disjoint (C x) (C y)) → (C v).card = s

lemma TriangleAt.noSlack (h : TriangleAt G v) : NoSlack G 3 v := by
  intro s _ C hc hd
  have he := Fold.triangle_le h C hd hc
  rw [Fintype.card_fin] at he
  exact le_antisymm (by omega) (hc v)

lemma noSlack_of_copy (hne : v ≠ w)
    (h : ∀ s, 0 < s → ∀ f : Fold G (Fin (b*s)) s, f.colors v = f.colors w) :
    NoSlack G b v := by
  classical
  intro s hs C hc hd
  choose D hD hsize using fun x => Finset.exists_subset_card_eq (hc x)
  suffices C v ⊆ D w by
    exact le_antisymm ((card_le_card this).trans_eq (hsize w)) (hc v)
  intro i hi
  obtain ⟨E,he,es,ec⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hi) ((card_singleton i).trans_le hs) (hc v)
  let F (x : V) := if x = v then E else D x
  have hf (x : V) : F x ⊆ C x := by
    by_cases e : x = v
    · simpa [F,e] using es
    · simpa [F,e] using hD x
  have sz (x : V) : (F x).card = s := by unfold F; split <;> [exact ec; exact hsize x]
  have eq : F v = F w := h s hs ⟨F,sz,fun x y hxy => (hd hxy).mono (hf x) (hf y)⟩
  simp [F,hne.symm] at eq
  exact eq ▸ singleton_subset_iff.mp he

variable [Fintype V] [DecidableEq V]

theorem IntColoring.list (l : IntColoring G b s) :
    ∃ (g : Fin (b*s) → Finset V) (C : V → Finset (Fin (b*s))),
      hist g univ = l.w ∧ (∀ x, s ≤ (C x).card) ∧
      (∀ ⦃x y⦄, G.Adj x y → Disjoint (C x) (C y)) ∧
      (∀ x, (C x).card = s ↔ l.TightAt x) ∧ (∀ i x, i ∈ C x ↔ x ∈ g i) := by
  obtain ⟨g,hg,hP⟩ := list_of_counts l.w l.total
  let C : V → Finset (Fin (b*s)) := fun v => univ.filter fun i => v ∈ g i
  have he (x : V) : (C x).card =
      ∑ I ∈ univ.filter (fun I : Finset V => x ∈ I), l.w I := hP _
  refine ⟨g,C,funext fun I => ?_,fun x => (l.cover x).trans_eq (he x).symm,?_,
    fun x => by rw [he]; rfl,fun i x => by simp [C]⟩
  · simpa [hist,Finset.sum_filter] using hP (fun J => J = I)
  · intro x y e
    rw [Finset.disjoint_left]
    intro i hx hy
    exact l.indep _ (hg i) (mem_filter.mp hx).2 (mem_filter.mp hy).2 e.ne e

theorem NoSlack.integral (h : NoSlack G b v) (hs : 0 < s) (l : IntColoring G b s) :
    l.TightAt v := by
  obtain ⟨_,C,_,hc,hd,he,_⟩ := l.list
  exact (he _).mp (h s hs C hc hd)

theorem NoSlack.real (h : NoSlack G (b+1) v) (f : FracColoring G) (hf : f.weight = (b+1:ℕ)) :
    f.TightAt v := by
  let P (x : Finset V → ℝ) (a : ℝ) := ∑ I ∈ univ.filter (fun I => v ∈ I), x I = a
  refine f.induction_on_scale hf P (by simp [P]) ?_
  intro k hk _ l _ _ y a hy t _
  unfold P at hy ⊢
  have he := h.integral hk l
  unfold IntColoring.TightAt at he
  rw [sum_add_distrib,← Finset.mul_sum,hy,← Nat.cast_sum,he]

end FracDenom
