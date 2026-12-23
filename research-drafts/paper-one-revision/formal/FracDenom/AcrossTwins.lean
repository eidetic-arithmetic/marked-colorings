/-
Distinguish the copies of the marks. We may impose an arbitrary
upper bound on their induced graph. Every neighbor in the old
graph still tests a new copy.
-/
import FracDenom.AcrossList

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Rings

variable {M V Ω : Type} (R : SimpleGraph M) (G : SimpleGraph V) (a : M → V)
    {p k t : ℕ}

def allow : M ⊕ V → M ⊕ V → Prop
  | .inl i, .inl j => R.Adj i j
  | _, _ => True

def copy : SimpleGraph (M ⊕ V) where
  Adj x y := G.Adj (Sum.elim a id x) (Sum.elim a id y) ∧ allow R x y
  symm := ⟨fun x y e => ⟨e.1.symm,by
    cases x <;> cases y <;> first | trivial | exact Adj.symm e.2⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

def original : G →g copy R G a := ⟨Sum.inr,fun e => ⟨e,trivial⟩⟩

def collapse : copy R G a →g G := ⟨Sum.elim a id,fun e => e.1⟩

theorem induced (i j : M) :
    (copy R G a).Adj (.inl i) (.inl j) ↔ G.Adj (a i) (a j) ∧ R.Adj i j := Iff.rfl

theorem connected (hc : G.Connected) (he : ∀ x, ∃ y, G.Adj x y) :
    (copy R G a).Connected := by
  obtain ⟨x⟩ := hc.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inr x,?_⟩
  rintro (i|v)
  · obtain ⟨y,hy⟩ := he (a i)
    exact ((hc x y).map (original R G a)).trans
      (show (copy R G a).Adj (.inr y) (.inl i) from ⟨hy.symm,trivial⟩).reachable
  · exact (hc x v).map (original R G a)

variable [Fintype V] [DecidableEq V]

open ColoringTransport in
theorem respects {q : ℝ} (hl : q ≤ fracChromaticNumber G)
    [Fintype M] [DecidableEq M] : q ≤ fracChromaticNumber (copy R G a) := by
  apply le_fracChromaticNumber
  intro f
  let r := original R G a
  exact hl.trans ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
    (pullFrac_weight _ _ _))

theorem agree [Fintype Ω] [DecidableEq Ω] (hk : 0 < k)
    (ht : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → ∀ v, f.TightAt v)
    (f : Fold (copy R G a) Ω (k*t)) (hn : Fintype.card Ω = p*t) (i : M) :
    f.colors (.inl i) = f.colors (.inr (a i)) := by
  rcases (Nat.zero_le t).eq_or_lt with he|he
  · rw [card_eq_zero.mp ((f.size _).trans (by simp [← he] : k*t = 0)),
      card_eq_zero.mp ((f.size _).trans (by simp [← he] : k*t = 0))]
  let C (x : V) := f.colors (.inr x) ∪ if x = a i then f.colors (.inl i) else ∅
  have hs (x) : k*t ≤ (C x).card :=
    (f.size (.inr x)).symm.trans_le (card_le_card subset_union_left)
  have hd : ∀ ⦃x y⦄, G.Adj x y → Disjoint (C x) (C y) := by
    intro x y e
    have h₁ := f.separate (show (copy R G a).Adj (.inr x) (.inr y) from ⟨e,trivial⟩)
    by_cases hx : x = a i
    · have h₂ : y ≠ a i := by rw [← hx]; exact e.ne.symm
      subst x
      simp only [C,ite_eq_right h₂,union_empty,disjoint_union_left]
      exact ⟨h₁, f.separate ⟨e,trivial⟩⟩
    by_cases hy : y = a i
    · subst y
      simp only [C,ite_eq_right hx,union_empty,disjoint_union_right]
      exact ⟨h₁,f.separate ⟨e,trivial⟩⟩
    simpa [C,hx,hy] using h₁
  have hw := tight_cover_card G hk he ht hn C hs hd (a i)
  simp only [C] at hw
  exact (eq_of_subset_of_card_le subset_union_right (hw.trans_le (f.size _).symm.le)).trans
    (eq_of_subset_of_card_le subset_union_left (hw.trans_le (f.size _).symm.le)).symm

end FracDenom.Tables.Across
