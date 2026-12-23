/-
The cost of recognizing possible intersections. A fold with one
spare symbol lets every nonedge be probed separately.
-/
import FracDenom.DistantClear
import FracDenom.SwitchAntichain
import FracDenom.Words

open SimpleGraph Finset
namespace FracDenom.Distant
open Rings

variable {V U W X Y : Type} {p k g d : ℕ}

def Meet (p k : ℕ) (F : SimpleGraph V) (x y : V) : Prop :=
  ∃ f : Fold F (Fin p) k, ∃ o, o ∈ f.colors x ∧ o ∈ f.colors y

theorem probe {F : SimpleGraph V} (f : Fold F (Fin p) k)
    (hk : 0 < k) {o : Fin p} (ho : ∀ v, o ∉ f.colors v) (x y : V) :
    Meet p k F x y ↔ ¬F.Adj x y := by
  classical
  constructor
  · rintro ⟨q,u,hu,hv⟩ e
    exact disjoint_left.mp (q.separate e) hu hv
  · intro h
    let C (v : V) := if v = x ∨ v = y then insert o (f.colors v) else f.colors v
    have hc (v) : k ≤ (C v).card := by
      unfold C; split <;> simp [ho,f.size]
    have he : ∀ ⦃i j⦄, F.Adj i j → Disjoint (C i) (C j) := by
      intro i j e
      have hn : ¬((i = x ∨ i = y) ∧ (j = x ∨ j = y)) := by
        rintro ⟨rfl|rfl,rfl|rfl⟩
        · exact e.ne rfl
        · exact h e
        · exact h e.symm
        · exact e.ne rfl
      have hd := f.separate e
      unfold C
      split_ifs <;> simp_all [disjoint_insert_left,disjoint_insert_right]
    obtain ⟨q,hq⟩ := Fold.trim_keep C hc he {o} (by rw [card_singleton]; exact hk)
    exact ⟨q,o,(hq _ (mem_singleton_self _) _).mpr (by simp [C]),
      (hq _ (mem_singleton_self _) _).mpr (by simp [C])⟩

theorem Mount.meet [Fintype U] [DecidableEq U] (B : Mount V W U p k g d)
    (F : SimpleGraph V) (x y : V) :
    Meet p k (B.net F) (B.tip x) (B.tip y) ↔ Meet p k F x y := by
  have h := B.same F (t := 1) (Ω := Fin p) (by simp)
  rw [mul_one] at h
  constructor
  · rintro ⟨f,o,hi,hj⟩
    obtain ⟨q,hq⟩ := h.2 f
    rw [hq] at hi hj
    exact ⟨q,o,hi,hj⟩
  · rintro ⟨f,o,hi,hj⟩
    obtain ⟨q,hq⟩ := h.1 f
    exact ⟨q,o,by rw [← hq]; exact hi,by rw [← hq]; exact hj⟩

def Detects (p k : ℕ) (G J : SimpleGraph W) (m : V → W) :=
  ∀ F : SimpleGraph V, ∃ K, K ≤ J ∧
    ∀ x y, Meet p k (G ⊔ K) (m x) (m y) ↔ Meet p k F x y

theorem Mount.detects [Fintype U] [DecidableEq U] (B : Mount V W U p k g d) :
    Detects p k (pieces V B.Q) (B.tests ⊤) B.tip :=
  fun F => ⟨B.tests F,fun _ _ e => ⟨e.1.ne,e.2⟩,B.meet F⟩

theorem Mount.matching [Finite V] [Fintype U] [DecidableEq U] (B : Mount V W U p k g d)
    (F : SimpleGraph V) : DegLE (B.tests F) 1 :=
  fun _ => Set.ncard_le_one_iff_subsingleton.mpr (fun _ ha _ hb => (B.across F).unique ha hb)

end FracDenom.Distant
