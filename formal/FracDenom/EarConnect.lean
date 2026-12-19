/-
Each surviving piece of the added path reaches at least one old
endpoint. Thus attaching the path preserves vertex connectivity.
-/
import FracDenom.EarGraph

open SimpleGraph
namespace FracDenom.Ear
open Theta

variable {V : Type} {G : SimpleGraph V} {a b : V} {n : ℕ} {p z : Vertex V n}

theorem piece (hab : a ≠ b) (P : Vertex V n → Prop)
    (step : ∀ x y, x ≠ z → y ≠ z → (graph G a b n).Adj x y → (P x ↔ P y)) (hp : p ≠ z) :
    ∃ x : V, Sum.inl x ≠ z ∧ (P p ↔ P (.inl x)) := by
  cases p with
  | inl x => exact ⟨x,hp,Iff.rfl⟩
  | inr k =>
    let r := row a b n
    have bridge (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n+1)
        (h : ∀ l, i ≤ l → l ≤ j → r l ≠ z) : P (r i) ↔ P (r j) := by
      induction j,hi using Nat.le_induction with
      | base => exact Iff.rfl
      | succ j hle ih =>
        have h₁ := ih (by omega) (fun l hl hu => h l hl (by omega))
        exact h₁.trans (step _ _ (h _ hle (by omega)) (h _ (by omega) le_rfl)
          (joined hab G (by omega)))
    have he : r (k.val+1) = .inr k := at_new k
    have ha : r 0 = .inl a := start
    have hb : r (n+1) = .inl b := finish
    by_cases hh : ∀ l, 0 ≤ l → l ≤ k.val+1 → r l ≠ z
    · refine ⟨a,?_,?_⟩
      · rw [← ha]; exact hh _ le_rfl (by omega)
      · rw [← ha,← he]; exact (bridge _ _ (by omega) (by omega) hh).symm
    · push Not at hh
      obtain ⟨l,_,hl,hee⟩ := hh
      have hh (j : ℕ) (hle : k.val+1 ≤ j) (hu : j ≤ n+1) : r j ≠ z := by
        intro hj
        have hjl := unique hab hu (by omega) (hj.trans hee.symm)
        have eq : l = k.val+1 := by omega
        exact hp (he.symm.trans (eq ▸ hee))
      refine ⟨b,?_,?_⟩
      · rw [← hb]; exact hh _ (by omega) le_rfl
      · rw [← he,← hb]; exact bridge _ _ (by omega) le_rfl hh

theorem reach_iff {U : Type} {K : SimpleGraph U} {x y : U} (e : K.Reachable x y) (P : U → Prop)
    (h : ∀ a b, K.Adj a b → (P a ↔ P b)) : P x ↔ P y := by
  obtain ⟨w⟩ := e
  induction w with
  | nil => exact Iff.rfl
  | cons e _ ih => exact (h _ _ e).trans ih

theorem survives (hab : a ≠ b) (hc : G.Connected) (hs : Survives G) (n : ℕ) :
    Survives (graph G a b n) := by
  intro z P step p q hp hq
  obtain ⟨x,hx,he⟩ := piece hab P step hp
  obtain ⟨y,hy,hf⟩ := piece hab P step hq
  apply he.trans
  refine Iff.trans ?_ hf.symm
  cases z with
  | inr i =>
    exact reach_iff (hc x y) (fun u => P (.inl u))
      (fun _ _ e => step _ _ (by simp) (by simp) ((includeOld G a b n).map_adj e))
  | inl w =>
    refine hs w (fun u => P (.inl u)) ?_ x y (fun h => hx (by rw [h])) (fun h => hy (by rw [h]))
    intro u v hu hv e
    exact step _ _ (by simpa) (by simpa) ((includeOld G a b n).map_adj e)

theorem connected (hab : a ≠ b) (hc : G.Connected) (n : ℕ) :
    (graph G a b n).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl a,?_⟩
  rintro (v|i)
  · exact Reachable.map (includeOld G a b n) (hc a v)
  · have reach (j : ℕ) (hj : j ≤ n+1) : (graph G a b n).Reachable (.inl a) (row a b n j) := by
      induction j with
      | zero => rw [start]
      | succ j ih => exact (ih (by omega)).trans (joined hab G (by omega)).reachable
    rw [← at_new i (a := a) (b := b)]
    exact reach _ (by omega)

end FracDenom.Ear
