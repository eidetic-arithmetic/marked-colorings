/-
Retain a long detour permanently. When its chord is removed,
deleting any one more vertex still leaves a connected graph.
-/
import FracDenom.EarOutput

open SimpleGraph Finset
namespace FracDenom.Theta

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b : V}

theorem third (h : 3 ≤ Fintype.card V) (a b : V) : ∃ z, a ≠ z ∧ b ≠ z := by
  classical
  by_contra! he
  have hs : univ ⊆ ({a,b} : Finset V) := by
    intro x _
    by_cases hx : a = x
    · simp [hx]
    simp [he x hx]
  have ht := (card_le_card hs).trans (card_insert_le ..)
  rw [card_univ,card_singleton] at ht;omega

theorem Survives.full (hs : Survives G) (ho : 3 ≤ Fintype.card V) :
    TwoConnected G := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hc : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨x,fun y => ?_⟩
    obtain ⟨z,hx,hy⟩ := third ho x y
    exact (hs z (G.Reachable x) (fun i j _ _ e =>
      ⟨fun p => p.trans e.reachable,fun p => p.trans e.symm.reachable⟩) x y hx hy).mp .rfl
  refine ⟨ho,hc,fun z => ?_⟩
  obtain ⟨y,hy,_⟩ := third ho z z
  exact @Connected.mk _ _ (hs.pre z) ⟨⟨y,hy.symm⟩⟩

theorem Survives.opened (hs : Survives (G ⊔ edge a b)) (ho : 3 ≤ Fintype.card V)
    (hn : a ≠ b) : G.Connected := by
  obtain ⟨z,ha,hb⟩ := third ho a b
  rw [connected_iff_exists_forall_reachable]
  have reach (w : V) (hw : w = a ∨ w = b) (x) (hx : x ≠ w) (hz : z ≠ w) :
      G.Reachable z x := by
    apply (hs w (G.Reachable z) _ z x hz hx).mp .rfl
    intro i j hi hj e
    have he : G.Adj i j := by
      rcases e with e|e
      · exact e
      rcases (edge_adj ..).mp e with ⟨⟨h,h'⟩|⟨h,h'⟩,_⟩ <;> grind
    exact ⟨fun h => h.trans he.reachable,fun h => h.trans he.symm.reachable⟩
  refine ⟨z,fun x => ?_⟩
  by_cases hx : x = a
  · subst x; exact reach b (Or.inr rfl) a hn hb.symm
  exact reach a (Or.inl rfl) _ hx ha.symm

theorem Survives.detour (hs : Survives (G ⊔ edge a b)) (ho : 3 ≤ Fintype.card V)
    (hn : a ≠ b) (n : ℕ) : Survives (Ear.graph G a b n) := by
  intro z P step p q hp hq
  obtain ⟨x,hx,he⟩ := Ear.piece hn P step hp
  obtain ⟨y,hy,hf⟩ := Ear.piece hn P step hq
  refine he.trans (Iff.trans ?_ hf.symm)
  cases z with
  | inr i =>
    exact Ear.reach_iff ((hs.opened ho hn) x y) (fun u => P (.inl u))
      (fun _ _ e => step _ _ (by simp) (by simp) ((Ear.includeOld G a b n).map_adj e))
  | inl w =>
    refine hs w (fun u => P (.inl u)) ?_ x y (by simpa using hx) (by simpa using hy)
    intro u v hu hv e
    rcases e with e|e
    · exact step _ _ (by simpa) (by simpa) ((Ear.includeOld G a b n).map_adj e)
    have through (ha : a ≠ w) (hb : b ≠ w) : P (.inl a) ↔ P (.inl b) := by
      have hz (j) (hj : j ≤ n+1) : Ear.row a b n j ≠ .inl w := by
        intro h
        rcases Ear.old_row hj h with h|h
        · exact ha h.2
        exact hb h.2
      have reach (j) (hj : j ≤ n+1) : P (.inl a) ↔ P (Ear.row a b n j) := by
        induction j with
        | zero => rw [Ear.start]
        | succ j ih =>
          exact (ih (by omega)).trans (step _ _ (hz _ (by omega)) (hz _ hj)
            (Ear.joined hn G (by omega)))
      simpa only [Ear.finish] using reach (n+1) le_rfl
    rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact through hu hv
    exact (through hv hu).symm

end FracDenom.Theta
