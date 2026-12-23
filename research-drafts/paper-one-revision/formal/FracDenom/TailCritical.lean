/-
A single edge at which the last permissible budget in a set
disappears. Success at one fold in a progression persists
on its tail as long as the step is available.
-/
import FracDenom.LowMatching

open SimpleGraph Finset
namespace FracDenom.Tail
open Critical Swing

variable {V : Type} {H G : SimpleGraph V} {x y : V}
    {p r n j : ℕ} {f h : ℕ → ℕ} {P : Set ℕ}

/-- The conditions compare the actual palettes, not just their rates. -/
structure Window (p r : ℕ) (f h : ℕ → ℕ) : Prop where
  period : 0 < p
  room : ∀ s, 2*s ≤ f s
  step : h p = f p
  line : ∀ j, f (r+(j+1)*p) = f (r+j*p)+f p
  hit : ∀ j, h (r+j*p) = f (r+j*p)+1
  rest : ∀ s, (¬∃ j, r+j*p = s) → h s = f s

theorem Window.order (w : Window p r f h) (s : ℕ) : f s ≤ h s := by
  by_cases e : ∃ j, r+j*p = s
  · obtain ⟨j,rfl⟩ := e
    rw [w.hit]; omega
  exact (w.rest _ e).ge

theorem cross [Fintype V] {T : SimpleGraph V} {Q : SimpleGraph V → Prop}
    (hc : T.Connected) (ht : T ≤ H) (he : Q T) (hu : ¬Q H) :
    ∃ (G : SimpleGraph V) (x y : V), T ≤ G ∧ G.Connected ∧ x ≠ y ∧ ¬G.Adj x y ∧
      G ⊔ edge x y ≤ H ∧ Q G ∧ ¬Q (G ⊔ edge x y) := by
  classical
  let A : Set (SimpleGraph V) := {G | T ≤ G ∧ G ≤ H ∧ Q G}
  have ha : A.Nonempty := ⟨T,le_rfl,ht,he⟩
  obtain ⟨G,⟨htg,hg,hf⟩,hm⟩ := (Set.toFinite A).exists_maximal ha
  have : ¬H ≤ G := fun e => hu ((le_antisymm hg e) ▸ hf)
  obtain ⟨x,y,e,en⟩ : ∃ x y, H.Adj x y ∧ ¬G.Adj x y := by
    by_contra! hn
    exact this (fun _ _ h => hn _ _ h)
  have hj : G ⊔ edge x y ≤ H := sup_le hg ((edge_le_iff _).mpr (Or.inr e))
  refine ⟨G,x,y,htg,hc.mono htg,e.ne,en,hj,hf,fun h => en ?_⟩
  have hk : G ⊔ edge x y ∈ A := ⟨htg.trans le_sup_left,hj,h⟩
  exact hm hk le_sup_left (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,e.ne⟩))

theorem Window.tail (w : Window p r f h) (hp : HasFold G p (h p))
    (hu : ∃ j, HasFold G (r+j*p) (f (r+j*p))) :
    ∃ m, ∀ j, HasFold G (r+j*p) (f (r+j*p)) ↔ m ≤ j := by
  classical
  rw [w.step] at hp
  refine ⟨Nat.find hu,fun j => ⟨Nat.find_min' hu,fun hj => ?_⟩⟩
  induction j,hj using Nat.le_induction with
  | base => exact Nat.find_spec hu
  | succ j hj ih =>
    rw [w.line,Nat.succ_mul,← add_assoc]
    exact ih.add hp

end FracDenom.Tail
