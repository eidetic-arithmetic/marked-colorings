/-
Removing one vertex of the cone. Either every surviving old
vertex still reaches the hub or all rim paths are intact.
-/
import FracDenom.RoadSurvive
import FracDenom.RoadDetour
import FracDenom.SpokeGraph

open SimpleGraph
namespace FracDenom.Spokes
open Theta

variable {V : Type} {G : SimpleGraph V} {m b : ℕ}
    {P : Site G m b → Prop} {z : Site G m b}

theorem star (h : (roads G m b).Stable z P) (hz : hub ≠ z)
    (hn : ∀ v : V, ∀ k, Sum.inr ⟨Sum.inl v,k⟩ ≠ z) :
    ∀ x y, x ≠ z → y ≠ z → (P x ↔ P y) := by
  have hs (i : Option V) (hi : Sum.inl i ≠ z) : P (.inl i) ↔ P hub := by
    cases i with
    | none => exact Iff.rfl
    | some i => exact Roads.Stable.ends (e := (Sum.inl i : Route G)) h hi hz (hn i)
  exact h.conclude fun x y hx hy => (hs x hx).trans (hs y hy).symm

theorem rim_iff (h : (roads G m b).Stable z P) (hc : G.Connected)
    (hv : ∀ v : V, old v ≠ z) (he : ∀ e : G.edgeSet, ∀ k, Sum.inr ⟨Sum.inr e,k⟩ ≠ z)
    (i j : V) : P (old i) ↔ P (old j) := by
  apply Ear.reach_iff (hc i j) (fun v => P (old v))
  intro u v e
  let l : G.edgeSet := ⟨s(u,v),e⟩
  have hp : P (old (Stretch.left l)) ↔ P (old (Stretch.right l)) :=
    Roads.Stable.ends (e := (Sum.inr l : Route G)) h (hv _) (hv _) (he l)
  rcases Sym2.eq_iff.mp (show s(Stretch.left l,Stretch.right l) = s(u,v) from
    Stretch.pair l) with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at hp
  · exact hp
  exact hp.symm

theorem survives (hc : G.Connected) [Nontrivial V] : Survives (graph G m b) := by
  intro z P h
  change (roads G m b).Stable z P at h
  cases z with
  | inl v =>
    cases v with
    | none =>
      apply h.conclude
      rintro (_|i) (_|j) hx hy
      · contradiction
      · contradiction
      · contradiction
      exact rim_iff h hc (fun _ => by simp [old]) (fun _ _ => by simp) i j
    | some v => exact star h (by simp [hub]) (fun _ _ => by simp)
  | inr q =>
    obtain ⟨e,k⟩ := q
    cases e with
    | inr l => exact star h (by simp [hub]) (fun _ _ => by simp)
    | inl x =>
      obtain ⟨y,hy⟩ := exists_ne x
      have hr := rim_iff h hc (fun _ => by simp [old]) (fun _ _ => by simp)
      have ht : P (old y) ↔ P hub :=
        Roads.Stable.ends (e := (Sum.inl y : Route G)) h (by simp) (by simp) (fun _ => by simp [hy])
      have hs (v : Option V) : P (.inl v) ↔ P hub := by
        cases v with
        | none => exact Iff.rfl
        | some v => exact (hr v y).trans ht
      exact h.conclude fun u v _ _ => (hs u).trans (hs v).symm

theorem robust [Fintype V] [Fintype G.edgeSet] [Nontrivial V] (hc : G.Connected) :
    TwoConnected (graph G m b) := by
  refine (survives hc).full ?_
  rw [Roads.size,Fintype.card_option]
  have := Fintype.one_lt_card (α := V)
  omega

end FracDenom.Spokes
