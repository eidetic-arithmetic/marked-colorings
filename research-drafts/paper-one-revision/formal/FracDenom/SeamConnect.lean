/-
Deletion of one vertex leaves at least one end of a seam.
The inserted graph need only survive after completing the seam.
-/
import FracDenom.SeamList
import FracDenom.RoadDetour

open SimpleGraph
namespace FracDenom.Seam
open Theta

variable {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}

theorem off [Fintype V] (hs : Survives G) (ho : 3 ≤ Fintype.card V)
    (f : V → W) (z : W) (P : W → Prop)
    (h : ∀ x y, f x ≠ z → f y ≠ z → G.Adj x y → (P (f x) ↔ P (f y)))
    (hi : Function.Injective f) (i j) (hx : f i ≠ z) (hy : f j ≠ z) :
    P (f i) ↔ P (f j) := by
  by_cases he : ∃ w, f w = z
  · obtain ⟨w,rfl⟩ := he
    exact hs w (fun u => P (f u)) (fun _ _ ha hb => h _ _ (hi.ne ha) (hi.ne hb))
      i j (fun e => hx (congrArg f e)) (fun e => hy (congrArg f e))
  push Not at he
  exact Ear.reach_iff ((hs.full ho).connected i j) (fun u => P (f u))
    (fun _ _ => h _ _ (he _) (he _))

theorem survive_mono (hs : Survives G) {K : SimpleGraph V} (h : G ≤ K) : Survives K :=
  fun z P step => hs z P (fun x y hx hy e => step x y hx hy (h e))

variable [Fintype V] {n : ℕ} {a b : V} {H : SimpleGraph (Face n)}

theorem survives (hs : Survives G) (ho : 3 ≤ Fintype.card V) (e : a ≠ b)
    (hh : Survives (H ⊔ edge 0 1)) (hn : 0 < n) : Survives (graph G e H) := by
  intro z P step
  have left (i j : V) : Sum.inl i ≠ z → Sum.inl j ≠ z → (P (.inl i) ↔ P (.inl j)) :=
    off hs ho Sum.inl z P (fun _ _ hi hj g => step _ _ hi hj (from_left e H g))
      Sum.inl_injective i j
  have right (i j : Face n) : link e n i ≠ z → link e n j ≠ z →
      (P (link e n i) ↔ P (link e n j)) := by
    apply off hh (by rw [Fintype.card_fin]; omega) (link e n) z P _ (link e n).injective
    intro u v hu hv g
    rcases g with g|g
    · exact step _ _ hu hv (from_right G e g)
    rcases ((edge_adj ..).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact left _ _ hu hv
    · exact left _ _ hu hv
  obtain ⟨w,r,he,hw⟩ : ∃ (w : V) (r : Face n), link e n r = .inl w ∧ Sum.inl w ≠ z := by
    by_cases h : Sum.inl a = z
    · exact ⟨b,1,rfl,fun hh => e (Sum.inl.inj (h.trans hh.symm))⟩
    exact ⟨a,0,rfl,h⟩
  have all (p : Plus V n) (hp : p ≠ z) : P p ↔ P (.inl w) := by
    cases p with
    | inl i => exact left i w hp hw
    | inr i =>
      rw [← he]
      exact right (index i) r hp (he.symm ▸ hw)
  exact fun x y hx hy => (all x hx).trans (all y hy).symm

end FracDenom.Seam
