/-
A two-terminal replacement preserves survival under one deletion,
even if the original edge was needed for survival. The same
replacement keeps a drawing of the old edge when required.
-/
import FracDenom.SeamConnect
import FracDenom.SeamPlane
import FracDenom.SeamWidth
import FracDenom.PlanarTileGrid

open SimpleGraph
namespace FracDenom.Dyad
open Seam Theta PlanarEmbed PlanarTileGrid

variable {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} {a b : V}
    {H : SimpleGraph (Face n)}

theorem ends {m : ℕ} : (0 : Face m) ≠ 1 :=
  fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)

theorem bridge (hs : Survives (G ⊔ edge a b)) (ho : 3 ≤ Fintype.card V) (e : a ≠ b)
    (hh : Survives (H ⊔ edge 0 1)) (hn : 0 < n)
    (z : Plus V n) (P : Plus V n → Prop)
    (step : ∀ x y, x ≠ z → y ≠ z → (graph G e H).Adj x y → (P x ↔ P y))
    (ha : Sum.inl a ≠ z) (hb : Sum.inl b ≠ z) :
    P (.inl a) ↔ P (.inl b) := by
  cases z with
  | inr i =>
    exact Ear.reach_iff ((hs.opened ho e) a b) (fun u => P (.inl u))
      (fun _ _ h => step _ _ (by simp) (by simp) (from_left e H h))
  | inl w =>
    have hx (i : Face n) : link e n i ≠ .inl w := by
      intro h
      rcases overlap h with h|h
      · exact ha (congrArg Sum.inl h.2)
      · exact hb (congrArg Sum.inl h.2)
    exact Ear.reach_iff ((hh.opened (by rw [Fintype.card_fin]; omega) ends) 0 1)
      (fun u => P (link e n u)) (fun _ _ h => step _ _ (hx _) (hx _) (from_right G e h))

theorem swap_survives (hs : Survives (G ⊔ edge a b)) (ho : 3 ≤ Fintype.card V) (e : a ≠ b)
    (hh : Survives (H ⊔ edge 0 1)) (hn : 0 < n) : Survives (graph G e H) := by
  intro z P step
  have left (i j : V) : Sum.inl i ≠ z → Sum.inl j ≠ z → (P (.inl i) ↔ P (.inl j)) := by
    apply off hs ho Sum.inl z P _ Sum.inl_injective
    intro u v hu hv g
    rcases g with g|g
    · exact step _ _ hu hv (from_left e H g)
    rcases ((edge_adj ..).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bridge hs ho e hh hn z P step hu hv
    · exact (bridge hs ho e hh hn z P step hv hu).symm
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

theorem swap_plane (h : IsPlanar (G ⊔ edge a b)) (e : a ≠ b)
    {g : Face n → Pt} {w : ℝ}
    (hg : IsStraightLineEmbedding (H ⊔ edge 0 1) g) (hw : Span g w) :
    IsPlanar (graph G e H) := by
  let J := G \ edge a b
  have hn : ¬ J.Adj a b := fun u => u.2 ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,e⟩)
  have hp : IsPlanar (J ⊔ edge a b) := isPlanar_mono (sup_le_sup (show J ≤ G from fun _ _ t => t.1) le_rfl) h
  apply isPlanar_mono _ (Seam.plane hp e hn hg hw)
  intro x y t
  rcases choices t with ⟨u,v,hu,rfl,rfl⟩|⟨u,v,hu,rfl,rfl⟩
  · by_cases g : (edge a b).Adj u v
    · rcases ((edge_adj ..).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact from_right J e (x := 0) (y := 1)
          (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ends⟩))
      · exact from_right J e (x := 1) (y := 0)
          (.inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,ends.symm⟩))
    exact from_left _ _ ⟨hu,g⟩
  exact from_right _ _ (.inl hu)

end FracDenom.Dyad
