/-
When one side has distant attachment sites the other side
does not need a distance hypothesis.
-/
import FracDenom.PasteWalk

open SimpleGraph
namespace FracDenom.Paste
open Girth

variable {V W M U : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : M → V} {b : M → W} (ha : Function.Injective a) (hb : Function.Injective b)
    {g d e : ℕ}

theorem starts {r : V ↪ U} {x y : U} (w : (G.map r).Walk x y) (he : x ≠ y) :
    ∃ v, r v = x := by
  cases w with
  | nil => exact (he rfl).elim
  | cons h _ =>
    obtain ⟨v,_,_,hx,_⟩ := (map_adj r _ _ _).mp h
    exact ⟨v,hx⟩

theorem far_map {v w : V} (hf : Far G g v w) (r : V ↪ U) :
    Far (G.map r) g (r v) (r w) := by
  let : Nonempty V := ⟨v⟩
  have ht := Function.leftInverse_invFun r.injective
  let t : G.map r →g G := ⟨Function.invFun r,by
    intro x y h
    obtain ⟨u,z,h,rfl,rfl⟩ := (map_adj r _ _ _).mp h
    rwa [ht u,ht z]⟩
  intro q
  simpa using hf ((q.map t).copy (ht _) (ht _))

include hb in
theorem wide [Nonempty V] (hg : g ≤ G.egirth) (hh : (g+1:ℕ) ≤ H.egirth)
    (hf : ∀ i j, i ≠ j → Far G g (a i) (a j)) : g ≤ (graph G H ha b).egirth := by
  apply wide_sup (wide_map hg _) hh
  intro x y h w
  have hn := (right ha b).injective.ne h
  obtain ⟨v,hv⟩ := starts w hn
  obtain ⟨z,hz⟩ := starts w.reverse hn.symm
  obtain ⟨i,rfl⟩ := show x ∈ Set.range b from by
    by_contra he; exact apart ha he hv
  obtain ⟨j,rfl⟩ := show y ∈ Set.range b from by
    by_contra he; exact apart ha he hz
  simpa using far_map (hf i j (fun e => h (congrArg b e))) (left V b)
    (w.copy (meet ha hb i) (meet ha hb j))

theorem degree [Finite V] [Finite W] (hg : DegLE G d) (hh : DegLE H e) :
    DegLE (graph G H ha b) (d+e) := by
  intro x
  rw [graph,neighborSet_sup]
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add (DegLE.map _ hg _) (DegLE.map _ hh _))

theorem tight [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype (Vertex V b)] [DecidableEq (Vertex V b)] {t : ℝ}
    (hg : ∀ f : FracColoring G, f.weight = t → ∀ x, f.TightAt x)
    (hh : ∀ f : FracColoring H, f.weight = t → ∀ x, f.TightAt x) :
    ∀ f : FracColoring (graph G H ha b), f.weight = t → ∀ x, f.TightAt x := by
  intro f hf x
  rcases cover ha x with ⟨v,rfl⟩|⟨w,rfl⟩
  · exact tight_map hg (one G H ha b) f hf v
  · exact tight_map hh (two G H ha b) f hf w

end FracDenom.Paste
