/-
Adding a test along any sublist of the marks preserves
separation among all original marks. The effect on named
assignments is exactly conjunction.
-/
import FracDenom.TableFrame

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Girth Paste

variable {I J V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : I → V} {b : J → W} {f : ℕ → ℕ} {s n g d e : ℕ}

theorem paste_far {c : J → V} (hc : Function.Injective c)
    (hw : ∀ i j, i ≠ j → Far H g (b i) (b j))
    {x y : V} (h : Far G g x y) :
    Far (graph G H hc b) g (left V b x) (left V b y) := by
  have ht : ∀ i j, i ≠ j → Far (H.map (right hc b)) g (left V b i) (left V b j) := by
    intro i j hij w
    obtain ⟨u,hu⟩ := starts w ((left V b).injective.ne hij)
    obtain ⟨v,hv⟩ := starts w.reverse ((left V b).injective.ne hij.symm)
    obtain ⟨k,rfl⟩ := show u ∈ Set.range b from by
      by_contra he; exact apart hc he hu.symm
    obtain ⟨l,rfl⟩ := show v ∈ Set.range b from by
      by_contra he; exact apart hc he hv.symm
    have hkl : k ≠ l := by
      rintro rfl
      exact hij ((left V b).injective (hu.symm.trans hv))
    simpa using far_map (hw _ _ hkl) (right hc b) (w.copy hu.symm hv.symm)
  rw [graph,sup_comm]
  intro w
  by_contra! hl
  obtain ⟨q,hq,_⟩ := shorten (a := x) ht w .nil rfl (by simpa)
  exact hl.not_ge ((h q).trans hq)

variable {σ : J → I}

theorem Frame.attach [Nonempty J] [Finite V] [Finite W]
    (h : Frame G a g d) (k : Frame H b (g+1) e) (i : Function.Injective σ) :
    Frame (graph G H (h.inject.comp i) b) (left V b ∘ a) g (d+e) := by
  let : Nonempty V := h.connected.nonempty
  refine ⟨Paste.connected _ k.inject h.connected k.connected,Paste.degree _ h.degree k.degree,
    wide _ k.inject h.girth k.girth (h.thin i).far,?_⟩
  intro x y hxy
  exact paste_far _ (fun r t hrt w => (Nat.le_succ _).trans (k.far r t hrt w))
    (h.far _ _ hxy)

theorem Floor.attach {c : J → V} (h : Floor G f) (H : SimpleGraph W)
    (hc : Function.Injective c) (b : J → W) :
    Floor (graph G H hc b) f := by
  rintro s n ⟨Ω,i,hn,⟨v⟩⟩
  exact h ⟨Ω,i,hn,⟨v.pull (one G H hc b) (fun _ _ e => (one G H hc b).map_adj e)⟩⟩

theorem attached (hc : Function.Injective (a ∘ σ)) (hb : Function.Injective b)
    (X : I → Palette n s) :
    Supports (graph G H hc b) (left V b ∘ a) X ↔
      Supports G a X ∧ Supports H b (X ∘ σ) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨⟨w.pull (one G H hc b) (fun _ _ e => (one G H hc b).map_adj e),hw⟩,
      ⟨w.pull (two G H hc b) (fun _ _ e => (two G H hc b).map_adj e),fun i => ?_⟩⟩
    change w.colors (right hc b (b i)) = _
    rw [meet hc hb]
    exact hw (σ i)
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  obtain ⟨w,hw,_⟩ := combine hc hb u v (fun i => (hu (σ i)).trans (hv i).symm)
  exact ⟨w,fun i => (hw (a i)).trans (hu i)⟩

theorem join_tests {t : ℕ}
    {Q : (I → Palette (f t) t) → Prop} {R : (J → Palette (f t) t) → Prop}
    (h : Frame G a g d) (k : Frame H b (g+1) e) (i : Function.Injective σ)
    (u : Test G a f t Q) (v : Test H b f t R) :
    Test (graph G H (h.inject.comp i) b) (left V b ∘ a) f t
      (fun X => Q X ∧ R (X ∘ σ)) := by
  constructor
  · intro X
    rw [attached (σ := σ) _ k.inject,u.atPrice,v.atPrice]
  intro s n hs hn X
  exact (attached (σ := σ) _ k.inject X).mpr ⟨u.other hs hn X,v.other hs hn _⟩

end FracDenom.Interpolation
