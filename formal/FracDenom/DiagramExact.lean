/-
Finite generation for named palettes on arbitrary graphs.
This is the zero-slack subsystem of the multiset equations.
-/
import FracDenom.DiagramGenerators

open Finset SimpleGraph
namespace FracDenom.Diagram
open Base3

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (a : V) (b : Fin m → V)

def EqualCover (y : Base3.CI V → ℕ) := Base3.CQ G y ∧ ∀ v, y (.inr (.inr v)) = 0

lemma zero : EqualCover G 0 := ⟨Base3.CQ_zero _,fun _ => rfl⟩

lemma add (x y : Base3.CI V → ℕ) (hx : EqualCover G x) (hy : EqualCover G y) :
    EqualCover G (x+y) :=
  ⟨Base3.CQ_add _ _ _ hx.1 hy.1,fun v => by simp [hx.2 v,hy.2 v]⟩

lemma diff (x y : Base3.CI V → ℕ) (hx : EqualCover G x) (hy : EqualCover G y) (hle : y ≤ x) :
    EqualCover G (x-y) :=
  ⟨Base3.CQ_sub _ _ _ hx.1 hy.1 hle,fun v => by simp [hx.2 v,hy.2 v]⟩

def named : AddSubmonoid (Data m) :=
  (solMonoid (EqualCover G) (zero G) (add G)).map (Base3.cmap {a} (fun i => {b i}))

theorem named_fg : (named G a b).FG :=
  (solMonoid_fg _ _ _ (diff G)).map _

theorem named_iff (p : Data m) :
    p ∈ named G a b ↔ Occurs G a b p.1 (3*p.1) p.2 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨⟨hi,ht,hc⟩,hz⟩ := (hy : EqualCover G y)
    let w (I : Finset V) := y (.inr (.inl I))
    let s := y (.inl ())
    have hn : ∑ I, w I = 3*s := ht
    obtain ⟨g,hg,he⟩ := list_of_counts w hn
    let c (v : V) := univ.filter (fun i => v ∈ g i)
    have hsize (v) : (c v).card = s := by
      unfold c
      rw [he (fun I => v ∈ I)]
      exact (hc v).trans (by rw [hz,add_zero])
    have hd : ∀ ⦃u v⦄, G.Adj u v → Disjoint (c u) (c v) := by
      intro u v e
      rw [Finset.disjoint_left]
      intro k h1 h2
      exact hg k (hi (g k) fun h => h (mem_filter.mp h1).2 (mem_filter.mp h2).2 e.ne e)
    let f : Fold G (Fin (3*s)) s := ⟨c,hsize,hd⟩
    refine ⟨_,inferInstance,inferInstance,f,Fintype.card_fin _,fun i => ?_⟩
    change (c a ∩ c (b i)).card = ∑ I ∈ univ.filter (MeetsBoth {a} {b i}), w I
    rw [← he]
    congr 1; ext k
    simp [c,MeetsBoth,Finset.Nonempty]
  · rintro ⟨Ω,i,j,f,hf,he⟩
    let y : Base3.CI V → ℕ
      | .inl _ => p.1
      | .inr (.inl I) => f.mult I
      | .inr (.inr _) => 0
    let l := f.toInt hf
    refine ⟨y,⟨⟨fun I hi => ?_,l.total,fun v => ?_⟩,fun _ => rfl⟩,?_⟩
    · by_contra h; exact hi (l.indep I h)
    · change (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), f.mult I) = p.1+0
      rw [f.sum_mult (fun I => v ∈ I)]
      simpa using f.size v
    · exact Prod.ext rfl (funext fun r => (f.toInt_event hf a (b r)).trans (he r))

end FracDenom.Diagram
