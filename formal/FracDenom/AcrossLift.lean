/-
A marked homomorphism lifts to the separated product whenever
the source has distinct marks and satisfies the edge restriction.
-/
import FracDenom.AcrossTwins

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Rings Palettes

variable {M I V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {R : SimpleGraph M}
    {a : M → V} {b : M → W} {p k : ℕ}

def Bounded (H : SimpleGraph W) (b : M → W) (R : SimpleGraph M) :=
  ∀ ⦃i j⦄, H.Adj (b i) (b j) → R.Adj i j

theorem lift (q : H →g G) (hq : ∀ i, q (b i) = a i) (hi : Function.Injective b)
    (he : Bounded H b R) :
    ∃ r : H →g copy R G a, ∀ i, r (b i) = Sum.inl i := by
  classical
  let r (x : W) : M ⊕ V := if h : x ∈ Set.range b then Sum.inl h.choose else Sum.inr (q x)
  have hr (i : M) : r (b i) = Sum.inl i := by
    have h : b i ∈ Set.range b := ⟨i,rfl⟩
    unfold r; rw [dite_eq_left h,hi h.choose_spec]
  have hf (x : W) : Sum.elim a id (r x) = q x := by
    by_cases hx : x ∈ Set.range b
    · obtain ⟨i,rfl⟩ := hx
      rw [hr,hq]; rfl
    · unfold r; rw [dite_eq_right hx]; rfl
  refine ⟨⟨r,?_⟩,hr⟩
  intro x y e
  refine ⟨by rw [hf,hf]; exact q.map_adj e,?_⟩
  by_cases hx : x ∈ Set.range b
  · obtain ⟨i,rfl⟩ := hx
    rw [hr]
    by_cases hy : y ∈ Set.range b
    · obtain ⟨j,rfl⟩ := hy
      rw [hr]; exact he e
    · unfold r; rw [dite_eq_right hy]; trivial
  · unfold r; rw [dite_eq_right hx]; trivial

variable [Nonempty I] {P : I → Layer p k}

theorem neighbor (h : Ratio p k) (x : Point P) : ∃ y, (Palettes.graph P).Adj x y := by
  have hc (i : I) : (P i).s ≤ (univ \ (x i).val).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(x i).property]
    have := (P i).room h; omega
  choose r hr hd using fun i => exists_subset_card_eq (hc i)
  exact ⟨fun i => ⟨r i,hd i⟩,fun i => (sdiff_disjoint.mono_left (hr i)).symm⟩

variable [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
    {x : M → Point P} {E : AddSubmonoid (Record M)}

theorem copy_rigid (h : Ratio p k) (he : ∀ i, Exact (P i) → score x i ∈ E)
    {z : Record M} (hz : z ∈ laws (copy R (Palettes.graph P) x) Sum.inl)
    (ht : p*z.1 = k*size z) : z ∈ E := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  apply rigid x h he _ ht
  obtain ⟨t,hs,hn⟩ := Distant.grid_eq h ht
  rw [mem,hs,hn] at hz ⊢
  exact hz.lift fun _ _ _ hn f => ⟨f.pull Sum.inr (fun _ _ e => ⟨e,trivial⟩),
    agree _ _ _ h.den (Palettes.tight h P) f hn⟩

theorem copy_min [Fintype W] [DecidableEq W] (hi : Function.Injective b)
    (hd : Bounded H b R) (he : ∀ i, score x i ∈ laws H b) :
    laws (copy R (Palettes.graph P) x) Sum.inl ≤ laws H b := by
  obtain ⟨q,hq⟩ := maps x he
  obtain ⟨r,hr⟩ := lift q hq hi hd
  exact reverse r hr

end FracDenom.Tables.Across
