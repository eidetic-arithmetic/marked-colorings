/-
Every minimum counterexample to a palette test is an atom, including
tests restricted to a bounded amount of excess over the optimum.
-/
import FracDenom.PaletteTest

open Finset SimpleGraph

namespace FracDenom
variable {V W Ω Ω' M : Type} {s t n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

def Fold.relabel (f : Fold G Ω s) (e : Ω ≃ Ω') : Fold G Ω' s :=
  ⟨fun v => (f.colors v).map e.toEmbedding,fun v => (card_map ..).trans (f.size v),
    fun _ _ h => (disjoint_map _).mpr (f.separate h)⟩

lemma Fold.relabel_support (f : Fold G Ω s) (e : Ω ≃ Ω') (o : Ω) :
    (f.relabel e).supportAt (e o) = f.supportAt o := by
  ext v; exact mem_map' e.toEmbedding

/-- A restriction that survives passing to any block of a palette. -/
def HereditarySize (G : SimpleGraph V) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃u m t k⦄, HasFold G u m → P (t+u) (k+m) → P t k

theorem excess_hereditary [Fintype V] [DecidableEq V] {p q : ℕ}
    (hχ : fracChromaticNumber G = (p : ℝ) / q) (hq : 0 < q) (d : ℕ) :
    HereditarySize G (fun t k => q*k ≤ p*t+d) := by
  intro u m t k h he
  obtain ⟨Ω,_,rfl,⟨f⟩⟩ := h
  classical
  have hb := f.whole.lower hχ hq
  rw [card_univ] at hb
  rw [Nat.mul_add,Nat.mul_add] at he
  omega

namespace PaletteTest
variable [AddCommMonoid M] {T : PaletteTest V W M} {P : ℕ → ℕ → Prop} {A : Set V → Prop}

lemma relabel [Fintype Ω] [Fintype Ω'] {f : Fold G Ω s} (e : Ω ≃ Ω')
    (h : T.passes H f) : T.passes H (f.relabel e) := by
  obtain ⟨g,hl,hq⟩ := h
  refine ⟨g.relabel e,?_,?_⟩
  · intro o
    obtain ⟨o,rfl⟩ := e.surjective o
    rw [Fold.relabel_support,Fold.relabel_support]
    exact hl o
  · rw [← Equiv.sum_comp e]
    simpa only [Fold.relabel_support] using hq

lemma relabel_iff [Fintype Ω] [Fintype Ω'] (f : Fold G Ω s) (e : Ω ≃ Ω') :
    T.passes H (f.relabel e) ↔ T.passes H f := by
  refine ⟨fun h => ?_,relabel e⟩
  have h' := relabel e.symm h
  obtain ⟨g,hl,hq⟩ := h'
  have he (o) : ((f.relabel e).relabel e.symm).supportAt o = f.supportAt o := by
    simpa using ((f.relabel e).relabel_support e.symm (e o)).trans (f.relabel_support e o)
  exact ⟨g,fun o => by simpa only [he] using hl o,by simpa only [he] using hq⟩

variable (G H T P A)

def failure (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (s : ℕ) (f : Fold G Ω s), Fintype.card Ω = n ∧
    P s n ∧ (∀ o, A (f.supportAt o)) ∧ ¬ T.passes H f

variable {G H T P A}

lemma part_size [Fintype Ω] [DecidableEq Ω] {f : Fold G Ω s}
    (hP : HereditarySize G P) (hp : P s (Fintype.card Ω)) (x : V)
    {S : Finset Ω} (h : f.Part S t) : P t S.card := by
  have hs := f.whole.mono h (subset_univ _) x
  have hn := card_le_univ S
  apply hP (f.whole.sdiff h (subset_univ _)).hasFold
  rwa [card_sdiff_of_subset (subset_univ _),card_univ,Nat.add_sub_of_le hs,Nat.add_sub_of_le hn]

theorem minimum_atom [Fintype Ω] [DecidableEq Ω] {f : Fold G Ω s}
    (hP : HereditarySize G P) (x : V) (hp : P s (Fintype.card Ω))
    (ha : ∀ o, A (f.supportAt o)) (h : ¬ T.passes H f)
    (hm : ∀ k < Fintype.card Ω, ¬ failure G H T P A k) : f.Atom := by
  have small {S : Finset Ω} {t} (hs : f.Part S t) (hk : S.card < Fintype.card Ω) :
      T.passes H hs.toFold := by
    by_contra h'
    exact hm _ hk ⟨S,_,t,hs.toFold,Fintype.card_coe S,part_size hP hp x hs,
      fun o => by rw [hs.supportAt]; exact ha o,h'⟩
  refine ⟨Nat.pos_of_ne_zero (fun he => h (empty x he)),?_⟩
  intro S t hs hpos
  by_contra hn
  have hc : S.card < Fintype.card Ω := by
    rw [← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hn⟩)
  have hd : (univ \ S).card < Fintype.card Ω := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  exact h (glue hs _ x (small hs hc) (small (f.whole.sdiff hs (subset_univ _)) hd))

theorem small_failure [Fintype V] [DecidableEq V]
    (hP : HereditarySize G P) (x : V) (h : failure G H T P A n) :
    ∃ k ≤ n, k ≤ atomBound (Fintype.card V) ∧ failure G H T P A k := by
  classical
  have h' : ∃ k, failure G H T P A k := ⟨n,h⟩
  have hm := Nat.find_spec h'
  refine ⟨Nat.find h',Nat.find_min' h' h,?_,hm⟩
  obtain ⟨Ω,_,s,f,he,hp,ha,hf⟩ := hm
  rw [← he] at hp ⊢
  apply Fold.Atom.bound (f := f) _ x
  exact minimum_atom hP x hp ha hf fun k hk => Nat.find_min h' (hk.trans_eq he)

/-- A test on finite initial segments suffices for arbitrary named palettes.
The palette and scale bounds are independent of the target. -/
theorem finite_test [Fintype V] [DecidableEq V] (H : SimpleGraph W)
    (T : PaletteTest V W M) (A : Set V → Prop) (hP : HereditarySize G P) (x : V) :
    (∀ (Ω : Type) [Fintype Ω] (s) (f : Fold G Ω s), P s (Fintype.card Ω) →
      (∀ o, A (f.supportAt o)) → T.passes H f) ↔
    ∀ k ≤ atomBound (Fintype.card V), ∀ s ≤ k, ∀ f : Fold G (Fin k) s, P s k →
      (∀ o, A (f.supportAt o)) → T.passes H f := by
  constructor
  · intro h k _ s _ f hp
    exact h _ _ f (by simpa)
  · intro h Ω _ s f hp ha
    by_contra hf
    have hf' : failure G H T P A (Fintype.card Ω) := ⟨Ω,_,s,f,rfl,hp,ha,hf⟩
    obtain ⟨k,-,hk,Ω',_,u,g,rfl,hp',ha',hg⟩ := small_failure hP x hf'
    let e := Fintype.equivFin Ω'
    have hu := card_le_univ (g.colors x)
    rw [g.size] at hu
    apply hg
    apply (relabel_iff g e).mp
    refine h _ hk _ hu _ hp' ?_
    intro o
    obtain ⟨o,rfl⟩ := e.surjective o
    rw [Fold.relabel_support]
    exact ha' o

end PaletteTest
end FracDenom
