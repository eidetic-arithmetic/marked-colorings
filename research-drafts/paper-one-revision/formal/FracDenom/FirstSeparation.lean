/-
At the first scale where one extra symbol fails for a pair forced to
agree at optimum, precisely one orbit disappears. All other profiles
at that scale are still feasible.
-/
import FracDenom.PairSets
import FracDenom.Exchange

open Finset SimpleGraph

namespace FracDenom
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s t n m z w k : ℕ}

lemma pairCount.add (h : pairCount G a b s n z) (g : pairCount G a b t m w) :
    pairCount G a b (s+t) (n+m) (z+w) :=
  Occurs.add h g

lemma pairCount.pad (h : pairCount G a b s n z) (hn : n ≤ m) :
    pairCount G a b s m z := Occurs.pad h hn

lemma pairCount.bounds (h : pairCount G a b s n z) (ht : TriangleAt G a) :
    z ≤ s ∧ 3*s ≤ n := ⟨Occurs.bounded h (),Occurs.lower h ht⟩

/-- The first positive order at which one spare symbol cannot separate the marks. -/
structure FirstSeparation (G : SimpleGraph V) (a b : V) (k : ℕ) : Prop where
  triangle : TriangleAt G a
  tight : ∀ t z, pairCount G a b t (3*t) z ↔ z = t
  starts : 1 < k
  before : ∀ t, 0 < t → t < k → pairCount G a b t (3*t+1) 0
  fails : ¬ pairCount G a b k (3*k+1) 0

namespace FirstSeparation
variable (h : FirstSeparation G a b k)
include h

lemma positive (hz : z ≤ s) (hn : 3*s < n) (hgap : s-z < k) :
    pairCount G a b s n z := by
  have g := (h.tight z z).mpr rfl
  by_cases he : z = s
  · subst z; exact g.pad hn.le
  have p := (h.before (s-z) (by omega) hgap).add g
  rw [Nat.sub_add_cancel hz,zero_add] at p
  exact p.pad (by omega)

lemma two (hn : 3*k+2 ≤ n) : pairCount G a b k n 0 := by
  have hk := h.starts
  have p := (h.before (k-1) (by omega) (by omega)).add (h.before 1 (by decide) hk)
  rw [Nat.sub_add_cancel hk.le] at p
  exact p.pad (by omega)

/-- All overlap tests at all palette sizes, through and including the first failure. -/
theorem profile (hs : s ≤ k) :
    pairCount G a b s n z ↔
      z ≤ s ∧ 3*s ≤ n ∧ (n = 3*s → z = s) ∧ ¬ (s = k ∧ n = 3*s+1 ∧ z = 0) := by
  constructor
  · intro p
    obtain ⟨hz,hn⟩ := p.bounds h.triangle
    exact ⟨hz,hn,fun e => (h.tight s z).mp (e ▸ p),
      fun ⟨e,d,f⟩ => h.fails (by subst s n z; exact p)⟩
  · rintro ⟨hz,hn,ht,hf⟩
    rcases hn.eq_or_lt with he | he
    · rw [← he]
      exact (h.tight s z).mpr (ht he.symm)
    by_cases he' : s-z < k
    · exact h.positive hz he he'
    have hk : s = k := by omega
    have hw : z = 0 := by omega
    subst s z
    exact h.two (by omega)

/-- A profile for actual named subsets, independent of a choice of enumeration. -/
theorem named [Fintype Ω] [DecidableEq Ω] {A B : Finset Ω} (hs : s ≤ k)
    (ha : A.card = s) (hb : B.card = s) :
    PairSets G a b s A B ↔
      3*s ≤ Fintype.card Ω ∧ (Fintype.card Ω = 3*s → A = B) ∧
      ¬ (s = k ∧ Fintype.card Ω = 3*s+1 ∧ Disjoint A B) := by
  have hz : (A ∩ B).card ≤ s := (card_le_card inter_subset_left).trans_eq ha
  have he : (A ∩ B).card = s ↔ A = B := by
    constructor
    · intro h'
      exact (eq_of_subset_of_card_le inter_subset_left (ha.trans h'.symm).le).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (hb.trans h'.symm).le)
    · rintro rfl; rwa [inter_self]
  rw [PairSets.iff ha hb,h.profile hs,and_iff_right hz,he,card_eq_zero,disjoint_iff_inter_eq_empty]

theorem smaller (hs : s < k) :
    pairCount G a b s n z ↔ z ≤ s ∧ 3*s ≤ n ∧ (n = 3*s → z = s) := by
  rw [h.profile hs.le]; simp [hs.ne]

theorem first_price :
    LeastPalette G a (Direct.single b) k (fun _ => 0) (3*k+2) := by
  refine ⟨h.two le_rfl,fun n p => ?_⟩
  obtain ⟨_,h1,h2,h3⟩ := (h.profile (s := k) (z := 0) (n := n) le_rfl).mp p
  have := h.starts
  omega

end FirstSeparation

namespace Direct.RangeForces
variable [Fintype V] [DecidableEq V] {L : ℕ} (h : RangeForces G a b 1 1 L)
include h

theorem tight_count (s z : ℕ) : pairCount G a b s (3*s) z ↔ z = s := by
  by_cases hs : 0 < s
  · simpa [pairCount] using h.exact (by decide) (by decide) hs z
  have : s = 0 := by omega
  subst s
  exact ⟨fun g => Nat.eq_zero_of_le_zero (g.bounds (h.triangles _)).1,
    fun e => by subst z; exact Occurs.zero⟩

end Direct.RangeForces
end FracDenom
