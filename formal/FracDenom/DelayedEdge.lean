/-
A single edge changes no optimum, even on the full vertex set. The first
distinguishing palette at the two marked vertices loses exactly the orbit
of disjoint sets at an order which can be superexponentially large.
-/
import FracDenom.SwitchPrice

open Finset SimpleGraph
namespace FracDenom
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {G J : SimpleGraph V} {a b p q : V} {s k L : ℕ}

noncomputable def probeRise (G : SimpleGraph V) (a b : V) :=
  fracChromaticNumber (G ⊔ edge a b) - 3

/-- The edge pq preserves the full optimum of G. Its effect at a,b first
appears with one spare symbol and order k. -/
structure DelayedEdge (G J : SimpleGraph V) (a b p q : V) (k : ℕ) : Prop where
  apart : p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b
  absent : ¬ G.Adj p q
  update : J = G ⊔ edge p q
  probe : ¬ J.Adj a b
  connected : G.Connected
  triangles : ∀ v, TriangleAt G v
  degree : DegLE (J ⊔ edge a b) 4
  old : Synchrony G a b
  new : Synchrony J a b
  same : PreservesFace G J 3 ∧ PreservesFace J G 3
  first : FirstSeparation J a b k
  continues : ∀ t, 0 < t → t ≤ k → pairCount G a b t (3*t+1) 0
  advance : ∀ s d, HasFold (J ⊔ edge a b) s (3*s+d) →
    HasFold (G ⊔ edge a b) (s+d) (3*(s+d)+d)
  double : ∀ s d, HasFold (G ⊔ edge a b) s (3*s+d) →
    HasFold (J ⊔ edge a b) (2*s) (3*(2*s)+3*d)
  rates : 2 * probeRise J a b ≤ 3 * probeRise G a b ∧
    probeRise G a b ≤ probeRise J a b / (1 + probeRise J a b) ∧
    probeRise G a b < probeRise J a b

namespace DelayedEdge
variable (h : DelayedEdge G J a b p q k)
include h

theorem mono : G ≤ J := by rw [h.update]; exact le_sup_left

theorem other :
    ∃ t, k < t ∧ FirstSeparation G a b t ∧ (t-1)^2 ≤ Fintype.card V ^ Fintype.card V :=
  h.old.first (by have := h.first.starts; omega) h.continues

theorem named [Fintype Ω] [DecidableEq Ω] {A B : Finset Ω}
    (hs : s ≤ k) (ha : A.card = s) (hb : B.card = s) :
    (PairSets G a b s A B ↔ 3*s ≤ Fintype.card Ω ∧ (Fintype.card Ω = 3*s → A = B)) ∧
    (PairSets J a b s A B ↔ PairSets G a b s A B ∧
      ¬ (s = k ∧ Fintype.card Ω = 3*s+1 ∧ Disjoint A B)) := by
  obtain ⟨t,hkt,ht,-⟩ := h.other
  have he : s ≠ t := (hs.trans_lt hkt).ne
  rw [ht.named (hs.trans hkt.le) ha hb,h.first.named hs ha hb]
  simp [he,and_assoc]

theorem agree [Fintype Ω] [DecidableEq Ω] {A B : Finset Ω}
    (ha : A.card = s) (hb : B.card = s) (hsmall : s < k ∨ Fintype.card Ω < 3*k+1) :
    PairSets G a b s A B ↔ PairSets J a b s A B := by
  by_cases hs : s ≤ k
  · rw [(h.named hs ha hb).2]
    exact ⟨fun g => ⟨g,by omega⟩,And.left⟩
  have aux {K : SimpleGraph V} (ht : TriangleAt K a) : ¬ PairSets K a b s A B := by
    rintro ⟨f,-,-⟩
    have := f.lower ht
    omega
  exact iff_of_false (aux h.old.left) (aux h.new.left)

theorem counts :
    LeastPalette G a (Direct.single b) k (fun _ => 0) (3*k+1) ∧
    LeastPalette J a (Direct.single b) k (fun _ => 0) (3*k+2) := by
  have hk : 0 < k := by have := h.first.starts; omega
  refine ⟨⟨h.continues _ hk le_rfl,fun n hn => ?_⟩,h.first.first_price⟩
  exact (h.old.price hk (h.continues _ hk le_rfl)).2 _
    ((pairCount.join_iff h.old.distinct).mp hn)

theorem prices :
    (∀ t, 0 < t → t < k →
      LeastFold (G ⊔ edge a b) t (3*t+1) ∧ LeastFold (J ⊔ edge a b) t (3*t+1)) ∧
    LeastFold (G ⊔ edge a b) k (3*k+1) ∧ LeastFold (J ⊔ edge a b) k (3*k+2) :=
  ⟨fun t ht he => ⟨h.old.price ht (h.continues t ht he.le),
      h.new.price ht (h.first.before t ht he)⟩,
   h.old.price (by have := h.first.starts; omega)
    (h.continues k (by have := h.first.starts; omega) le_rfl),h.first.price h.new.distinct⟩

theorem rises : 0 < probeRise G a b ∧ probeRise G a b < probeRise J a b ∧
    probeRise J a b ≤ 1 / ((k-1 : ℕ) : ℝ) := by
  have hp : 0 < k-1 := by have := h.first.starts; omega
  refine ⟨sub_pos.mpr h.old.positive,h.rates.2.2,?_⟩
  have he := ((h.prices.1 _ hp (by omega)).2.1.one_upper hp)
  unfold probeRise; linarith

theorem denominators (c : ℤ) (d : ℕ) (hd : 0 < d)
    (he : fracChromaticNumber (G ⊔ edge a b) = c / d ∨
      fracChromaticNumber (J ⊔ edge a b) = c / d) : k-1 ≤ d := by
  have hp : 0 < k-1 := by have := h.first.starts; omega
  obtain ⟨g,j⟩ := h.prices.1 _ hp (by omega)
  exact he.elim (gap_denominator hp h.old.positive (g.1.one_upper hp) hd)
    (gap_denominator hp h.new.positive (j.1.one_upper hp) hd)

end DelayedEdge

namespace Switch
variable {y : V}

lemma continues_at (h : Synchrony G a y)
    (hf : FirstSeparation (graph G y true) (.inl a) mark k) :
    ∀ t, 0 < t → t ≤ k → pairCount (graph G y false) (.inl a) mark t (3*t+1) 0 := by
  intro t ht he
  have hk := hf.starts
  rcases he.eq_or_lt with e|e
  · subst t
    have hp : 0 < k-1 := by omega
    have g := (pairCount.join_iff (terminal (on := true) h).distinct).mp
      (hf.before _ hp (by omega))
    have hw := extra_order h g
    rw [Nat.sub_add_cancel hk.le] at hw
    exact (pairCount.join_iff (terminal (on := false) h).distinct).mpr hw
  · obtain ⟨w,hw,hg⟩ := separate_iff.mp (hf.before t ht e)
    exact separate_iff.mpr ⟨w,by simp [width] at hw ⊢; omega,hg⟩

theorem delay (h : Synchrony G a y) (hg : DegLE G 4) (hc : G.Connected)
    (ht : ∀ v, TriangleAt G v) (ha : (G.neighborSet a).ncard ≤ 3)
    (hy : (G.neighborSet y).ncard ≤ 2) (hL : 0 < L)
    (hx : ∀ t, 0 < t → t ≤ L → pairCount G a y t (3*t+1) 0) :
    ∃ k, L < k ∧ DelayedEdge (graph G y false) (graph G y true) (.inl a) mark left right k := by
  obtain ⟨k,hk,hf,-⟩ := (terminal (on := true) h).first hL
    (fun t hp he => separate_iff.mpr ⟨0,Nat.zero_le _,hx t hp he⟩)
  refine ⟨k,hk,⟨by simp [left,right,mark],switch_absent,update _ _,probe_absent h.distinct,
    connected hc,triangles ht,joined hg ha hy h.distinct,terminal h,terminal h,same_face _ _,
    hf,continues_at h hf,fun _ _ => extra_order h,fun _ _ => extra_symbols,(rates h).2⟩⟩

end Switch
end FracDenom
