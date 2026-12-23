/-
One optimal fold recovers the feasible counts at all folds and
palette sizes. This also fixes the resistance to adding an edge.
-/
import FracDenom.TwoFan
import FracDenom.Synchrony

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {i j : V} {r l u s δ z : ℕ}

structure Ends (G : SimpleGraph V) (i j : V) (r l u : ℕ) : Prop where
  low : pairCount G i j r (2*r+1) l
  high : pairCount G i j r (2*r+1) u
  bound : ∀ w, pairCount G i j r (2*r+1) w → l ≤ w ∧ w ≤ u

structure Spectrum (G : SimpleGraph V) (i j : V) (r l u : ℕ) : Prop where
  pos : 0 < r
  order : l ≤ u
  room : u ≤ r
  test : ∀ s δ z, pairCount G i j s (2*s+δ) z ↔
    z ≤ s ∧ s ≤ r*δ ∧ s ≤ z+(r-l)*δ ∧ z ≤ u*δ

theorem count_le (h : pairCount G i j s δ z) : z ≤ s := by
  obtain ⟨Ω,t,d,f,_,hf⟩ := h
  exact (hf ()).symm.le.trans ((card_le_card inter_subset_left).trans_eq (f.size i))

theorem First.ends (h : First G r) (hG : TreewidthLE G 2) (i j : V) :
    ∃ l u, Ends G i j r l u := by
  classical
  let B := (range (r+1)).filter fun w => pairCount G i j r (2*r+1) w
  have mem (w : ℕ) : w ∈ B ↔ pairCount G i j r (2*r+1) w := by
    simp only [B,mem_filter,mem_range]
    exact ⟨And.right,fun e => ⟨Nat.lt_succ_of_le (count_le e),e⟩⟩
  obtain ⟨w,hw⟩ := h.realizes hG i j
  have hb : B.Nonempty := ⟨_,(mem _).mpr hw⟩
  exact ⟨B.min' hb,B.max' hb,(mem _).mp (min'_mem _ _),(mem _).mp (max'_mem _ _),
    fun x hx => ⟨min'_le _ _ ((mem _).mpr hx),le_max' _ _ ((mem _).mpr hx)⟩⟩

theorem Ends.even (h : Ends G i j r l u) (hG : TreewidthLE (G ⊔ edge i j) 2) (hl : 0 < l) :
    ∃ p : G.Walk i j, p.length = 2*(r-l) := by
  obtain ⟨_,hc,h₁,h₂⟩ := (marked (δ := 1) hG).mp h.low
  simp only [mul_one] at h₁ h₂
  by_contra hn
  suffices pairCount G i j r (2*r+1) (l-1) by have := h.bound _ this; omega
  apply (marked (δ := 1) hG).mpr
  refine ⟨by have := count_le h.low; omega,hc,?_,?_⟩
  · intro p m hp
    have := h₁ p hp
    have hm : m ≠ r-l := fun he => hn ⟨p,by omega⟩
    omega
  · intro p m hp
    have := h₂ p hp; omega

theorem Ends.odd (h : Ends G i j r l u) (hG : TreewidthLE (G ⊔ edge i j) 2) (hu : u < r) :
    ∃ p : G.Walk i j, p.length = 2*u+1 := by
  obtain ⟨_,hc,h₁,h₂⟩ := (marked (δ := 1) hG).mp h.high
  simp only [mul_one] at h₁ h₂
  by_contra hn
  suffices pairCount G i j r (2*r+1) (u+1) by have := h.bound _ this; omega
  apply (marked (δ := 1) hG).mpr
  refine ⟨by omega,hc,?_,?_⟩
  · intro p m hp
    have := h₁ p hp; omega
  · intro p m hp
    have := h₂ p hp
    have hm : m ≠ u := fun he => hn ⟨p,by omega⟩
    omega

theorem Ends.spectrum (h : Ends G i j r l u) (hf : First G r)
    (hG : TreewidthLE (G ⊔ edge i j) 2) : Spectrum G i j r l u := by
  refine ⟨hf.pos,(h.bound _ h.high).1,count_le h.high,?_⟩
  intro s δ z
  rw [marked hG]
  constructor
  · rintro ⟨hz,hc,he,ho⟩
    obtain ⟨x,p,hp⟩ := hf.1
    have hs := hc p hp
    refine ⟨hz,hs,?_,?_⟩
    · by_cases hl : 0 < l
      · obtain ⟨q,hq⟩ := h.even hG hl
        exact he q hq
      · rw [Nat.eq_zero_of_not_pos hl,Nat.sub_zero]; omega
    · rcases lt_or_ge u r with hu|hu
      · obtain ⟨q,hq⟩ := h.odd hG hu
        exact ho q hq
      · exact hz.trans (hs.trans (Nat.mul_le_mul_right _ hu))
  · rintro ⟨hz,hs,he,ho⟩
    refine ⟨hz,fun x p m hp => hs.trans (Nat.mul_le_mul_right _ (hf.2 m ⟨x,p,hp⟩)),?_,?_⟩
    · intro p m hp
      have hh := ((marked (δ := 1) hG).mp h.low).2.2.1 p hp
      rw [mul_one] at hh
      exact he.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : r-l ≤ m)) z)
    · intro p m hp
      have hh := ((marked (δ := 1) hG).mp h.high).2.2.2 p hp
      rw [mul_one] at hh
      exact ho.trans (Nat.mul_le_mul_right _ hh)

theorem Spectrum.tight (h : Spectrum G i j r l u) :
    pairCount G i j r (2*r+1) z ↔ l ≤ z ∧ z ≤ u := by
  rw [h.test r 1]
  have := h.room
  have := h.order
  omega

theorem Spectrum.ends (h : Spectrum G i j r l u) : Ends G i j r l u :=
  ⟨h.tight.mpr ⟨le_rfl,h.order⟩,h.tight.mpr ⟨h.order,le_rfl⟩,fun _ => h.tight.mp⟩

theorem Spectrum.named (h : Spectrum G i j r l u) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (hn : Fintype.card Ω = 2*s+δ) {A B : Finset Ω} (ha : A.card = s) (hb : B.card = s) :
    PairSets G i j s A B ↔ s ≤ r*δ ∧ s ≤ (A ∩ B).card + (r-l)*δ ∧ (A ∩ B).card ≤ u*δ := by
  rw [PairSets.iff ha hb,hn,h.test,and_iff_right ((card_le_card inter_subset_left).trans_eq ha)]

end FracDenom.Two
