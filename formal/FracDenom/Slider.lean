/-
A two-terminal graph that locks at the fractional bound. Its capacity
at the first larger integer palette is additive under vertex sums.
-/
import FracDenom.CircleTwins

open SimpleGraph
namespace FracDenom.Rings

variable {V W : Type} {p k L : ℕ} [NeZero p] {G : SimpleGraph V} {H : SimpleGraph W}
    {x a : V} {b y : W} {d e : ℕ → ℕ}

theorem Covered.series [DecidableEq W] (hg : Covered p k G) (hh : Covered p k H)
    (a : V) (b : W) : Covered p k (Series.graph G H a b) := by
  intro v
  rcases Series.cover a b v with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · obtain ⟨f,i,rfl⟩ := hg u
    exact ⟨(Series.one G H a b).comp f,i,rfl⟩
  · obtain ⟨f,i,rfl⟩ := hh u
    exact ⟨(Series.two G H a b).comp f,i,rfl⟩

structure Slider (p k L : ℕ) [NeZero p] (d : ℕ → ℕ) (G : SimpleGraph V) (x a : V) : Prop where
  distinct : x ≠ a
  connected : G.Connected
  degree : DegLE G (30*p)
  first : (G.neighborSet x).ncard ≤ 15*p
  last : (G.neighborSet a).ncard ≤ 15*p
  covered : Covered p k G
  regular : ∀ s, HasFold G s (roundUp p k s)
  rigid : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {t : ℕ},
    ∀ f : Fold G Ω (k*t), Fintype.card Ω = p*t → f.colors x = f.colors a
  move : ∀ s, 0 < s → s ≤ k*L → Moves G x a s (extra p k s) (d s)

namespace Slider
variable [Fintype V] [Fintype W] [DecidableEq W]

theorem series (hg : Slider p k L d G x a) (hh : Slider p k L e H b y) :
    Slider p k L (fun s => d s + e s) (Series.graph G H a b)
      (Series.left V b x) (Series.right a b y) := by
  refine ⟨Series.apart a b hh.distinct.symm,Series.connected G H a b hg.connected hh.connected,
    Series.degree hg.degree hh.degree ?_,?_,?_,hg.covered.series hh.covered a b,
    fun s => (Series.fold_iff ..).mpr ⟨hg.regular s,hh.regular s⟩,?_,
    fun s hs hl => (hg.move s hs hl).series (hh.move s hs hl)⟩
  · have := hg.last
    have := hh.first
    omega
  · rw [Series.left_nbr hg.distinct]
    exact le_trans Set.ncard_image_le hg.first
  · rw [Series.right_nbr hh.distinct.symm]
    exact le_trans Set.ncard_image_le hh.last
  · intro Ω i j t f hn
    have h₁ := hg.rigid (f.pull (Series.left V b)
      (fun _ _ h => (Series.one G H a b).map_adj h)) hn
    have h₂ := hh.rigid (f.pull (Series.right a b)
      (fun _ _ h => (Series.two G H a b).map_adj h)) hn
    simp only [Fold.pull,Series.meet] at h₁ h₂
    exact h₁.trans h₂

theorem chain [DecidableEq V] (h : Slider p k L d G x a) (m : ℕ) (hm : 0 < m) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (J : SimpleGraph U) (u v : U),
      Fintype.card U ≤ m*Fintype.card V ∧ Slider p k L (fun s => m*d s) J u v := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨V,inferInstance,inferInstance,G,x,a,by simp,by simpa using h⟩
  | succ n _ ih =>
    obtain ⟨U,i,j,J,u,v,ho,hj⟩ := ih
    refine ⟨_,inferInstance,inferInstance,Series.graph J G v x,Series.left U x u,Series.right v x a,?_,?_⟩
    · have := Series.order (V := U) x
      rw [Nat.succ_mul]
      omega
    · simp only [Nat.succ_mul]
      exact hj.series h

end Slider

theorem Duplicate.slider (h : Ratio p k) (L : ℕ) :
    Slider p k L (fun _ => 1) (net p k) (start p) (stop p) := by
  have hp := h.room
  have hb : DegLE (net p k) (15*p) := by
    intro x
    have he : Fintype.card (Vert p) = p+1 := by simp [Vert,ZMod.card]
    exact (Set.ncard_le_card _).trans (by rw [Nat.card_eq_fintype_card]; exact he.trans_le (by omega))
  refine ⟨by simp [start,stop],Twins.connected (Rings.connected h)
    (jump h 0 le_rfl (by omega)) 1,DegLE.of_le (by omega) hb,hb _,hb _,covered p k,
    fun s => hasFold_pull ?_ (circle_fold h s),fun f hn => equal h f hn,
    fun _ hs _ => move h hs⟩
  exact ⟨Twins.collapse 0 1,fun e => e⟩

end FracDenom.Rings
