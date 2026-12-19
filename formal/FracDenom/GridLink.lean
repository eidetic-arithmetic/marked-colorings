/-
A single affine observation at any point of the unit interval, followed
by a chain that realizes all exchanges while preserving that observation
at equality.
-/
import FracDenom.GridCost
import FracDenom.CircleCell
import FracDenom.CircleMove

open SimpleGraph
namespace FracDenom

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {a x : V} {b y : W} {p k u v L j c d M : ℕ}

omit [DecidableEq V] in
theorem DegLE.add_edge (hg : DegLE G M) (a x : V) : DegLE (G ⊔ edge a x) (M+1) := by
  classical
  intro z
  let r := if z = a then x else a
  have hs : (G ⊔ edge a x).neighborSet z ⊆ insert r (G.neighborSet z) := by
    intro w h
    rcases h with h | h
    · exact Or.inr h
    left
    rw [edge_adj] at h
    unfold r
    split <;> grind
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le ..).trans (Nat.add_le_add_right (hg z) _))

omit [DecidableEq V] [Fintype V] [Fintype W] in
theorem Series.separated (ha : x ≠ a) (hb : y ≠ b) :
    ¬ (Series.graph G H a b).Adj (Series.left V b x) (Series.right a b y) := by
  rw [← mem_neighborSet,Series.left_nbr ha]
  rintro ⟨u,_,h⟩
  exact Series.apart a b hb h

namespace Rings
variable [NeZero p] (h : Ratio p k)
include h

theorem pin (hv : 0 < v) (hr : u.Coprime v) (e : Cell k u v j c d)
    (z : Direct.RangeForces G x a c d M) (hd : d ≤ M) :
    Charges p k u v (graph p k G) (X p k x) (Z p j a) ∧
      (graph p k G).Connected ∧ DegLE (graph p k G) (15*p) := by
  have q := curve h z.connected z.degree (A := fun t => d ∣ t) ⟨d,dvd_refl _,e.positive⟩
    (fun t => (z.folds e.positive e.reduced hd t).eq)
  refine ⟨⟨?_,?_⟩,q.connected,DegLE.of_le (Nat.sub_le ..) q.degree⟩
  · intro s
    rw [q.at_order,cost]
    by_cases hks : k ∣ s
    · obtain ⟨t,rfl⟩ := hks
      simp only [Nat.mul_div_cancel_left _ h.den,e.grid hv hr]
    · simp [hks]
  · intro Ω i l t f hn
    apply e.exchange
    rw [interpolate h f hn z.connected x a e.index,add_mul,
      decoded_joint h f hn z e.positive e.reduced]
    ring

theorem release (e : Charges p k u v G x a) (hc : Covered p k G)
    (z : Slider p k L (fun s => k*(s/k+1)) H b y) :
    Band p k u v L (Series.graph G H a b) (Series.left V b x) (Series.right a b y) := by
  refine ⟨⟨?_,?_⟩,(hc.series z.covered a b).tight h,?_⟩
  · intro s
    rw [Series.price,e.price,max_eq_left]
    exact (z.regular s).bound.trans (cost_bounds p k v s).1
  · intro Ω i l t f hn
    have h₁ := e.count (f.pull (Series.left V b)
      (fun _ _ h => (Series.one G H a b).map_adj h)) hn
    have h₂ := z.rigid (f.pull (Series.right a b)
      (fun _ _ h => (Series.two G H a b).map_adj h)) hn
    simp only [Fold.pull,Series.meet] at h₂
    rw [Fold.joint,← h₂]
    exact h₁
  · intro s hs hl r hr
    refine (z.move s hs hl).extend ?_ (e.next s) ((double_le h s).trans ?_) hr _ _
    · rw [Nat.mul_succ]
      have := Nat.div_add_mod s k
      have := Nat.mod_lt s h.den
      omega
    · exact Nat.le_add_right _ _

end Rings
end FracDenom
