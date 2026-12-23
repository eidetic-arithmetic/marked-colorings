/-
A common control may release all the observed counts at once.
Closed switches only require zero on their own coordinates.
-/
import FracDenom.TrayRack

open SimpleGraph Finset
namespace FracDenom.Tray
open Branch
open Guard (Wire Word target aux main)

variable {J W X V Ω : Type} {s Q M d g : ℕ} {K : Book W} {L : Book X} {b : X}
    {A : Set J} {z : J → ℕ}

def wire (f : J ↪ W) (j : J) : Wire W X := target (f j)

def closed (f : J ↪ W) (A : Set J) : Set (Wire W X) := insert (aux 2) (wire f '' A)

def display (P : Panel (Wire W X) V) (f : J ↪ W) : Rack J V :=
  ⟨fun A => P.graph (closed f A),fun j => P.left (wire f j),fun j => P.right (wire f j)⟩

theorem wire_injective (f : J ↪ W) : Function.Injective (wire (X := X) f) :=
  fun _ _ e => f.injective (Sum.inl.inj e)

theorem silent {σ : Fin s → Word W X} (f : J ↪ W)
    (h : off A (counts f (main σ))) : Silent (wire f '' A) σ := by
  classical
  rintro _ ⟨j,hj,rfl⟩ i
  have he := h j hj
  rw [counts,Guard.tally_eq] at he
  have hn := card_eq_zero.mp he
  by_contra! hh
  have h₀ : σ i (wire f j) = true := Bool.eq_true_of_not_eq_false hh
  have hi : i ∈ univ.filter fun k => bit (f j) (main σ k) := mem_filter.mpr ⟨mem_univ _,h₀⟩
  exact (notMem_empty i) (hn ▸ hi)

variable {P : Panel (Wire W X) V} {f : J ↪ W}

theorem observe [DecidableEq Ω] {σ : Fin s → Word W X} {T : Set (Wire W X)}
    {u : Fold (P.graph T) Ω s} (h : P.Shows u σ) (j : J) :
    u.joint (P.left (wire f j)) (P.right (wire f j)) = counts f (main σ) j := by
  rw [h.read]
  exact (Guard.tally_eq (main σ) (bit (f j))).symm

variable [Fintype V] [DecidableEq V] (h : P.Realizes (Guard.System K L b M) d g)
include h

theorem emit {τ : Fin s → W → Bool} (ht : K.Good τ) (hz : off A (counts f τ)) :
    (display P f).gives A s (3*s) (counts f τ) := by
  obtain ⟨σ,hs,hv,rfl⟩ := Guard.steady L b M ht
  have hc : Silent (closed f A) σ := by
    intro j hj
    rcases hj with rfl|hj
    · exact hv _ (Set.mem_singleton _)
    · exact silent f hz j hj
  obtain ⟨u,hu⟩ := h.complete σ hs hc
  exact ⟨_,inferInstance,inferInstance,u,by simp [mul_comm],
    fun i j => (hu.same _).trans (hu.same _).symm,funext (observe hu)⟩

theorem extra {σ : Fin s → Word W X} (hs : Guard.System K L b M s σ)
    (hz : off A (counts f (main σ))) (he : tally σ Guard.spare = 1) :
    (display P f).gives A s (3*s+1) (counts f (main σ)) := by
  obtain ⟨u,hu⟩ := h.complete σ hs (silent f hz)
  have hh : u.joint (P.left (aux 2)) (P.right (aux 2)) = 1 := by
    rw [hu.read,← he]; unfold tally Guard.spare; congr 2
  have hr := replace_lists u hh
  rw [← h.toggle] at hr
  obtain ⟨v,hv⟩ := hr
  refine ⟨_,inferInstance,inferInstance,v,by simp [mul_comm],?_,?_⟩
  · intro i j
    change v.colors (P.left _) = v.colors (P.left _)
    rw [hv _ (h.separate _ _),hv _ (h.separate _ _),hu.same,hu.same]
  · funext j
    have hj : wire f j ≠ (aux 2 : Wire W X) := by simp [wire,target,aux]
    change v.joint (P.left (wire f j)) (P.right (wire f j)) = _
    rw [← observe hu]
    simp only [Fold.joint,hv _ (h.separate _ _),hv _ (h.injective.ne hj),disjSum_empty,
      ← map_inter,card_map]

theorem release (r : Guard.Rare L b Q M) (hs : 0 < s) (hu : s ≤ Q)
    (hz : ∀ j, z j ≤ s) (ha : off A z) : (display P f).gives A s (3*s+1) z := by
  classical
  let τ (i : Fin s) := Function.extend f (fun j => decide (i.val < z j)) (fun _ => false)
  obtain ⟨σ,hσ,he,hτ⟩ := r.free (K := K) τ hs hu
  have hh : counts f (main σ) = z := by
    rw [hτ]
    funext j
    refine (Guard.count_initial (σ := τ) (p := bit (f j)) (z j) fun i => ?_).trans (min_eq_right (hz j))
    simp [bit,τ,f.injective.extend_apply]
  rw [← hh]
  exact extra h hσ (by rwa [hh]) he

end FracDenom.Tray
