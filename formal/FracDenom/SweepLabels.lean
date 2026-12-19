/-
Telescope the indicator of one label from the bottom to the
top of each cut. This supplies the signed circulations used
in the girth bound.
-/
import FracDenom.SweepMove

open Finset SimpleGraph
namespace FracDenom.Sweep
noncomputable section
open Classical

variable {E K : Type} [AddCommGroup K]

def below (S : Finset E) (h : E → ℝ) (w : E → K) (j : E) :=
  ∑ i ∈ S.filter (fun i => h i < h j), w i

theorem telescope (S : Finset E) (h : E → ℝ) (w : E → K) (p : K → ℤ)
    (hi : Set.InjOn h S) :
    ∑ j ∈ S, (p (below S h w j) - p (below S h w j + w j)) =
      p 0 - p (∑ j ∈ S, w j) := by
  generalize he : S.card = n
  induction n generalizing S with
  | zero => simp [card_eq_zero.mp he]
  | succ n ih =>
    obtain ⟨a,ha,hm⟩ := S.exists_max_image h (card_pos.mp (by omega))
    let T := S.erase a
    have ht : T ⊆ S := erase_subset ..
    have hh := ih T (hi.mono ht) (by rw [show T = S.erase a from rfl,card_erase_of_mem ha,he]; omega)
    have hb (j) (hj : j ∈ T) : below S h w j = below T h w j := by
      unfold below
      have hn := (hm j (ht hj)).not_gt
      congr 1
      ext i
      by_cases e : i = a
      · simp [T,e,hn]
      simp [T,e]
    have hu : below S h w a = ∑ j ∈ T, w j := by
      unfold below
      congr 1
      ext j
      rw [mem_filter,mem_erase]
      exact ⟨fun hj => ⟨fun e => hj.2.ne (congrArg h e),hj.1⟩,fun hj =>
        ⟨hj.2,(hm _ hj.2).lt_of_ne (fun e => hj.1 (hi hj.2 ha e))⟩⟩
    rw [← sum_erase_add _ _ ha,← sum_erase_add S w ha,hu]
    change (∑ j ∈ T, _) + _ = _
    have hz : (∑ j ∈ T, (p (below S h w j) - p (below S h w j + w j))) =
        p 0 - p (∑ j ∈ T, w j) := by
      refine Eq.trans (sum_congr rfl fun j hj => ?_) hh
      rw [hb _ hj]
    rw [hz]
    exact sub_add_sub_cancel ..

namespace Plot

variable {V : Type} [Fintype V] [Fintype E] {A : Arrows V E} (D : Plot A)
    {t : ℝ} {e : E}

def coordinate (e : E) : Label A := fun w => w.val e

def bank : Bank A where
  low e := D.lower (D.middle e).choose e
  high e := D.lower (D.middle e).choose e + coordinate e
  read e w := by simp [coordinate]

omit [Fintype V] in
theorem heights (t : ℝ) : Set.InjOn (fun e => D.line e t) (D.active t) := by
  intro i hi j hj he
  obtain ⟨hl,hr⟩ := D.mem_active.mp hi
  obtain ⟨hm,hn⟩ := D.weak (D.mem_active.mp hj)
  by_contra hn'
  exact D.apart hn' hl hr hm hn he.symm

theorem at_cut (ht : D.Clear t) (he : e ∈ D.active t) :
    D.bank.low e = below (D.active t) (fun j => D.line j t) (coordinate (A := A)) e := by
  have hh := D.mem_active.mp he
  have h := (D.middle e).choose_spec
  change D.lower _ e = _
  rw [D.same h.2 hh h.1 ht]
  funext w
  unfold below lower
  rw [sum_filter,Finset.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  simp only [D.compare hh (D.weak (D.mem_active.mp hj))]
  split <;> rfl

theorem jump_closed (z : Label A) : Closed A (D.bank.jump z) := by
  apply (D.cuts _).mpr
  intro t ht
  let p (u : Label A) : ℤ := if u = z then 1 else 0
  let h (i : E) := D.line i t
  let w : E → Label A := coordinate
  have hz : ∑ e ∈ D.active t, w e = 0 := by
    funext u
    change (∑ e ∈ D.active t, (fun x : Flow A => x.val e)) u = 0
    rw [Finset.sum_apply]
    exact (D.cuts u.val).mp u.property t ht
  have hp := telescope (D.active t) h w p (D.heights t)
  rw [hz,sub_self] at hp
  refine Eq.trans (sum_congr rfl fun e he => ?_) hp
  change p (D.bank.low e) - p (D.bank.low e + w e) = _
  rw [D.at_cut ht he]

include D in
theorem bound {G : SimpleGraph V} (ha : Listed G A) (o : V) {g : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth) (he : Fintype.card V ≤ Fintype.card E) :
    g * (Fintype.card E + 2 - Fintype.card V) ≤ 2 * Fintype.card E :=
  cycles ha D.bank D.jump_closed o hg he

end Plot
end
end FracDenom.Sweep
