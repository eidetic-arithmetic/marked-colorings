/-
Integral consistency on the bags. Align the named copies by a
permutation on each parent edge, then use the products of those
permutations along the unique paths from the root.
-/
import FracDenom.TreewidthSharp
import FracDenom.Fold

open Finset SimpleGraph
namespace FracDenom.Tree

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n t : ℕ}
    {B : V → Finset V} {rk : V → ℕ} {par : V → V}
    {w : V → Finset V → ℕ}

variable [Fintype V]
def MatchRows (B : V → Finset V) (rk : V → ℕ) (par : V → V) (w : V → Finset V → ℕ) :=
  ∀ v, rk v ≠ 0 → ∀ U, ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), w v S =
    ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), w (par v) S


theorem MatchRows.total (h : MatchRows B rk par w)
    (hp : ∀ v, rk v ≠ 0 → rk (par v) < rk v) {r : V} (hr : rk r = 0)
    (hi : Function.Injective rk) (v : V) : ∑ S, w v S = ∑ S, w r S := by
  induction v using WellFounded.induction (InvImage.wf rk Nat.lt_wfRel.wf) with
  | h v ih =>
    by_cases e : rk v = 0
    · rw [hi (e.trans hr.symm)]
    rw [← ih (par v) (hp v e)]
    have eq (u : V) : ∑ S, w u S =
        ∑ U, ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), w u S := by
      exact (sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun S => S ∩ X B v)
        (fun _ _ => mem_univ _) (w u)).symm
    rw [eq v,eq (par v)]
    exact sum_congr rfl fun U _ => h v e U

omit [DecidableEq V] [Fintype V] in
theorem along_tree (hp : ∀ v, rk v ≠ 0 → rk (par v) < rk v)
    (σ : V → Equiv.Perm (Fin n)) :
    ∃ π : V → Equiv.Perm (Fin n), ∀ v, rk v ≠ 0 →
      π v = (π (par v)).trans (σ v) := by
  let π : V → Equiv.Perm (Fin n) := (InvImage.wf rk Nat.lt_wfRel.wf).fix
    (C := fun _ => Equiv.Perm (Fin n)) fun v rec =>
      if e : rk v ≠ 0 then (rec (par v) (hp v e)).trans (σ v) else Equiv.refl _
  refine ⟨π,fun v h => ?_⟩
  unfold π
  conv_lhs => rw [WellFounded.fix_eq]
  rw [dite_eq_left h]

theorem MatchRows.lists (h : MatchRows B rk par w)
    (hp : ∀ v, rk v ≠ 0 → rk (par v) < rk v)
    (ht : ∀ v, ∑ S, w v S = n) :
    ∃ L : V → Fin n → Finset V,
      (∀ v i, w v (L v i) ≠ 0) ∧
      (∀ v (P : Finset V → Prop) [DecidablePred P],
        (univ.filter fun i => P (L v i)).card = ∑ S ∈ univ.filter P, w v S) ∧
      ∀ v, rk v ≠ 0 → ∀ i, L v i ∩ X B v = L (par v) i ∩ X B v := by
  choose A hA hc using fun v => list_of_counts (w v) (ht v)
  let R := fun (u v : V) (i : Fin n) => A u i ∩ X B v
  have he (v : V) (e : rk v ≠ 0) (U : Finset V) :
      Fintype.card {i // R (par v) v i = U} = Fintype.card {i // R v v i = U} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact (hc (par v) (fun S => S ∩ X B v = U)).trans
      ((h v e U).symm.trans (hc v (fun S => S ∩ X B v = U)).symm)
  have find (v : V) : ∃ σ : Equiv.Perm (Fin n),
      rk v ≠ 0 → ∀ i, R v v (σ i) = R (par v) v i := by
    by_cases e : rk v ≠ 0
    · let m := fun U => Fintype.equivOfCardEq (he v e U)
      exact ⟨Equiv.ofFiberEquiv m,fun _ i => Equiv.ofFiberEquiv_map m i⟩
    exact ⟨Equiv.refl _,fun a => (e a).elim⟩
  choose σ hσ using find
  obtain ⟨π,hπ⟩ := along_tree hp σ
  refine ⟨fun v i => A v (π v i),fun v i => hA v _,?_,?_⟩
  · intro v P _
    rw [← hc v P]
    exact card_bij' (fun i _ => π v i) (fun i _ => (π v).symm i)
      (by simp) (by simp) (by simp) (by simp)
  intro v hv i
  dsimp only
  rw [hπ v hv]
  exact hσ v hv _

end FracDenom.Tree
