/-
The determinant bound on local weights gives an actual optimal
fold. In particular a single denominator clears every event fixed
on the optimal face, without a restriction on its support.
-/
import FracDenom.TreeRows
import FracDenom.TwoCost

open Finset SimpleGraph
namespace FracDenom.Tree

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {n t k : ℕ}
    {B : V → Finset V} {rk : V → ℕ} {par : V → V}
    {w : V → Finset V → ℕ} {z : V → Finset V → ℝ}

theorem Loc.scaled (h : Loc G B rk par z) (hw : ∀ v S, (w v S : ℝ) = k*z v S) :
    MatchRows B rk par w ∧
    (∀ v S, w v S ≠ 0 → S ⊆ B v ∧ G.IsIndepSet (S : Set V)) ∧
    ∀ v, k ≤ ∑ S ∈ univ.filter (fun S => v ∈ S), w v S := by
  have scale (v) (D : Finset (Finset V)) : (↑(∑ S ∈ D, w v S) : ℝ) = k*∑ S ∈ D, z v S := by
    simp only [Nat.cast_sum,hw,Finset.mul_sum]
  refine ⟨?_,fun v S e => h.supp v S (fun g => e (by
    have hh := hw v S
    rwa [g,mul_zero,Nat.cast_eq_zero] at hh)),?_⟩
  · intro v hv U
    by_cases e : U ⊆ X B v
    · apply Nat.cast_injective (R := ℝ)
      rw [scale,scale,h.con v hv U e]
    have ht : univ.filter (fun S : Finset V => S ∩ X B v = U) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ hs => e (by rw [← (mem_filter.mp hs).2]
                                                        exact inter_subset_right))
    rw [ht,sum_empty,sum_empty]
  intro v
  have hh := mul_le_mul_of_nonneg_left (h.cov v) (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_one,← scale] at hh
  exact_mod_cast hh

theorem MatchRows.fold (h : MatchRows B rk par w) (hE : Elim G t univ B rk)
    (hp : ∀ v, rk v ≠ 0 → rk (par v) < rk v ∧ X B v ⊆ B (par v))
    (hs : ∀ v S, w v S ≠ 0 → S ⊆ B v ∧ G.IsIndepSet (S : Set V))
    (ht : ∀ v, ∑ S, w v S = n)
    (hc : ∀ v, k ≤ ∑ S ∈ univ.filter (fun S => v ∈ S), w v S) : HasFold G k n := by
  obtain ⟨J,hJ,he⟩ := h.realize hE hp hs ht
  let C (v : V) := univ.filter fun i => v ∈ J i
  have h₁ (v) : k ≤ (C v).card := by
    have hh := hc v
    rw [← he v (fun S => v ∈ S)] at hh
    simpa [C,hE.mem v (mem_univ _)] using hh
  have h₂ : ∀ ⦃x y⦄, G.Adj x y → Disjoint (C x) (C y) :=
    fun _ _ g => disjoint_left.mpr fun i hx hy =>
      hJ i (mem_filter.mp hx).2 (mem_filter.mp hy).2 g.ne g
  obtain ⟨F,_⟩ := Fold.trim C h₁ h₂
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨F⟩⟩

theorem tight_fold [Nonempty V] (h : TreewidthLE G t) :
    ∃ k, 0 < k ∧ k^2 ≤ (2 ^ (2 ^ t)) ^ (2 * (Fintype.card V - 1)) *
      (2 ^ t + 1) ^ Fintype.card V ∧ TightFold G k := by
  obtain ⟨n,k,hk,hb,hc,B,rk,par,r,z,w,hE,hr,hp,hz,hw,hn⟩ := cleared_tables h
  obtain ⟨hm,hs,ht⟩ := hz.scaled hw
  have hi : Function.Injective rk := fun u v => hE.inj u (mem_univ _) v (mem_univ _)
  have eq (v) : ∑ S, w v S = n := (hm.total (fun v e => (hp v e).1) hr hi v).trans hn
  exact ⟨k,hk,hb,n,hm.fold hE hp hs eq ht,(eq_div_iff (by positivity)).mp hc |>.symm⟩

theorem common [Nonempty V] (h : TreewidthLE G t) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ Real.exp (treewidthConstantSharp t * Fintype.card V) ∧
      TightFold G k ∧
      ∀ (E : Finset (Finset V)) (p q : ℕ), 0 < q → Nat.Coprime p q →
        Two.ConstantEvent G E p q → q ∣ k := by
  obtain ⟨k,hk,hb,ht⟩ := tight_fold h
  exact ⟨k,hk,le_exp_of_sq_sharp hb,ht,fun _ _ _ hq hc he => he.dvd hq hc hk ht⟩

theorem overlap (h : TreewidthLE G t) {p q : ℕ} (hq : 0 < q) (hc : Nat.Coprime p q)
    {i j : V} (he : ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
      eventMass f.w {i} {j} = (p:ℝ)/q) :
    Real.log q ≤ treewidthConstantSharp t * Fintype.card V := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨k,hk,hb,_,hd⟩ := common h
  have hv := Nat.le_of_dvd hk (hd (univ.filter (MeetsBoth {i} {j})) p q hq hc he)
  exact (Real.log_le_iff_le_exp (by positivity)).mpr ((by exact_mod_cast hv : (q:ℝ) ≤ k).trans hb)

end FracDenom.Tree
