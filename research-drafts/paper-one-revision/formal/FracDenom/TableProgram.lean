/-
All bag totals agree. On the optimal face, reducing entries
coordinatewise cannot change any of them or any coverage surplus.
-/
import FracDenom.TableBasis

open SimpleGraph Finset
namespace FracDenom.Tree
open LPBasis

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {t : ℕ} {B : V → Finset V} {rk : V → ℕ} {par : V → V} {r : V}

structure Plan (G : SimpleGraph V) (t : ℕ) (B : V → Finset V) (rk : V → ℕ)
    (par : V → V) (r : V) : Prop where
  elim : Elim G t univ B rk
  root : rk r = 0
  next : ∀ v, rk v ≠ 0 → rk (par v) < rk v ∧ X B v ⊆ B (par v)

theorem plan [Nonempty V] (h : TreewidthLE H t) : ∃ B rk par r, Plan H t B rk par r := by
  obtain ⟨B,rk,hE⟩ := exists_elim h
  obtain ⟨r,_,hrmin⟩ := (univ : Finset V).exists_min_image rk univ_nonempty
  have hr : rk r = 0 := by
    rcases hE.par r (mem_univ _) with h0|⟨p,_,hp,_⟩
    · exact h0
    have := hrmin p (mem_univ _); omega
  have hp : ∀ v, ∃ p, rk v ≠ 0 → rk p < rk v ∧ X B v ⊆ B p := by
    intro v
    rcases hE.par v (mem_univ _) with h0|⟨p,_,h₁,h₂⟩
    · exact ⟨v,fun h => absurd h0 h⟩
    exact ⟨p,fun _ => ⟨h₁,h₂⟩⟩
  choose par hpar using hp
  exact ⟨B,rk,par,r,hE,hr,hpar⟩

theorem Plan.mono (p : Plan H t B rk par r) (h : G ≤ H) : Plan G t B rk par r :=
  ⟨{ p.elim with adj := fun i hi j hj e => p.elim.adj i hi j hj (h e) },p.root,p.next⟩

theorem Plan.total (p : Plan G t B rk par r) {z} (h : Loc G B rk par z) (v) :
    ∑ S, z v S = ∑ S, z r S := by
  obtain ⟨Ω,i,f,σ,_,_,hm,ht⟩ := glue p.elim h p.next p.root (univ : Finset V).card
  rw [← ht,sum_congr rfl (fun S _ => (hm v (p.elim.rk_lt v (mem_univ _)) S).symm)]
  exact sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun o => σ o ∩ B v)
    (fun _ _ => mem_univ _) f

theorem Plan.antichain (p : Plan G t B rk par r) :
    Antichain (mat G B rk par) rhs (cost G B r) := by
  intro x y hx hy hle
  have hw := le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
  rw [obj_eq,obj_eq] at hw
  have hz (v S) : ext y v S ≤ ext x v S := by
    unfold ext
    split
    · exact hle _
    exact le_rfl
  have he (v) : ext y v = ext x v := by
    have a := (p.total (loc_of_feas hy.1) v).trans
      (hw.trans (p.total (loc_of_feas hx.1) v).symm)
    exact funext fun S => (sum_eq_sum_iff_of_le
      (s := univ) (fun S _ => hz v S)).mp a S (mem_univ _)
  ext c
  cases c with
  | inl c =>
    obtain ⟨⟨v,S⟩,h⟩ := c
    have hh := congrFun (he v) S
    rw [ext,dite_eq_left h,ext,dite_eq_left h] at hh
    exact hh.symm
  | inr v =>
    have e := (hy.1.2 (.inr v)).trans (hx.1.2 (.inr v)).symm
    rw [row_cov,row_cov,he v] at e
    exact (sub_right_inj.mp e).symm

theorem Plan.opt (p : Plan G t B rk par r) (f : FracColoring G)
    (hf : f.weight = fracChromaticNumber G) :
    Opt (mat G B rk par) rhs (cost G B r) (sol (restrict B f)) ∧
    obj (cost G B r) (sol (restrict B f)) = fracChromaticNumber G := by
  have hl : Loc G B rk par (restrict B f) :=
    loc_restrict (fun v => p.elim.mem v (mem_univ _)) (fun v hv => (p.next v hv).2) f
  have h : obj (cost G B r) (sol (restrict B f)) = fracChromaticNumber G := by
    rw [obj_eq,ext_sol hl,restrict_total,hf]
  refine ⟨⟨feas_of_loc hl,fun y hy => ?_⟩,h⟩
  obtain ⟨g,hg⟩ := exists_coloring p.elim (loc_of_feas hy) p.next p.root
  rw [h,obj_eq,← hg]
  exact fracChromaticNumber_le g

end FracDenom.Tree
