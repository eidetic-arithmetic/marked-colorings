/-
One test at an arbitrary, possibly inexact, large fold forces
all fractional joint distributions with exact coverage. Missing
even one direction costs linearly many names in the long run.
-/
import FracDenom.DescentCount

open Finset SimpleGraph
namespace FracDenom.Descent
open Tables Rings

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {p k s n H t r e : ℕ} {G : SimpleGraph V} {a : I → V} {z : Word I → ℕ}

theorem FreeAt.rescue (hv : Valid p k (t,z))
    (hf : FreeAt G a (r*(k*t)) (r*(p*t)+e)) (hr : e*limit a < r) :
    ∃ q, 0 < q ∧ q ≤ limit a ∧ q • (t,z) ∈ spectrum p k G a := by
  let u := histogram z r e
  have hu : ∑ b, u b = r*(p*t)+e := total_histogram hv.total
  let y := Sample.pack (r*(k*t)) (k*e) u
  have hy : Sample.Good p k (fun _ => True) y := by
    refine ⟨?_,?_,fun _ _ => trivial⟩
    · change p*(r*(k*t)) + k*e = k*(∑ b, u b)
      rw [hu]; ring
    intro i
    change ∑ b ∈ univ.filter (fun b : Word I => b i), u b = r*(k*t)
    have hi : ∑ b ∈ univ.filter (fun b : Word I => b i), z b = k*t := hv.count i
    simp [u,histogram,sum_add_distrib,← mul_sum,hi,blank]
  obtain ⟨X,hx,hd⟩ := Sample.lists hy
  have hn : Fintype.card (Fin (Sample.width y)) = r*(p*t)+e := (Fintype.card_fin _).trans hu
  have he : Plan G a (fun _ => k*t) z r e :=
    (assignment hv.total hn X hd).mpr (hf.named hn X hx)
  obtain ⟨q,hq,hb,hp⟩ := he.rescue hr
  exact ⟨q,hq,hb,(plan_line hv.total).mp hp⟩

theorem FreeAt.small (h : Ratio p k) (hf : FreeAt G a s n) (hn : p*s ≤ k*n)
    (hb : threshold p k (limit a) H (k*n-p*s) ≤ s)
    (hv : Valid p k (t,z)) (ht : 0 < t) (hm : t ≤ H) :
    ∃ q, 0 < q ∧ q ≤ limit a ∧ q • (t,z) ∈ spectrum p k G a := by
  obtain ⟨q,e,r,hs,he,hq⟩ := affordable h hn hb ht hm
  rw [hs,he] at hf
  exact FreeAt.rescue hv (hf.lower ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.lt.le)).trans
    (Nat.le_add_right ..))) hq

theorem FreeAt.full (h : Ratio p k) (hf : FreeAt G a s n) (hn : p*s ≤ k*n)
    (hb : threshold p k (limit a) (height (Fintype.card I)) (k*n-p*s) ≤ s) :
    exactSet G a p k = margins p k I := by
  refine Set.Subset.antisymm exact_margins ?_
  rw [margins_exact]
  apply convex_test h.den exact_convex
  intro z hz ht hm
  obtain ⟨q,hq,_,he⟩ := hf.small h hn hb ((unrestricted z).mp hz) ht hm
  rw [← norm_mul k z hq]
  exact normalize_seen h.den he (Nat.mul_pos hq ht)

theorem FreeAt.all (h : Ratio p k) (hf : FreeAt G a s n) (hn : p*s ≤ k*n)
    (hb : threshold p k (limit a) (height (Fintype.card I)) (k*n-p*s) ≤ s)
    {x : Record I} (hv : Valid p k x) (ht : 0 < x.1) :
    ∃ q, 0 < q ∧ q ≤ limit a ∧ q • x ∈ spectrum p k G a := by
  apply recover h.den hv ht
  rw [hf.full h hn hb,margins_exact]
  exact normalize_seen h.den ((unrestricted x).mpr hv) ht

end FracDenom.Descent
