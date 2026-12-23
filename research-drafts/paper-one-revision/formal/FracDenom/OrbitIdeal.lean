/-
Read one letter on the circular factor. Rotation gives a winding test.
-/
import FracDenom.OrbitUniform
import FracDenom.OrbitDetect

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}
variable {S T U : Finset (Color p)}
variable {R : Site p → Finset (Color p)} {r : ℕ}


def windows (x : Color p) := univ.filter fun y => x ∈ arc p.m y

theorem window : y ∈ windows x ↔ x ∈ arc p.m y := by simp [windows]

theorem determine (v : ∀ z : Color p, y ∈ arc p.m z → x ∈ arc p.m z) : y = x := by
  have hm := p.right.den
  have hs := p.right.room
  obtain ⟨a,ha,hv⟩ := mem_arc.mp (v y (self_mem hm y))
  obtain ⟨b,hb,hu⟩ := mem_arc.mp
    (v (y-↑(p.m-1)) (mem_arc.mpr ⟨p.m-1,by omega,sub_add_cancel ..⟩))
  have he : (↑(p.m-1+a):Color p) = b := by
    rw [Nat.cast_add]
    linear_combination hv - hu
  have := Rings.cast_eq (by omega) (by omega) he
  simpa [show a = 0 by omega] using hv

theorem star_rows (x : Color p) : Rows (fun _ : Site p => windows x) := by
  have hc (x : Color p) : Cross (fun _ : Site p => windows x) :=
    fun _ _ _ _ hi _ hj e => Finset.disjoint_left.mp (Rings.disjoint_of_adj e)
      (window.mp hi) (window.mp hj)
  refine ⟨hc x,fun L hL => ?_⟩
  let f (y : Color p) := (hits (fun _ => windows y) L).card
  have ht : ∑ y, f y = p.q*p.m := by
    simp only [f,hits,card_filter,window]
    rw [sum_comm]
    simp_rw [← card_filter,filter_mem_eq_inter,univ_inter,arc_card p.right.lt.le]
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  have hv (y : Color p) : f y ≤ p.h := by
    apply Clear.bound _ p.left.den
    intro i j e hi hj
    exact hc y e _ (sees.mp hi) _ (sees.mp hj) (hL e)
  have he : ∑ y, (p.h-f y) = 1 := by
    rw [sum_tsub_distrib _ (fun y _ => hv y),sum_const,card_univ,ZMod.card,
      smul_eq_mul,ht,mul_comm p.n,p.gap]; omega
  have := single_le_sum (f := fun y => p.h-f y) (fun y _ => Nat.zero_le _) (mem_univ x)
  change p.h ≤ f x + 1
  omega

theorem fixed_loop {S : Finset (Color p)} (h : Rows (fun _ : Site p => S)) :
    ∃ r, wind (read ∘ race (fun _ => S) r) (p.q*p.n) ≠ 0 := by
  let F (t : Unit → ℕ) := hits (fun _ => S) (pivot p (t ()))
  let N (_ : Unit) := p.n
  have he : ArrayWalk F := by
    refine ⟨fun _ => h.rich (pivot_maps _ _),fun t _ => ⟨focus p (t ()),?_⟩⟩
    intro i hi
    simp only [F,sees,Pi.add_apply,along,ite_true]
    rw [solo _ _ hi]
  have hs (t : Unit → ℕ) (i : Site p) : i ∈ F (t+N) ↔ i+1 ∈ F t := by
    simp only [F,N,sees,Pi.add_apply,rotation]
  obtain ⟨⟨⟩,t,ht⟩ := he.detect hs
  refine ⟨t (),?_⟩
  simpa only [Function.comp_def,F,race,Pi.add_apply,along,ite_true,N] using ht

end FracDenom.Orbit
