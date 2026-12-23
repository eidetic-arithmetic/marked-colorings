/-
The full interval reachable from an existing coloring by
adding an arbitrary number of names.
-/
import FracDenom.VacancyChain
import FracDenom.ChangesSchedule

open Finset SimpleGraph
namespace FracDenom.Distance
open Girth

variable {V : Type} {G : SimpleGraph V} {x y : V} {s n z t e u v : ℕ}

theorem higher (h : pairCount G x y s n z)
    (hd : Far G (2*v) y x) (hk : z+v ≤ s) :
    pairCount G x y s (n+1) (z+v) := by
  obtain ⟨A,i,j,f,rfl,he⟩ := h
  have hu : Vacant f.extend x (2*v+1) none := fun _ _ => f.fresh _
  have hz : f.extend.joint x y = z := f.joint_extend.trans (he ())
  obtain ⟨g,hg⟩ := hu.increase hd (by omega)
  exact ⟨_,inferInstance,inferInstance,g,Fintype.card_option,fun _ => by rw [hg,hz]⟩

theorem lower (h : pairCount G x y s n z)
    (hd : ∀ w : G.Walk y x, 2*u ≤ w.length+1) (hn : 2*s ≤ n) (hk : u ≤ z) :
    pairCount G x y s (n+1) (z-u) := by
  obtain ⟨A,i,j,f,rfl,he⟩ := h
  have hu : Vacant f.extend x (2*u) none := fun _ _ => f.fresh _
  have hz : f.extend.joint x y = z := f.joint_extend.trans (he ())
  obtain ⟨g,hg⟩ := hu.decrease hd (by rw [Fintype.card_option];omega) (f.fresh y) (by omega)
  refine ⟨_,inferInstance,inferInstance,g,Fintype.card_option,fun _ => ?_⟩
  change g.joint x y = z-u
  omega

theorem once (h : pairCount G x y s n z) (hn : 2*s ≤ n)
    (hd : ∀ w : G.Walk y x, 2*u ≤ w.length+1) (hf : Far G (2*v) y x)
    (ht : t ≤ s) (hu : z ≤ t+u) (hv : t ≤ z+v) :
    pairCount G x y s (n+1) t := by
  rcases le_total z t with he|he
  · rw [show t = z+(t-z) by omega]
    exact higher h (fun w => by have := hf w; omega) (by omega)
  rw [show t = z-(z-t) by omega]
  exact lower h (fun w => by have := hd w; omega) hn (by omega)

theorem reach (h : pairCount G x y s n z) (hn : 2*s ≤ n)
    (hd : ∀ w : G.Walk y x, 2*u ≤ w.length+1) (hf : Far G (2*v) y x)
    (ht : t ≤ s) (hu : z ≤ t+u*e) (hv : t ≤ z+v*e) :
    pairCount G x y s (n+e) t := by
  have hz : z ≤ s := h.bounded ()
  induction e generalizing t with
  | zero => simp only [mul_zero] at hu hv; rwa [show t = z by omega,add_zero]
  | succ e ih =>
    rw [Nat.mul_succ] at hu hv
    let m := max (z-u*e) (min t (z+v*e))
    have hm := ih (t := m) (by unfold m; omega) (by unfold m; omega) (by unfold m; omega)
    exact once hm (hn.trans (Nat.le_add_right n e)) hd hf ht (by unfold m; omega) (by unfold m; omega)

theorem move {D : ℕ} (h : pairCount G x y s n z) (hn : 2*s ≤ n)
    (hd : Far G D x y) (ht : t ≤ s)
    (hu : z ≤ t+((D+1)/2)*e) (hv : t ≤ z+(D/2)*e) :
    pairCount G x y s (n+e) t :=
  reach h hn (fun w => by have := hd.symm w; omega) (fun w => by have := hd.symm w; omega)
    ht hu hv

end FracDenom.Distance
