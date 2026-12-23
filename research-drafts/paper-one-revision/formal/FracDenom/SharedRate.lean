/-
An additive two-parameter bound, and a superexponential horizon
at every sufficiently large total order. The degree is independent
of girth, order, and number of marks.
-/
import FracDenom.SharedAssembly

open SimpleGraph Finset
namespace FracDenom.Shared
open Rings Girth

variable {V : Type} [Fintype V] [DecidableEq V] {p k N : ℕ}

def threshold (p k g : ℕ) :=
  4 + 2*(p*layers p (g+1))*layers p (g+1) + 2*Girth.threshold p k*layers p (g+1)

theorem rate (h : Ratio p k) (A : Gate V p k) (M : Type) [Fintype M] [Nonempty M]
    (g : ℕ) (hN : 2*(fixed p g (Fintype.card M) (Fintype.card V-2) + threshold p k g) ≤ N) :
    ∃ L : ℕ, 0 < L ∧ (N:ℝ)*Real.log N / (1920000000000*(p:ℝ)*k*layers p (g+1)) ≤ Real.log L ∧
      HasProgram p k g L (degree p) N M := by
  let s := fixed p g (Fintype.card M) (Fintype.card V-2)
  let m := N+2-s
  change 2*(s+_) ≤ N at hN
  unfold threshold at hN
  have ht : 2*(p*layers p (g+1))*layers p (g+1) ≤ m := by unfold m; omega
  have hu : 2*Girth.threshold p k*layers p (g+1) ≤ m := by unfold m; omega
  obtain ⟨L,hl,hL,he⟩ := high_girth h ht hu
  obtain ⟨W,i,j,H,x,y,hw,hc,hx,_,hd,hg,e,_⟩ := he 1 1 one_pos le_rfl (by decide) hl
  refine ⟨L,hl,?_,?_⟩
  · have hr := (resized (m := m) (n := 1) (N := N)
      (by unfold m; omega) one_pos (by norm_num; omega)).2
    have hk := h.den
    have hp := hk.trans h.lt
    have hn := layers_pos p (g+1)
    have h₁ := (div_le_iff₀ (by positivity)).mp hL
    rw [div_le_iff₀ (by positivity)]
    push_cast at hr
    exact hr.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 4*1)).trans_eq (by ring))
  have hm : s + (Fintype.card W-2) = N := by rw [hw]; unfold m; omega
  exact hm ▸ attach h A M hl e hc (hg.trans (egirth_anti le_sup_left))
    (DegLE.mono le_sup_left hd) hx

theorem host (h : Ratio p k) :
    ∃ r, ∀ (g : ℕ) (M : Type) [Fintype M] [Nonempty M],
      (∀ L, 0 < L → ∃ N, HasProgram p k g L (degree p) N M ∧
        (N:ℝ) ≤ fixed p g (Fintype.card M) r + budget p k 1 L * layers p (g+1)) ∧
      ∀ N, 2*(fixed p g (Fintype.card M) r + threshold p k g) ≤ N →
        ∃ L : ℕ, 0 < L ∧ (N:ℝ)*Real.log N / (1920000000000*(p:ℝ)*k*layers p (g+1)) ≤ Real.log L ∧
        HasProgram p k g L (degree p) N M := by
  obtain ⟨V,i,j,⟨A⟩⟩ := gate h
  exact ⟨Fintype.card V - 2,fun g M _ _ =>
    ⟨fun _ hl => add_budget h A M g hl,fun _ hN => rate h A M g hN⟩⟩

end FracDenom.Shared
