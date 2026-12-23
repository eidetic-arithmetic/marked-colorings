/-
Every sufficiently large order, with exact coverage at every vertex.
The starting graph uses m fibers. Each spacer adds p*n-1 vertices.
-/
import FracDenom.GirthChain
import FracDenom.RationalRise

open SimpleGraph
namespace FracDenom.Girth
open Rings

variable {p k u v g L m n N : ℕ}

theorem split_size (hp : 0 < p) (hn : 0 < n) (hN : 2*(p*n)*n ≤ N) :
    ∃ m t : ℕ, N = m*n+t*(p*n-1) ∧ N ≤ 2*m*n ∧ t ≤ n := by
  let t := n - N%n
  have ht : t ≤ n := Nat.sub_le ..
  have he : N+t = (N/n+1)*n := by
    rw [Nat.succ_mul,mul_comm (N/n) n]
    have := Nat.mod_add_div N n
    have := Nat.mod_lt N hn
    unfold t
    omega
  have h₂ : 2*(t*p) ≤ N/n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    rw [mul_comm t p]
    exact le_trans (by gcongr) hN
  let m := N/n+1-t*p
  have ha : m + t*p = N/n+1 := Nat.sub_add_cancel (by omega)
  have hb : m*n + t*(p*n) = N+t := by
    rw [← mul_assoc t p n,← add_mul,ha,he]
  refine ⟨m,t,?_,?_,ht⟩
  · rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right t (Nat.mul_pos hp hn)
    omega
  · have := Nat.mul_le_mul_right n (show t*p ≤ m by omega)
    rw [mul_assoc] at this
    rw [mul_assoc,two_mul]
    omega

variable (h : Ratio p k)
include h

theorem build {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (e : Realization p k u v L G x y) (hv : 0 < v) (g : ℕ) :
    Built p k u v L g (allowance p) (Fintype.card V*layers p g) := by
  let : Nontrivial V := ⟨x,y,e.distinct⟩
  obtain ⟨H,hl,hd,hw,_⟩ := host (width_two h) e.degree g (h := 1) one_pos
  obtain ⟨C⟩ := color e.degree (show 30*p < width p from Nat.lt_succ_self _)
  have hn := layers_pos p g
  let i : Fin (layers p g) := ⟨0,hn⟩
  obtain ⟨j,hj⟩ := distant hd (copies_far (width_pos p) _ g) (x,i) y
  have hfar : Far H g (x,i) (y,j) := fun w => (Nat.le_succ _).trans (hj w)
  refine ⟨_,inferInstance,inferInstance,H,(x,i),(y,j),(x,i),?_,
    hl.band (width_pos p) hn C h.den hv e.toBand i j,hl.connected (width_pos p) hn e.connected,
    ?_,?_,DegLE.of_le (show allowance p ≤ 2*allowance p by omega) hd,hd _,hfar.add hw⟩
  · simp [Point,layers]
  · exact fun he => e.distinct (congrArg Prod.fst he)
  · exact fun he => e.apart (hl.projects he)

theorem fill (hv : 0 < v) (hu : u ≤ v) (hr : u.Coprime v) (hl : 0 < L)
    (hM : budget p k v L + p ≤ (m:ℝ)) (g t : ℕ) :
    Built p k u v L g (allowance p) (m*layers p g + t*(p*layers p g - 1)) := by
  obtain ⟨V,i,j,G,x,y,hv',e⟩ := interval_order h hv hu hr hl hM
  obtain ⟨W,l,r,H,a,b,hw,f⟩ := spacer h g
  simpa only [hv',hw] using (build h e hv g).chain f t

theorem interval_at_girth (hv : 0 < v) (hu : u ≤ v) (hr : u.Coprime v) (hl : 0 < L)
    (hN : 2*(p*layers p g)*layers p g ≤ N)
    (hc : 2*(budget p k v L + p)*layers p g ≤ (N:ℝ)) :
    Built p k u v L g (allowance p) N := by
  obtain ⟨m,t,he,hb,_⟩ := split_size (h.den.trans h.lt) (layers_pos p g) hN
  rw [he]
  apply fill h hv hu hr hl
  have h₁ : (N:ℝ) ≤ 2*m*layers p g := by exact_mod_cast hb
  have hn : 0 < (layers p g:ℝ) := by exact_mod_cast layers_pos p g
  exact le_of_mul_le_mul_right (a := (layers p g:ℝ)) (by linarith) hn

end FracDenom.Girth
