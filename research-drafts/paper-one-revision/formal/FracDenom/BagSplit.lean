/-
No coordinates of the bag histograms are discarded when an
integer solution is split. The two recovered covers may use
entirely new independent sets.
-/
import FracDenom.TreePieces
import FracDenom.TableEnds

open Finset SimpleGraph
namespace FracDenom.Tree
open LPBasis Excess

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t k : ℕ}
    {B : V → Finset V} {rk : V → ℕ} {par : V → V} {r : V}
    {z : Col G B → ℕ} {f : FracColoring G}

def Stores (B : V → Finset V) (k : ℕ) (f : FracColoring G) (z : Col G B → ℕ) :=
  ∀ v S, (k:ℝ)*restrict B f v S = ext (fun i => (z i : ℝ)) v S

theorem Plan.save (p : Plan G t B rk par r) (hc : Clears k f.w) :
    ∃ z, Point (mat G B rk par) rhs k z ∧ Stores B k f z := by
  have h := loc_restrict (fun v => p.elim.mem v (mem_univ _)) (fun v e => (p.next v e).2) f
  have a := feas_of_loc h
  choose z hz using clear_plan h hc
  refine ⟨z,?_,?_⟩
  · intro i
    simp only [← hz,mul_left_comm ((mat G B rk par i _ : ℤ):ℝ) (k : ℝ),← Finset.mul_sum,a.2 i]
  intro v S
  conv_lhs => rw [← ext_sol h]
  unfold ext
  split
  · exact hz _
  rw [mul_zero]

theorem Plan.unpack (p : Plan G t B rk par r) (hk : 0 < k)
    (h : Point (mat G B rk par) rhs k z) :
    ∃ f : FracColoring G, Clears k f.w ∧ Stores B k f z := by
  let y (i) := (z i:ℝ)/k
  have hf : Feas (mat G B rk par) rhs y := by
    refine ⟨fun i => div_nonneg (by positivity) (by positivity),fun i => ?_⟩
    simp only [y,← mul_div_assoc,← Finset.sum_div,h i]
    field_simp
  have hc : Clears k y := fun i => ⟨z i,mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨f,e,a,_⟩ := p.recover hf hk hc
  refine ⟨f,a,fun v S => ?_⟩
  rw [e]
  unfold ext
  split
  · exact mul_div_cancel₀ _ (by positivity)
  rw [mul_zero]

def BagSum (B : V → Finset V) (k i j : ℕ) (f g h : FracColoring G) :=
  ∀ v S, (k:ℝ)*restrict B f v S = i*restrict B g v S + j*restrict B h v S

theorem Plan.peel (p : Plan G t B rk par r) (hc : Clears k f.w)
    (hl : size t (Fintype.card V) < k) :
    ∃ (i j : ℕ) (g h : FracColoring G), 0 < i ∧ i ≤ height t (Fintype.card V) ∧
      0 < j ∧ k = i+j ∧ Clears i g.w ∧ Clears j h.w ∧ BagSum B k i j f g h := by
  obtain ⟨z,a,u⟩ := p.save hc
  obtain ⟨i,w,hi,ib,ik,hz,a,b⟩ := p.split a hl
  obtain ⟨g,hg,v⟩ := p.unpack hi a
  obtain ⟨h,hh,s⟩ := p.unpack (Nat.sub_pos_of_lt ik) b
  refine ⟨i,k-i,g,h,hi,ib,by omega,by omega,hg,hh,fun x S => ?_⟩
  rw [u,v,s]
  unfold ext
  split
  · simp only [Pi.sub_apply,Nat.cast_sub (hz _)]
    ring
  simp

end FracDenom.Tree
