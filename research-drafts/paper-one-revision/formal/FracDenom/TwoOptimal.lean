/-
The smallest connected realization of every two-mark spectrum.
Its size is a shortest odd cycle plus the width of the interval
of overlaps on the first tight fold.
-/
import FracDenom.TwoTail

open Finset
open SimpleGraph hiding cycleGraph
open scoped Fin.NatCast
namespace FracDenom.Two

open FracDenom.CliqueSumOuterplanar (cycleGraph oddCycle_chi_f)

variable {V : Type} {G : SimpleGraph V} {i j : V} {n r l u : ℕ}

theorem cycle_first (hr : 0 < r) : First (cycleGraph (2*r+1)) r := by
  let G := cycleGraph (2*r+1)
  have hw : TreewidthLE G 2 := (fan (by omega : 1 < 2*r+1) 0).width.mono le_sup_left
  have hχ : fracChromaticNumber G = (2*r+1:ℝ)/r := by simpa [G] using oddCycle_chi_f r hr
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  rcases alternatives G with h|⟨m,hm⟩
  · have he := even_value h hw (step_cycle (by omega) 0)
    rw [hχ,div_eq_iff hp.ne'] at he
    linarith
  · have he := (hm.value hw).symm.trans hχ
    have hp' : 0 < (m:ℝ) := by exact_mod_cast hm.pos
    rw [div_eq_div_iff hp'.ne' hp.ne'] at he
    have hh : (m:ℝ) = r := by linarith
    obtain rfl : m = r := by exact_mod_cast hh
    exact hm

theorem cycle_connected [NeZero n] (hn : 1 < n) : (cycleGraph n).Connected := by
  have h (x : Fin n) : (cycleGraph n).Reachable 0 x := by
    obtain ⟨p,_⟩ := advance (G := cycleGraph n) id (step_cycle hn) 0 x.val
    simpa using (show (cycleGraph n).Reachable 0 (0+(x.val:Fin n)) from ⟨p⟩)
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

theorem cycle_small [NeZero n] (i j : Fin n) : Small (cycleGraph n) i j := by
  have h (x : Fin n) : ((cycleGraph n).neighborSet x).ncard ≤ 2 := by
    have hs : (cycleGraph n).neighborSet x ⊆ {x+1,x-1} := by
      intro y hy
      rcases (show (cycleGraph n).Adj x y from hy).2 with h|h
      · exact .inl h
      · exact .inr (eq_sub_iff_add_eq.mpr h.symm)
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le _ _).trans (by simp))
  exact ⟨fun x => (h x).trans (by decide),h i,h j⟩

structure Model (G : SimpleGraph V) (i j : V) (r l u : ℕ) : Prop where
  first : First G r
  ends : Ends G i j r l u
  connected : G.Connected
  narrow : TreewidthLE (G ⊔ edge i j) 2
  small : Small G i j

theorem Model.spectrum (h : Model G i j r l u) : Spectrum G i j r l u :=
  h.ends.spectrum h.first h.narrow

theorem Model.move [Fintype V] (h : Model G i j r l u) (hu : u < r) :
    Model (leaf G i) none (some j) r (r-u-1) (r-l) := by
  have he : i ≠ j := by
    rintro rfl
    obtain ⟨Ω,t,d,c,_,he⟩ := h.ends.high
    have hh : c.joint i i = u := he ()
    have := ((c.joint_full (a := i)).mpr rfl).symm.trans hh
    omega
  exact ⟨h.first.move h.ends hu,h.ends.move hu,leaf_connected h.connected i,
    leaf_width h.narrow,h.small.leaf he⟩

theorem cycle_model (hr : 0 < r) (hl : l ≤ r) :
    ∃ j, Model (cycleGraph (2*r+1)) 0 j r l l := by
  obtain ⟨j,hw,he⟩ := upper hr hl
  have hf := cycle_first hr
  have hv := hw.width.mono (show cycleGraph (2*r+1) ≤ _ from le_sup_left)
  have hu := hf.unique hv he
  obtain ⟨z,hz⟩ := hf.realizes hv 0 j
  obtain rfl := hu z hz
  exact ⟨j,hf,⟨hz,hz,fun w h => ⟨(hu w h).ge,(hu w h).le⟩⟩,cycle_connected (by omega),
    hw.width,cycle_small _ _⟩

theorem model (hr : 0 < r) (hl : l ≤ u) (hu : u ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (i j : V),
      Fintype.card V = 2*r+1+(u-l) ∧ Model G i j r l u := by
  generalize he : u-l = d
  induction d generalizing l u with
  | zero =>
    obtain rfl : l = u := by omega
    obtain ⟨j,hj⟩ := cycle_model hr hu
    exact ⟨_,inferInstance,_,0,j,by simp,hj⟩
  | succ d ih =>
    obtain ⟨W,t,H,x,y,hw,h⟩ :=
      ih (l := r-u) (u := r-l-1) (by omega) (by omega) (by omega)
    have hm := h.move (by omega)
    rw [show r-(r-l-1)-1 = l by omega,show r-(r-u) = u by omega] at hm
    exact ⟨_,inferInstance,_,none,some y,by rw [Fintype.card_option,hw]; omega,hm⟩

theorem sharp (hr : 0 < r) (hl : l ≤ u) (hu : u ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (i j : V),
      Fintype.card V = 2*r+1+(u-l) ∧ G.Connected ∧
      TreewidthLE (G ⊔ edge i j) 2 ∧ DegLE (G ⊔ edge i j) 3 ∧
      First G r ∧ Spectrum G i j r l u := by
  obtain ⟨W,t,H,x,y,hw,h⟩ := model hr hl hu
  exact ⟨W,t,H,x,y,hw,h.connected,h.narrow,h.small.join,h.first,h.spectrum⟩

end FracDenom.Two
