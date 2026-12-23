/-
At a position with no hole, the end of one interval forces
the end of another exactly k steps further on.
-/
import FracDenom.FareyHole
import FracDenom.ProductPath

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings Palettes

variable {p k t : ℕ} [NeZero p] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {f : Fold (circle p k) Ω t} {a j z : ZMod p} {c : Ω → ZMod p}

theorem slide (h : Ratio p k) (a : ZMod p) : Change a (a+k) (arc k a) (arc k (a+1)) := by
  have hf : a+k ∉ arc k a := by
    intro hm
    rw [Rings.mem_val,add_sub_cancel_left,ZMod.val_natCast_of_lt h.lt] at hm
    omega
  have he : a ∉ arc k (a+1) := by
    rintro hm
    obtain ⟨u,hl,hu⟩ := mem_arc.mp hm
    rw [add_assoc,add_comm (1:ZMod p),← Nat.cast_succ] at hu
    have := cast_eq (show u+1 < p by have := h.lt; omega) (NeZero.pos p)
      (show (↑(u+1 : ℕ) : ZMod p) = ↑(0:ℕ) by simpa using add_left_cancel (hu.trans (add_zero a).symm))
    omega
  have hp := h.den
  refine ⟨self_mem hp a,hf,mem_arc.mpr ⟨k-1,by omega,?_⟩,he,?_⟩
  · rw [Nat.cast_sub hp,Nat.cast_one]; abel
  intro z hv hw
  constructor
  · intro hm
    obtain ⟨u,hl,rfl⟩ := mem_arc.mp hm
    have hu : 0 < u := Nat.pos_of_ne_zero (fun e => hv (by simp [e]))
    exact mem_arc.mpr ⟨u-1,by omega,by rw [Nat.cast_sub hu,Nat.cast_one]; abel⟩
  intro hm
  obtain ⟨u,hl,rfl⟩ := mem_arc.mp hm
  rw [add_assoc,add_comm (1:ZMod p),← Nat.cast_succ] at hw ⊢
  exact mem_arc.mpr ⟨_,lt_of_le_of_ne hl (by rintro e; exact hw (by rw [e])),rfl⟩

theorem first_end (h : Ratio p k) (b : Filled f c j) (hn : a+1 ≠ j)
    (hd : f.colors a ≠ f.colors (a+1)) : ∃ o, c o = a := by
  obtain ⟨o,ho,hx⟩ := difference ((f.size _).trans (f.size _).symm) hd
  have he := slide h a
  have hm := mem_bins.mp (b.inside a ho)
  by_contra! hu
  rw [b.equal _ hn] at hx
  exact hx (mem_bins.mpr ((he.keep _ (hu o) (fun e => he.fresh (e ▸ hm))).mp hm))

theorem follow (h : Ratio p k) (b : Filled f c j) (hn : a ≠ j)
    (hz : ∃ o, c o = a) : ∃ o, c o = a+k := by
  obtain ⟨z,hz⟩ := hz
  have he := slide h a
  have hm : z ∈ f.colors a := by rw [b.equal a hn,mem_bins,hz]; exact he.old
  have hd : f.colors (a+1) ≠ f.colors a := by
    intro e
    have := mem_bins.mp (b.inside (a+1) (show z ∈ f.colors (a+1) by rw [e]; exact hm))
    rw [hz] at this
    exact he.lost this
  obtain ⟨o,ho,hx⟩ := difference ((f.size _).trans (f.size _).symm) hd
  rw [b.equal _ hn,mem_bins] at hx
  exact ⟨o,((he.entry _).mp (mem_bins.mp (b.inside _ ho))).resolve_right (fun e => hx e.2)⟩

end FracDenom.Farey
