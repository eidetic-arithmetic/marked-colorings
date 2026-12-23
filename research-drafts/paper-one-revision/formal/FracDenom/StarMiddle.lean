/-
A single name cannot occur at the middle position alone.
If both steps change the list, the middle is the hole.
-/
import FracDenom.StarRead
import FracDenom.WindowsSum

open Finset SimpleGraph
namespace FracDenom.Stars
open Palettes Rings

variable {p k n t m s : ℕ} {Ω V : Type}

structure Pair (p k n t : ℕ) : Prop where
  large : Ratio p k
  small : Ratio n t
  gap : n*k = p*t+1
  depth : 2 ≤ k
  space : 2*k+2 ≤ p
  length : 2*n < p

variable [NeZero p] {f : Fold (circle p k) Ω t}

theorem middle_hole [Fintype Ω] [DecidableEq Ω] (d : Pair p k n t)
    {c : Ω → ZMod p} {j : ZMod p} (b : Farey.Filled f c j)
    (hc : Fintype.card Ω = n) (h : f.colors 0 ≠ f.colors 1) (g : f.colors 1 ≠ f.colors 2) :
    j = 1 := by
  have hp := d.length
  obtain ⟨i,hi,he⟩ := Farey.pulse (a := 0) d.large b d.gap (by omega) hc (by simpa using h)
  obtain ⟨l,hl,he'⟩ := Farey.pulse (a := 1) d.large b d.gap (by omega) hc (by norm_num; exact g)
  rw [zero_mul,zero_add] at he
  rw [one_mul,← Nat.cast_add] at he'
  have hw := cast_eq (by omega) (by omega) (he.symm.trans he')
  have hn := Farey.inverse d.gap
  have hh := congrArg (fun z : ZMod p => z*k) he
  rw [show i = n by omega,mul_assoc,mul_comm (n:ZMod p),hn,mul_one] at hh
  exact hh

theorem adjacent [Fintype Ω] [DecidableEq Ω] (d : Pair p k n t)
    (hc : Fintype.card Ω = n) (f : Fold (circle p k) Ω t) (o : Ω) (h : o ∈ f.colors 1) :
    o ∈ f.colors 0 ∨ o ∈ f.colors 2 := by
  obtain ⟨c,j,b⟩ := Farey.fill d.large f (by rw [hc,d.gap]) d.space
  by_contra! h'
  obtain rfl := middle_hole d b hc (fun e => h'.1 (by rwa [e])) (fun e => h'.2 (by rwa [← e]))
  have hp := d.large.three
  have h₀ : (0:ZMod p) ≠ 1 := fun e => by
    have := cast_eq (show 0 < p by omega) (show 1 < p by omega) (by simpa using e)
    omega
  have h₂ : (2:ZMod p) ≠ 1 := fun e => by
    have := cast_eq (show 2 < p by omega) (show 1 < p by omega) (by simpa using e)
    omega
  have hu := mem_bins.mp (b.inside _ h)
  by_cases he : c o = 1
  · apply h'.1
    rw [b.equal _ h₀,mem_bins,he]
    exact mem_arc.mpr ⟨1,by have := d.depth; omega,by simp⟩
  apply h'.2
  rw [b.equal _ h₂,mem_bins,show (2:ZMod p) = 1+1 by norm_num]
  exact ((Farey.slide d.large 1).entry _).mpr (Or.inr ⟨he,hu⟩)

end FracDenom.Stars
