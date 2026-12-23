/-
The two-edge side leaves exactly w minus five letters of degree two.
-/
import FracDenom.TriplesMiddle

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


variable {w : V}

theorem Fork.inner (p : Fork W A x y U z a b) (h : w ∈ U) :
    Triples.freq A w = if w = z then W.card else
      if w ∈ ({a,b} : Finset V) then 4 else 2 := by
  rw [p.freq h,p.eq,p.other,freq_two p.lr,freq_insert p.miss,star_freq p.center h]
  have := p.count
  have := p.many
  have := p.lr
  have := p.zl
  have := p.zr
  simp only [mem_insert,mem_singleton]
  split_ifs <;> first | omega | grind

theorem Fork.middle (p : Fork W A x y U z a b) : Middle W A := by
  have := p.many
  have := p.count
  have d := three p.center p.l p.r p.zl p.zr p.lr
  refine ⟨by rw [p.total,p.card,p.total_side]; omega,p.cost,
    U \ {z,a,b},fun _ h => (p.mem.mp (mem_sdiff.mp h).1).1,
    by rw [card_sdiff_of_subset (down d),size d]; omega,?_,?_⟩
  · intro w hw
    obtain ⟨h,k⟩ := mem_sdiff.mp hw
    rw [p.inner h]
    simp only [mem_insert,not_or] at k
    simp [k.1,k.2]
  intro w hw l
  by_cases h : w = x
  · subst w; rw [p.subtotal,p.card]; omega
  by_cases g : w = y
  · subst w; rw [p.swap.subtotal,p.total_side]; omega
  have r := p.mem.mpr ⟨hw,h,g⟩
  have j : w = z ∨ w ∈ ({a,b} : Finset V) :=
    mem_insert.mp (Classical.byContradiction fun n => l (mem_sdiff.mpr ⟨r,n⟩))
  rw [p.inner r]
  split_ifs <;> tauto

theorem Duo.when_star (p : Duo W A x y U) (h : Through (side A x y) z) :
    Top W A ∨ Middle W A := by
  have := card_pos.mpr p.present
  by_cases l : 3 ≤ (side A x y).card
  · exact .inl (p.many_star h l)
  by_cases k : (side A x y).card = 1
  · exact .inl (p.single k)
  obtain ⟨a,b,d⟩ := p.fork h (by omega)
  exact .inr d.middle

end FracDenom.Triples
