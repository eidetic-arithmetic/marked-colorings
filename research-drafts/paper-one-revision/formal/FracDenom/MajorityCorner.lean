/-
If all three pair bounds were equalities, a center of one ball would be covered just once.
-/
import FracDenom.MajorityFull

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

variable {b : Ω} {u v w : I}

def Center (M : Finset Ω) (F : Ω → I → I → I → Prop) (a : Ω) (x y z : I) :=
  a ∈ stock M F x y ∧ a ∈ stock M (spin F) y z ∧ a ∈ stock M (spin (spin F)) z x

theorem Cover.center (p : Cover h P Q R M F)
    (A : Full P Q M F) (B : Full Q R M (spin F)) (C : Full R P M (spin (spin F)))
    (ha : a ∈ M) : ∃ x ∈ emptyAt P, ∃ y ∈ emptyAt Q, ∃ z ∈ emptyAt R, Center M F a x y z := by
  obtain ⟨i,hi,j,hj,hu⟩ := A.all a ha
  obtain ⟨l,_,k,hk,hv⟩ := B.all a ha
  obtain ⟨r,_,s,_,hw⟩ := C.all a ha
  have hg := p.free a ha
  have h₁ : j = l := hg.perp (stock_mem.mp hu).2 (stock_mem.mp hv).2
  have h₂ : k = r := hg.rot.perp (stock_mem.mp hv).2 (stock_mem.mp hw).2
  have h₃ : s = i := hg.rot.rot.perp (stock_mem.mp hw).2 (stock_mem.mp hu).2
  subst l r s
  exact ⟨_,hi,_,hj,_,hk,hu,hv,hw⟩

theorem Center.lone (p : freeFamily M F)
    (A : Full P Q M F) (B : Full Q R M (spin F)) (C : Full R P M (spin (spin F)))
    (ha : Center M F a x y z) (hb : Center M F b u v w) (he : F b x y z) : b = a := by
  have hg := p _ (stock_mem.mp hb.1).1
  have h₀ := hg.around (stock_mem.mp hb.1).2 (stock_mem.mp hb.2.2).2
  rcases h₀ he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact A.uniq hb.1 ha.1
  · exact B.uniq hb.2.1 ha.2.1
  exact C.uniq hb.2.2 ha.2.2

theorem Cover.not_full (p : Cover 2 P Q R M F)
    (A : Full P Q M F) (B : Full Q R M (spin F)) (C : Full R P M (spin (spin F))) : False := by
  obtain ⟨i,hi⟩ := p.zp
  obtain ⟨j,hj⟩ := p.zq
  obtain ⟨a,ha⟩ := card_pos.mp (p.stock_pos (at_zero.mpr hi) (at_zero.mpr hj))
  obtain ⟨x,hx,y,hy,z,hz,h⟩ := p.center A B C (stock_mem.mp ha).1
  have hs : hit M F x y z ⊆ {a} := by
    intro b hb
    obtain ⟨hm,he⟩ := hit_mem.mp hb
    obtain ⟨_,_,_,_,_,_,hb'⟩ := p.center A B C hm
    exact mem_singleton.mpr (Center.lone p.free A B C h hb' he)
  have h₁ := p.need hx hy hz
  have h₂ := card_le_card hs
  rw [card_singleton] at h₂
  omega

end FracDenom.Majority
