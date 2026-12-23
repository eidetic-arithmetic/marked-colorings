/-
The two additions of one coordinate to the other. At an
intermediate step the larger side may leave the original
range. Each equilateral test still has its own fixed range.
-/
import FracDenom.FanEngine

namespace FracDenom.Fan

abbrev M := AddSubmonoid (ℕ × ℕ)

def amount (S : M) : Spec := fun c m l r t =>
  ∃ x y, (x,y) ∈ S ∧ l = r+x ∧ t = x+y ∧ (c = true → m+t ≤ l ∧ l ≤ 2*m)

def extra (S : M) : Spec := fun c m l r t =>
  ∃ x y, (x,y) ∈ S ∧ l = r+x ∧ t = x+y+x ∧ (c = true → m+(x+y) ≤ l ∧ l ≤ 2*m)

def left : (ℕ × ℕ) →+ (ℕ × ℕ) where
  toFun p := (p.1,p.1+p.2)
  map_zero' := rfl
  map_add' p q := by ext <;> simp; omega

def right : (ℕ × ℕ) →+ (ℕ × ℕ) where
  toFun p := (p.1+p.2,p.2)
  map_zero' := rfl
  map_add' p q := by ext <;> simp; omega

variable {S : M} {n : ℕ}

theorem Test.extra (f : Test (amount S) n) : Test (Fan.extra S) (n+1610) := by
  apply ((f.turn.minus true).turn.plus true).edit
  · rintro m l r t ⟨⟨u,e,⟨x,y,g,a,b,_⟩,_⟩,_⟩
    exact ⟨x,y,g,a,by omega,by simp⟩
  rintro m l r t ⟨x,y,g,a,b,h⟩
  have := h rfl
  refine ⟨⟨x+y,by omega,⟨x,y,g,a,rfl,h⟩,fun _ => ?_⟩,fun _ => ?_⟩ <;>
    simp [zone] <;> omega

theorem Test.left (f : Test (amount S) n) : Test (amount (S.map Fan.left)) (n+1610) := by
  apply f.extra.edit
  · rintro m l r t ⟨x,y,h,e,g,_⟩
    exact ⟨x,x+y,AddSubmonoid.mem_map.mpr ⟨(x,y),h,rfl⟩,e,by omega,by simp⟩
  rintro m l r t ⟨i,j,v,e,g,h⟩
  obtain ⟨⟨x,y⟩,a,k⟩ := AddSubmonoid.mem_map.mp v
  change (x,x+y) = (i,j) at k
  have := Prod.mk.inj k
  have := h rfl
  exact ⟨x,y,a,by omega,by omega,fun _ => by omega⟩

theorem Test.right (f : Test (amount S) n) : Test (amount (S.map Fan.right)) (n+3220) := by
  have p := (f.turn.swap.plus false).swap.turn
  have q := ((p.minus true).turn.plus true).turn
  apply (q.turn.swap.minus false).swap.turn.edit
  · rintro m l r t ⟨i,a,⟨⟨j,b,⟨⟨x,y,g,d,u,_⟩,_⟩,_⟩,_⟩,_⟩
    exact ⟨x+y,y,AddSubmonoid.mem_map.mpr ⟨(x,y),g,rfl⟩,by omega,by omega,by simp⟩
  rintro m l r t ⟨i,j,v,e,g,h⟩
  obtain ⟨⟨x,y⟩,a,k⟩ := AddSubmonoid.mem_map.mp v
  change (x+y,y) = (i,j) at k
  have := Prod.mk.inj k
  have := h rfl
  refine ⟨l-t,by omega,⟨⟨x+y,by omega,⟨⟨x,y,a,by omega,rfl,fun _ => by omega⟩,
    fun _ => ?_⟩,fun _ => ?_⟩,fun _ => ?_⟩,fun _ => ?_⟩ <;>
    simp [zone] <;> omega

end FracDenom.Fan
