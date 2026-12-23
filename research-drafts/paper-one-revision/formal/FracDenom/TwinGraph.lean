/-
All finitely generated monoids of pairs, in the middle third
of the scale-count strip, with their exact real images.
-/
import FracDenom.PairSlope
import FracDenom.TwinStart

open SimpleGraph
namespace FracDenom.Twin
open Balance PairTable

variable {S : M} {N : ℕ} {T : Finset (ℕ × ℕ)}

theorem live (l : S ≠ ⊥) : PairTable.Live (Permit S) := by
  obtain ⟨⟨x,y⟩,t,v⟩ := Set.not_subset.mp (fun h => l (le_bot_iff.mp (show S ≤ ⊥ from h)) :
    ¬ (S:Set (ℕ × ℕ)) ⊆ (↑(⊥ : M)))
  change (x,y) ∉ (⊥ : M) at v
  rw [AddSubmonoid.mem_bot] at v
  have p : 0 < x+y := by
    by_contra! u
    exact v (Prod.ext (show x = 0 by omega) (show y = 0 by omega))
  exact ⟨x+y,p,x+2*y,by omega,x,y,t,rfl,by omega⟩

def num : (ℕ × ℕ) →+ ℕ where
  toFun x := x.1+2*x.2
  map_zero' := rfl
  map_add' x y := by simp; omega

def den : (ℕ × ℕ) →+ ℕ where
  toFun x := 3*(x.1+x.2)
  map_zero' := rfl
  map_add' x y := by simp; omega

theorem values_eq (S : M) : values (Permit S) = rates num den S := by
  ext u
  constructor
  · rintro ⟨m,z,p,_,⟨x,y,h,rfl,e⟩,rfl⟩
    refine ⟨(x,y),h,show 0 < 3*(x+y) by omega,?_⟩
    have t : z = x+2*y := by omega
    change (z:ℝ)/(3*↑(x+y)) = ↑(x+2*y)/(↑(3*(x+y):ℕ):ℝ)
    rw [t]; push_cast; rfl
  rintro ⟨⟨x,y⟩,h,p,rfl⟩
  change 0 < 3*(x+y) at p
  refine ⟨x+y,x+2*y,by omega,by omega,⟨x,y,h,rfl,by omega⟩,?_⟩
  change (↑(x+2*y):ℝ)/↑(3*(x+y):ℕ) = _
  push_cast
  rfl

theorem graph (l : S ≠ ⊥) (e : AddSubmonoid.closure (T : Set (ℕ × ℕ)) = S)
    (hn : 63+175*(46+work T) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Shows G a b (Permit S) ∧
      {z | Mass G a b (8/3) z} = convexHull ℝ (rates num den T) := by
  subst S
  obtain ⟨G,a,b,g⟩ := install (D := Permit _) (start (chain T)) (live l) (N := N) (by omega)
  refine ⟨G,a,b,g,?_⟩
  rw [g.mass,values_eq]
  apply rates_closure
  rintro ⟨x,y⟩ _ p
  change 3*(x+y) = 0 at p
  exact Prod.ext (show x = 0 by omega) (show y = 0 by omega)

theorem universal (l : S ≠ ⊥) (g : AddSubmonoid.FG S) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (a b : Fin N), Shows G a b (Permit S) := by
  obtain ⟨T,e,t⟩ := (AddSubmonoid.fg_iff S).mp g
  have e : AddSubmonoid.closure (t.toFinset : Set (ℕ × ℕ)) = S := by simpa using e
  obtain ⟨G,a,b,h,_⟩ := graph l e le_rfl
  exact ⟨_,G,a,b,h⟩

end FracDenom.Twin
