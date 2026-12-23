/-
The entire table from a finite list of generators. At every
accepted count one can prescribe the two lists in advance.
-/
import FracDenom.WideStart
import FracDenom.PairSlope
import FracDenom.PairEntry

open SimpleGraph
namespace FracDenom.Wide
open Balance PairTable

variable {S : M} {N : ℕ} {T : Finset (ℕ × ℕ)}

theorem live (l : S ≠ ⊥) (v : Valid S) : PairTable.Live (rows S) := by
  obtain ⟨⟨m,z⟩,f,g⟩ := Set.not_subset.mp (fun h => l (le_bot_iff.mp (show S ≤ ⊥ from h)) :
    ¬ (S:Set (ℕ × ℕ)) ⊆ (↑(⊥ : M)))
  change (m,z) ∉ (⊥ : M) at g
  rw [AddSubmonoid.mem_bot] at g
  have a : z ≤ 3*m := v (m,z) f
  refine ⟨m,?_,z,a,f⟩
  by_contra! e
  exact g (Prod.ext (show m = 0 by omega) (show z = 0 by omega))

def num : (ℕ × ℕ) →+ ℕ where
  toFun x := x.2
  map_zero' := rfl
  map_add' _ _ := rfl

def den : (ℕ × ℕ) →+ ℕ where
  toFun x := 3*x.1
  map_zero' := rfl
  map_add' x y := by simp [mul_add]

theorem values_eq (v : Valid S) : values (rows S) = rates num den S := by
  ext u
  constructor
  · rintro ⟨m,z,p,_,h,rfl⟩
    exact ⟨(m,z),h,show 0 < 3*m by omega,by simp [num,den]⟩
  rintro ⟨⟨m,z⟩,h,p,rfl⟩
  change 0 < 3*m at p
  exact ⟨m,z,by omega,v (m,z) h,h,by simp [num,den]⟩

theorem ident {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (v : Valid S) (h : Shows G a b (rows S)) : monoid G a b = S := by
  ext u
  change entry G a b u.1 u.2 ↔ u ∈ S
  rw [PairTable.Named.iff h.names]
  exact ⟨And.right,fun f => ⟨v u f,f⟩⟩

theorem graph (l : S ≠ ⊥) (v : Valid S) (e : AddSubmonoid.closure (T : Set (ℕ × ℕ)) = S)
    (hn : 63+175*(155+work T) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Shows G a b (rows S) ∧ monoid G a b = S ∧
      {z | Mass G a b (8/3) z} = convexHull ℝ (rates num den T) := by
  subst S
  obtain ⟨G,a,b,g⟩ := install (start (chain T v)) (live l v) (N := N) (by omega)
  refine ⟨G,a,b,g,ident v g,?_⟩
  rw [g.mass,values_eq v]
  apply rates_closure
  rintro ⟨m,z⟩ h p
  change 3*m = 0 at p
  have w : z ≤ 3*m := v (m,z) h
  exact Prod.ext (show m = 0 by omega) (show z = 0 by omega)

theorem universal (l : S ≠ ⊥) (v : Valid S) (g : AddSubmonoid.FG S) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (a b : Fin N),
      Shows G a b (rows S) ∧ monoid G a b = S := by
  obtain ⟨T,e,t⟩ := (AddSubmonoid.fg_iff S).mp g
  have e : AddSubmonoid.closure (t.toFinset : Set (ℕ × ℕ)) = S := by simpa using e
  obtain ⟨G,a,b,h,i,_⟩ := graph l v e le_rfl
  exact ⟨_,G,a,b,h,i⟩

end FracDenom.Wide
