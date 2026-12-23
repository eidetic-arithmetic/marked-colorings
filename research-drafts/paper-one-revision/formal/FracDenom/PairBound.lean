/-
The full set of scale and intersection records is finitely
generated. An irreducible pair bounds order even if its scale
alone is a sum of two other scales.
-/
import FracDenom.PairBreak
import FracDenom.RouteOrderBound

open SimpleGraph
namespace FracDenom.PairTable

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {m z t : ℕ}

def basic (G : SimpleGraph V) (a b : V) (t : ℕ) :=
  {r : ℕ × ℕ | r ∈ monoid G a b ∧ 3*r.1 ≤ Tree.size t (Fintype.card V)}

theorem generated (p : fracChromaticNumber G = 8/3)
    (w : TreewidthLE (G ⊔ edge a b) t) :
    AddSubmonoid.closure (basic G a b t) = monoid G a b := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ e => e.1) ?_
  rintro ⟨m,z⟩ (f : entry G a b m z)
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
    by_cases l : 3*m ≤ Tree.size t (Fintype.card V)
    · exact AddSubmonoid.subset_closure ⟨f,l⟩
    obtain ⟨i,j,x,y,hi,_,hj,rfl,rfl,u,v⟩ := f.split p w (by omega)
    exact AddSubmonoid.add_mem _ (ih i (by omega) x u) (ih j (by omega) y v)

omit [DecidableEq V] in
theorem finite_basic (G : SimpleGraph V) (a b : V) (t : ℕ) : (basic G a b t).Finite := by
  let n := Tree.size t (Fintype.card V)
  refine (Set.finite_Iic (n,n)).subset ?_
  rintro ⟨m,z⟩ ⟨(g : entry G a b m z),l⟩
  change 3*m ≤ n at l
  exact ⟨show m ≤ n by omega,g.cap.trans l⟩

theorem fg (p : fracChromaticNumber G = 8/3) (a b : V) : AddSubmonoid.FG (monoid G a b) :=
  (AddSubmonoid.fg_iff _).mpr ⟨_,generated p (treewidthLE_card _),finite_basic _ _ _ _⟩

def Essential (D : Table) (m z : ℕ) := 0 < m ∧ D m z ∧
  ∀ i j x y, m = i+j → z = x+y → D i x → D j y → i = 0 ∨ j = 0

theorem bound (p : fracChromaticNumber G = 8/3) (w : TreewidthLE (G ⊔ edge a b) t)
    (e : Essential (entry G a b) m z) :
    3*m ≤ Tree.size t (Fintype.card V) := by
  by_contra! l
  obtain ⟨i,j,x,y,hi,_,hj,s,d,u,v⟩ := e.2.1.split p w l
  have := e.2.2 i j x y s d u v
  omega

theorem lower (p : fracChromaticNumber G = 8/3) (w : TreewidthLE G t)
    (e : Essential (entry G a b) m z) :
    3*m ≤ 2^((5*2^(t+1)+1)*Fintype.card V) :=
  (bound p (w.sup_edge a b) e).trans (Exchange.size_bound _ _)

end FracDenom.PairTable
