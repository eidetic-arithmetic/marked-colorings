/-
Five distinct independent terminals. The two common rows control
the equality of all three private rows in each copy.
-/
import FracDenom.AcrossRule
import FracDenom.Bouquet

open SimpleGraph Finset
namespace FracDenom.Shared
open Tables Diagram Rings Bouquet

abbrev Port := Bool ⊕ Option Bool

def unanimous (w : Word Port) := ∀ t, w (.inr t) = w (.inr none)

structure Gate (V : Type) [Fintype V] [DecidableEq V] (p k : ℕ) where
  G : SimpleGraph V
  a : Port → V
  spec : Across.Rule p k (.inl false) (.inl true) unanimous G a

variable {V M Ω : Type} [Fintype V] [DecidableEq V] {p k s : ℕ}

theorem gate (h : Ratio p k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Nonempty (Gate V p k) := by
  obtain ⟨V,i,j,G,a,e⟩ := Across.rule h (.inl false) (.inl true) unanimous (fun _ => rfl)
  exact ⟨V,i,j,⟨G,a,e⟩⟩

namespace Gate
variable (A : Gate V p k)

def control (b : Bool) := A.a (.inl b)
def privateRow (t : Option Bool) := A.a (.inr t)

theorem inj : Function.Injective A.control :=
  A.spec.marks.comp Sum.inl_injective

theorem unique (t : Option Bool) : A.privateRow t ∉ Set.range A.control := by
  rintro ⟨x,e⟩
  exact Sum.inl_ne_inr (A.spec.marks e)

abbrev Site (M : Type) := Vertex M A.control

noncomputable def row (i : M) (t : Option Bool) : A.Site M := put A.control i (A.privateRow t)

theorem own (i : M) (t : Option Bool) :
    A.row i t = Sum.inr (i,⟨A.privateRow t,A.unique t⟩) := Bouquet.own i (A.unique t)

theorem distinct {i j : M} {t u : Option Bool} (e : A.row i t = A.row j u) :
    i = j ∧ t = u := by
  have et := Sum.inr.inj (A.spec.marks (distinguish _ _ e))
  rw [A.own,A.own] at e
  exact ⟨congrArg Prod.fst (Sum.inr.inj e),et⟩

noncomputable def key (e : M × M) := (A.row e.1 (some false),A.row e.2 (some true))

def core (M : Type) := graph A.G M A.control

noncomputable def run (T : Finset (M × M)) := select (A.core M) A.key T

theorem separated (e : M × M) : (A.key e).1 ≠ (A.key e).2 :=
  fun he => Bool.false_ne_true (Option.some.inj (A.distinct he).2)

theorem unused (e : M × M) : ¬(A.core M).Adj (A.key e).1 (A.key e).2 := by
  rintro ⟨i,v,w,h,hv,hw⟩
  have hv' : v = A.privateRow (some false) := distinguish _ _ hv
  have hw' : w = A.privateRow (some true) := distinguish _ _ hw
  rw [hv',hw'] at h
  exact A.spec.independent _ _ h

theorem both : Function.Injective (Distant.Mount.directions (A.key (M := M))) := by
  rintro ⟨⟨i,j⟩,b⟩ ⟨⟨v,w⟩,c⟩ he
  cases b <;> cases c <;> simp only [Distant.Mount.directions,key,Bool.false_eq_true,ite_false,
    ite_true,Prod.swap_prod_mk,Prod.mk.injEq] at he
  · rw [(A.distinct he.1).1,(A.distinct he.2).1]
  · cases (A.distinct he.1).2
  · cases (A.distinct he.1).2
  · rw [(A.distinct he.1).1,(A.distinct he.2).1]

theorem connected [Nonempty M] (T : Finset (M × M)) : (A.run T).Connected := by
  have hc : (A.core M).Connected := Bouquet.connected _ A.inj A.spec.connected
  exact @Connected.mk _ _ (fun x y => (hc x y).map
    (⟨id,fun h => Or.inl h⟩ : A.core M →g A.run T)) hc.nonempty

end Gate
end FracDenom.Shared
