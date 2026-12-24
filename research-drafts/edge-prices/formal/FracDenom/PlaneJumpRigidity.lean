/-
Either sharp size bound forces every entry of the marked price table.
-/
import FracDenom.PlaneJumpUnique

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}

variable {i j x y : V} [Fintype V]

theorem rigid (e : Ends G a b F) (k : Independent G a b) (h : ¬ Block G a b 3)
    (small : Fintype.card V = 9 ∨ (G ⊔ edge a b).edgeSet.ncard = 20) :
    Sharp G a b 4 := by
  classical
  obtain ⟨f,w⟩ := project e k
  obtain ⟨g,i,j,o⟩ := orient w h
  let J := G ⊔ edge a b
  have edges : J.Adj a b := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,e.distinct⟩)
  have on : ∀ u, ∃ x ∈ J.support, g x = u := by
    intro u
    obtain ⟨v,r⟩ := shape_active u
    obtain ⟨x,y,l,_,s⟩ := o r
    exact ⟨x,⟨y,s⟩,l⟩
  choose u m l using on
  have inj : Set.InjOn g J.support := by
    rcases small with t|t
    · have s : Function.Surjective g := fun v => ⟨u v,l v⟩
      exact ((Fintype.bijective_iff_surjective_and_card g).mpr
        ⟨s,by simp [t]⟩).1.injOn
    intro x v y z p
    by_contra ne
    have := repeated (full_image o t) p ne
    have := minimum e k h t v
    have := minimum e k h t z
    omega
  have a0 : u 0 = a := inj (m 0) ⟨b,edges⟩ ((l 0).trans i.symm)
  have b1 : u 1 = b := inj (m 1) ⟨a,edges.symm⟩ ((l 1).trans j.symm)
  have sub : ∀ ⦃x y⦄, nine.Adj x y → G.Adj (u x) (u y) := by
    intro x y z
    obtain ⟨v,r,c,d,t⟩ := o (show shape.Adj x y by rw [shape_eq]; exact Or.inl z)
    have c' := inj (m x) ⟨r,t⟩ ((l x).trans c.symm)
    have d' := inj (m y) ⟨v,t.symm⟩ ((l y).trans d.symm)
    rw [c',d']
    rcases t with p|p
    · exact p
    have ne : ¬ nine.Adj 0 1 := by decide
    simp only [edge_adj] at p
    change g v = x at c
    change g r = y at d
    have nr : ¬ nine.Adj 1 0 := fun w => ne w.symm
    grind
  refine ⟨by decide,⟨F,e⟩,four e k,?_⟩
  intro Ω _ _ s r
  simpa only [Fold.pull,a0,b1] using sharp9.lower (r.pull u sub)

end FracDenom.PlaneJump
