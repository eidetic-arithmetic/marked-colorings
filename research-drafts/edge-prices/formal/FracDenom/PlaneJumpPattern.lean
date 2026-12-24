/-
Choosing the orientation in which the image contains the same fixed twenty edges.
-/
import FracDenom.PlaneJumpExamples

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


def origin : List Pair := (2,8)::essential

def shape : SimpleGraph (Fin 9) := drawing origin (by decide)
instance : DecidableRel shape.Adj := by unfold shape; infer_instance

def flip : Fin 9 → Fin 9 := ![0,1,2,5,6,3,4,8,7]

lemma transport_shape : ∀ i j, shape.Adj i j →
    listed ((2,7)::essential) (flip i) (flip j) := by decide +kernel

lemma restore : ∀ i, flip (flip i) = i := by decide

lemma shape_eq : shape = nine ⊔ edge 0 1 := by
  ext x y
  rw [sup_adj,edge_adj]
  decide +revert +kernel

lemma shape_degree : DegLE shape 5 := by rw [shape_eq]; exact degree9

lemma shape_active : ∀ i, ∃ j, shape.Adj i j := by decide +kernel

lemma shape_edges : shape.edgeSet.ncard = 20 := by
  have u : (↑(tags origin) : Set (Sym2 (Fin 9))) = shape.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      change s(i,j) ∈ tags origin ↔ shape.Adj i j
      decide +revert +kernel
  rw [← u,Set.ncard_coe_finset]
  decide +kernel

def Over (G : SimpleGraph V) (f : V → Fin 9) :=
  ∀ ⦃i j⦄, shape.Adj i j → Present G f (i,j)

lemma both {E : List Pair} (u : ∀ e ∈ E, Present G f e)
    {i j} (t : listed E i j) : Present G f (i,j) := by
  rcases t with v|v
  · exact u _ v
  obtain ⟨x,y,a,b,e⟩ := u _ v
  exact ⟨y,x,b,a,e.symm⟩

theorem orient (p : Projection G a b f) (h : ¬ Block G a b 3) :
    ∃ g : V → Fin 9, g a = 0 ∧ g b = 1 ∧ Over (G ⊔ edge a b) g := by
  have ax := (p.first a).mpr rfl
  have bx := (p.second b).mpr rfl
  obtain ⟨u,k|k⟩ := required p h
  · refine ⟨flip ∘ f,by rw [Function.comp_apply,ax]; rfl,by rw [Function.comp_apply,bx]; rfl,?_⟩
    intro i j t
    have w : ∀ e ∈ (2,7)::essential, Present (G ⊔ edge a b) f e := by simpa using And.intro k u
    obtain ⟨x,y,c,d,l⟩ := both w (transport_shape i j t)
    exact ⟨x,y,(congrArg flip c).trans (restore i),(congrArg flip d).trans (restore j),l⟩
  refine ⟨f,ax,bx,?_⟩
  have v : ∀ e ∈ origin, Present (G ⊔ edge a b) f e := by simpa [origin] using And.intro k u
  exact fun _ _ t => both v t

end FracDenom.PlaneJump
