/-
A control means forbidding a single joint event. First add these
edges at the common anchor. They become a matching in the array.
-/
import FracDenom.FoldBound
import FracDenom.SwitchAntichain

open SimpleGraph Finset
namespace FracDenom.Diagram

variable {J V Ω : Type} {s : ℕ}

def links (e : J → V × V) (T : Finset J) : SimpleGraph V where
  Adj x y := ∃ j ∈ T, (edge (e j).1 (e j).2).Adj x y
  symm := ⟨by rintro _ _ ⟨j,h,k⟩; exact ⟨j,h,k.symm⟩⟩
  loopless := ⟨by rintro _ ⟨_,_,h⟩; exact h.ne rfl⟩

def select (G : SimpleGraph V) (e : J → V × V) (T : Finset J) := G ⊔ links e T

theorem select_mono (G : SimpleGraph V) (e : J → V × V) : Monotone (select G e) := by
  intro T U h
  refine sup_le_sup (le_refl G) ?_
  rintro x y ⟨j,hj,hx⟩
  exact ⟨j,h hj,hx⟩

def active (G : SimpleGraph V) (a : V) (c : Option J → V) (T : Finset J) :=
  select (G ⊔ edge a (c none)) (fun j => (a,c (some j))) T

variable {G : SimpleGraph V} {a : V} {c : Option J → V} {T : Finset J}

lemma sub : G ≤ active G a c T := le_sup_left.trans le_sup_left

lemma lock_edge (h : ∀ j, a ≠ c j) :
    (active G a c T).Adj a (c none) ∧ ∀ j ∈ T, (active G a c T).Adj a (c (some j)) :=
  ⟨Or.inl (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h _⟩)),fun j hj =>
    Or.inr ⟨j,hj,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h _⟩⟩⟩

def install [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω s)
    (h : f.joint a (c none) = 0) (k : ∀ j ∈ T, f.joint a (c (some j)) = 0) :
    Fold (active G a c T) Ω s where
  colors := f.colors
  size := f.size
  separate x y he := by
    rcases he with he | ⟨j,hj,he⟩
    · exact (f.join h).separate he
    · exact (f.join (k j hj)).separate (Or.inr he)

lemma mass_zero [Fintype V] [DecidableEq V] {x y : V} (f : FracColoring G)
    (e : G.Adj x y) : eventMass f.w {x} {y} = 0 := by
  apply sum_eq_zero
  intro S hS
  have h := (mem_filter.mp hS).2
  simp [MeetsBoth,Finset.Nonempty] at h
  exact f.indep _ (fun hI => hI h.1 h.2 e.ne e)

end FracDenom.Diagram
