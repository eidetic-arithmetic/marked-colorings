/-
Disjoint union of the trees, retaining the same labeled boundary.
Feasibility for a prescribed boundary separates over all components.
-/
import FracDenom.BranchBase

open Finset SimpleGraph
namespace FracDenom.Branch.Wood

variable {B Ω I : Type} {s d : ℕ} {T : Wood B}

structure Fits (T : Wood B) (A : B → Finset Ω) (s : ℕ) (u : T.X → Finset Ω) : Prop where
  size : ∀ x, (u x).card = s
  meet : ∀ x, ∀ a ∈ T.ask x, Disjoint (u x) (A a)
  along : ∀ ⦃x y⦄, T.down x y → Disjoint (u x) (u y)

def Accepts (T : Wood B) (A : B → Finset Ω) (s : ℕ) := ∃ u, T.Fits A s u

def restrict {G : SimpleGraph B} (f : Fold (T.graph G) Ω s) : Fold G Ω s :=
  f.pull Sum.inl (fun _ _ e => e)

theorem accepts {G : SimpleGraph B} (f : Fold (T.graph G) Ω s) :
    T.Accepts (restrict f).colors s := by
  refine ⟨f.colors ∘ Sum.inr,fun x => f.size _,fun x a ha => ?_,?_⟩
  · exact f.separate (show (T.graph G).Adj (.inr x) (.inl a) from ha)
  · intro x y e
    exact f.separate (show (T.graph G).Adj (.inr x) (.inr y) from Or.inl e)

theorem extend {G : SimpleGraph B} (f : Fold G Ω s) (h : T.Accepts f.colors s) :
    ∃ g : Fold (T.graph G) Ω s, ∀ a, f.colors a = g.colors (.inl a) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨⟨Sum.elim f.colors u,?_,?_⟩,fun _ => rfl⟩
  · rintro (x|x)
    · exact f.size x
    · exact hu.size x
  · rintro (x|x) (y|y) e
    · exact f.separate e
    · exact (hu.meet y x e).symm
    · exact hu.meet x y e
    · rcases e with h|h
      · exact hu.along h
      · exact (hu.along h).symm

variable [Fintype I] [DecidableEq I] (J : I → Wood B)

def together : Wood B where
  X := Σ i, (J i).X
  fin := inferInstance
  dec := inferInstance
  ask x := (J x.1).ask x.2
  rank x := (J x.1).rank x.2
  down x y := ∃ i a b, (J i).down a b ∧ (⟨i,a⟩ : Σ i, (J i).X) = x ∧ (⟨i,b⟩ : Σ i, (J i).X) = y
  step := by
    rintro _ _ ⟨i,a,b,h,rfl,rfl⟩
    exact (J i).step h
  parent := by
    rintro _ _ _ ⟨i,a,b,h,rfl,rfl⟩ ⟨j,c,d,h',rfl,e⟩
    cases e
    exact congrArg (fun x => (⟨i,x⟩ : Σ i, (J i).X)) ((J i).parent h h')
  cap := by
    rintro ⟨i,a⟩
    let F := fun x => (⟨i,x⟩ : Σ i, (J i).X)
    refine le_trans (Set.ncard_le_ncard (t := F '' {b | (J i).down a b}) ?_ (Set.toFinite _))
      ((Set.ncard_image_le (Set.toFinite _)).trans ((J i).cap _))
    rintro _ ⟨j,c,d,h,e,rfl⟩
    cases e
    exact ⟨_,h,rfl⟩
  top := by
    rintro ⟨i,a⟩
    rcases (J i).top a with h|⟨b,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨i,b⟩,i,b,a,h,rfl,rfl⟩

theorem size : Fintype.card (together J).X = ∑ i, Fintype.card (J i).X :=
  Fintype.card_sigma

theorem bounded (h : ∀ i, (J i).Bounded d) : (together J).Bounded d :=
  fun x => h x.1 x.2

theorem separate (A : B → Finset Ω) :
    (together J).Accepts A s ↔ ∀ i, (J i).Accepts A s := by
  constructor
  · rintro ⟨u,h⟩ i
    exact ⟨fun x => u ⟨i,x⟩,fun x => h.size _,fun x => h.meet ⟨i,x⟩,
      fun x y e => h.along ⟨i,x,y,e,rfl,rfl⟩⟩
  · intro h
    choose u hu using h
    refine ⟨fun x => u x.1 x.2,fun x => (hu _).size _,fun x => (hu _).meet _,?_⟩
    rintro _ _ ⟨i,a,b,e,rfl,rfl⟩
    exact (hu i).along e

end FracDenom.Branch.Wood
