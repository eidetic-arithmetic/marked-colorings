/-
A bit is exactly one optional edge. The three operations and the final cap.
-/
import FracDenom.KeyboardLoose

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Excess Seam
variable {V : Type} {G : SimpleGraph V} {a b : V} {n q r : ℕ} {H : SimpleGraph (Face n)}
    {x y u v : Face n} {Ω : Type} {s : ℕ}

def flip (G : SimpleGraph V) (a b : V) (i : Bool) :=
  if i then G ⊔ edge a b else G

def step (f : ℕ → ℕ) (i : Bool) (q : ℕ) := if i then 1 else f q

def unit := step (fun q => q+1)
def twice := step (fun q => 2*q+4)
def shift (i : Bool) (q : ℕ) := if i then q+1 else q+2
def stop := step id

theorem switched (G : SimpleGraph V) (a b : V) (h : a ≠ b) (i : Bool)
    (F : V → State Ω s) :
    Valid (flip G a b i) apart F ↔ Valid G apart F ∧ (i = true → apart (F a) (F b)) := by
  cases i
  · simp [flip]
  simp only [flip,↓reduceIte,true_implies]
  constructor
  · intro v
    exact ⟨fun _ _ g => v (.inl g),v (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,h⟩))⟩
  rintro ⟨v,e⟩ _ _ (g|g)
  · exact v g
  rcases ((edge_adj ..).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  · exact e.symm

theorem turn (f : Carries H x y q r) : Carries H y x q r := by
  intro Ω _ _ s d l A B
  rw [swap,f Ω s d l]
  constructor <;> rintro ⟨T,h,m,c,w⟩ <;> exact ⟨T,h,m,w,c⟩

theorem fresh [Fintype Ω] [DecidableEq Ω] {d : ℕ} (l : Fintype.card Ω = 3*s+d)
    (C W : State Ω s) (q : ℕ) :
    dist C W ≤ 1*d ↔ ∃ X Y D : State Ω s,
      dist X Y ≤ q*d ∧ Reset X Y C W D ∧ apart Y W := by
  rw [one_mul,diamond l]
  constructor
  · rintro ⟨D,Y,v,c,h,t,b⟩
    exact ⟨Y,Y,D,by simp [Amplifier.dist],⟨h.symm,v.symm,c,t,b⟩,b.symm⟩
  rintro ⟨X,Y,D,_,⟨h,v,c,t,_⟩,b⟩
  exact ⟨D,Y,v.symm,c,h.symm,t,b.symm⟩

theorem reset_rows (i : Bool) (q : ℕ) :
    Carries (n := 3) (flip single 1 3 i) 3 2 q (unit i q) := by
  apply turn
  cases i
  · exact single_rows q
  intro Ω _ _ s d l C W
  rw [show unit true q = 1 from rfl,fresh l C W q]
  constructor
  · rintro ⟨X,Y,D,j,u,h⟩
    exact ⟨![X,Y,C,W,D],(switched single 1 3 (by decide) true _).mpr
      ⟨(single_valid _).mpr u,fun _ => h⟩,j,rfl,rfl⟩
  rintro ⟨F,h,j,rfl,rfl⟩
  obtain ⟨c,w⟩ := (switched single 1 3 (by decide) true F).mp h
  exact ⟨F 0,F 1,F 4,j,(single_valid F).mp c,w rfl⟩

theorem twice_rows (i : Bool) (q : ℕ) :
    Carries (n := 11) (flip short 2 11 i) 11 10 q (twice i q) := by
  apply turn
  cases i
  · exact short_rows q
  intro Ω _ _ s d l C W
  rw [show twice true q = 1 from rfl,fresh l C W (2*q+3)]
  constructor
  · rintro ⟨A,Z,D,j,u,h⟩
    obtain ⟨B,m,U,R,S,H,P,T,V,g⟩ := (double l A Z q).mp j
    exact ⟨![A,B,Z,U,R,S,H,P,T,V,C,W,D],(switched short 2 11 (by decide) true _).mpr
      ⟨(short_valid _).mpr ⟨g,u⟩,fun _ => h⟩,m,rfl,rfl⟩
  rintro ⟨F,h,j,rfl,rfl⟩
  obtain ⟨c,w⟩ := (switched short 2 11 (by decide) true F).mp h
  obtain ⟨g,u⟩ := (short_valid F).mp c
  exact ⟨F 0,F 2,F 12,(double l ..).mpr
    ⟨F 1,j,F 3,F 4,F 5,F 6,F 7,F 8,F 9,g⟩,u,w rfl⟩

end FracDenom.Keyboard
