/-
A geodesic of unrestricted length from the two bounded
segments of the basic construction. Subdivision uses three
faces, with one shared intermediate list.
-/
import FracDenom.RouteRule

namespace FracDenom.Wide
open Balance Halves Excess Petal Exchange

variable {a b n v t : ℕ} {Ω : Type} [DecidableEq Ω] {k : ℕ}

theorem short (A B : State Ω k) : gap A B ≤ k := Nat.sub_le ..

theorem tri (A B C : State Ω k) : gap A C ≤ gap A B + gap B C := by
  have e := Dyad.triangle A B C
  unfold gap
  omega

def links (a b : ℕ) : Rule :=
  ⟨fun p m X Y Z => gap X Y = gap X Z + gap Y Z ∧
    (p = true → gap X Z ≤ a*m ∧ gap Y Z ≤ b*m)⟩

theorem basic : Sketch (links 1 2) 13 := by
  refine Scheme.edit ?_ route_rule
  intro Ω _ _ k m hn hk A B C
  exact ⟨fun e => ⟨route_le hn hk e,by simp⟩,
    fun ⟨e,h⟩ => route_fill hn hk ((between_iff ..).mpr e) (by simpa using (h rfl).1)
      (h rfl).2⟩

theorem stretch : Sketch (links 1 3) 40 := by
  refine Scheme.edit ?_ (basic.node basic.turn basic.swap)
  intro Ω _ _ k m hn hk A B C
  constructor
  · rintro ⟨U,⟨x,_⟩,⟨y,_⟩,z,_⟩
    rw [gap_comm U C] at y
    rw [gap_comm C B] at z
    exact ⟨by omega,by simp⟩
  rintro ⟨e,p⟩
  obtain ⟨u,v⟩ := p rfl
  have h := short A B
  obtain ⟨U,_,x,y⟩ := divide (show gap C B = (gap B C - 2*m) +
    (gap B C - (gap B C - 2*m)) by rw [gap_comm C B]; omega)
  have d := tri A C U
  have f := tri A U B
  rw [gap_comm U B] at f
  rw [gap_comm C U] at x d
  exact ⟨U,⟨by omega,fun _ => by omega⟩,⟨by omega,fun _ => by omega⟩,
    by rw [gap_comm C B,gap_comm C U]; omega,fun _ => by rw [gap_comm C U]; omega⟩

theorem extend (p : Sketch (links a 3) n) (q : Sketch (links b 3) v)
    (r : Sketch (links a b) t) :
    Sketch (links (a+b) 3) (n+t+v+1) := by
  refine Scheme.edit ?_ (p.node r q.swap.turn)
  intro Ω _ _ k m hn hk A B C
  constructor
  · rintro ⟨U,⟨x,_⟩,⟨y,_⟩,z,_⟩
    change gap U B = gap U C + gap B C at z
    rw [gap_comm U B,gap_comm U C] at z
    exact ⟨by omega,by simp⟩
  rintro ⟨e,h⟩
  obtain ⟨l,u⟩ := h rfl
  rw [add_mul] at l
  obtain ⟨U,_,x,y⟩ := divide (show gap A C = (gap A C - b*m) +
    (gap A C - (gap A C - b*m)) by omega)
  have f := tri A U B
  have g := tri U C B
  have d := short B U
  rw [gap_comm U B] at f
  rw [gap_comm U B,gap_comm U C,gap_comm C B] at g
  refine ⟨U,⟨by omega,fun _ => by omega⟩,⟨by omega,fun _ => by omega⟩,?_⟩
  change (links b 3).holds true m U B C
  exact ⟨by rw [gap_comm U B,gap_comm U C]; omega,
    fun _ => by rw [gap_comm U C]; omega⟩

def path : Rule := ⟨fun _ _ A B C => gap A B = gap A C + gap B C⟩

theorem path_rule : Sketch path 148 := by
  have one : Sketch (links 1 1) 13 := by
    refine Scheme.edit ?_ basic
    intro Ω _ _ k m hn hk A B C
    exact ⟨fun g => ⟨g.1,by simp⟩,
      fun g => ⟨g.1,fun _ => ⟨(g.2 rfl).1,by have := (g.2 rfl).2; omega⟩⟩⟩
  refine Scheme.edit ?_ (extend stretch (extend stretch stretch one) basic)
  intro Ω _ _ k m hn hk A B C
  exact ⟨fun g => g.1,fun e => ⟨e,fun _ =>
    ⟨(short _ _).trans_eq hk,(short _ _).trans_eq hk⟩⟩⟩

end FracDenom.Wide
