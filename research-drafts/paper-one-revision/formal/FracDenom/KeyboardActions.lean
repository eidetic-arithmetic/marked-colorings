/-
Exact changes in the two settings, on each fixed palette.
-/
import FracDenom.KeyboardTiles

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Excess Seam
variable {V : Type} {G : SimpleGraph V} {a b : V} {n q r : ℕ} {H : SimpleGraph (Face n)}
    {x y u v : Face n} {Ω : Type} {s : ℕ}

theorem tick_rows (i : Bool) (q : ℕ) :
    Carries (n := 6) (flip tick 1 4 i) 3 2 q (shift i q) := by
  apply turn
  intro Ω _ _ s d l C W
  have z (X Y D : State Ω s) (m : Amplifier.dist X Y ≤ q*d)
      (u : Loose X Y C W D d) (w : i = true → apart Y D) :
      ∃ F : Fin 8 → State Ω s, Valid (flip tick 1 4 i) apart F ∧
        Amplifier.dist (F 0) (F 1) ≤ q*d ∧ F 2 = C ∧ F 3 = W := by
    obtain ⟨a,b,c,e,f⟩ := u
    obtain ⟨E,U,V,t⟩ := (relax l D Y).mp b
    exact ⟨![X,Y,C,W,D,E,U,V],(switched tick 1 4 (by decide) i _).mpr
      ⟨(tick_valid _).mpr ⟨a,c,e,f,t⟩,w⟩,m,rfl,rfl⟩
  constructor
  · intro h
    cases i with
    | false =>
      obtain ⟨X,Y,D,m,u⟩ := loose_complete l (q := q) h
      exact z X Y D m u (by simp)
    | true =>
      obtain ⟨X,Y,D,m,a,b,c,e,f⟩ := (plus l C W q).mp h
      exact z X Y D m ⟨a,by rw [disjoint_iff_inter_eq_empty.mp b,card_empty]; omega,c,e,f⟩
        (fun _ => b)
  rintro ⟨F,h,m,rfl,rfl⟩
  obtain ⟨hf,w⟩ := (switched tick 1 4 (by decide) i _).mp h
  obtain ⟨a,c,e,f,t⟩ := (tick_valid _).mp hf
  cases i with
  | false =>
    have u : Loose (F 0) (F 1) (F 2) (F 3) (F 4) d :=
      ⟨a,(relax l _ _).mpr ⟨F 5,F 6,F 7,t⟩,c,e,f⟩
    exact (loose_bound l u).trans (by
      simp only [shift,Bool.false_eq_true,↓reduceIte,Nat.add_mul]
      omega)
  | true => exact (plus l _ _ q).mpr ⟨F 0,F 1,F 4,m,a,w rfl,c,e,f⟩

theorem cap_rows (i : Bool) (q : ℕ) (hq : 0 < q) :
    Carries (n := 2) (flip cap 2 3 i) 0 1 q (stop i q) := by
  intro Ω _ _ s d l A B
  cases i with
  | false =>
    constructor
    · intro m
      obtain ⟨J,h,k⟩ := outside l A B
      exact ⟨![A,B,J,J],(cap_valid _).mpr ⟨h.symm,h.symm,k.symm,k.symm⟩,m,rfl,rfl⟩
    rintro ⟨F,_,m,rfl,rfl⟩
    exact m
  | true =>
    rw [show stop true q = 1 from rfl,one_mul]
    constructor
    · intro m
      obtain ⟨J,K,e,t⟩ := (diamond l A B).mp m
      exact ⟨![A,B,J,K],(switched cap 2 3 (by decide) true _).mpr
        ⟨(cap_valid _).mpr t,fun _ => e⟩,m.trans (Nat.le_mul_of_pos_left _ hq),rfl,rfl⟩
    rintro ⟨F,h,_,rfl,rfl⟩
    obtain ⟨hf,w⟩ := (switched cap 2 3 (by decide) true _).mp h
    exact (diamond l _ _).mpr ⟨F 2,F 3,w rfl,(cap_valid _).mp hf⟩

end FracDenom.Keyboard
