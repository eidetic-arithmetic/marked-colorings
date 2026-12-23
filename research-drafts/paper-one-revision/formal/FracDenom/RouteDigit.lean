/-
Adding the input to an existing multiple, in both directions.
Containment loses at most the complementary part of that input.
-/
import FracDenom.RouteFactor

namespace FracDenom.Exchange
open Excess Halves Balance Petal Rounded

variable {q t n : ℕ} {rev : Bool}

theorem raise_factor (p : Sketch (factor false q) n) :
    Sketch (factor false (q+1)) (n+54) := by
  refine Scheme.edit ?_ ((away_rule (plus_rule p)).via line_rule)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,g,⟨w,_⟩,_⟩
    change meet X W ≤ meet X Z at w
    change ∀ a, a ≤ m → m+a ≤ meet X Y → m+(q+1)*a ≤ meet X Z
    intro a h y
    obtain ⟨V,U,l,j,e⟩ := away_le hn hk g y
    obtain ⟨T,f,u⟩ := plus_le hn hk j
    have r : m+q*a ≤ meet X T := f a h l
    rw [add_mul,one_mul]
    omega
  rintro ⟨a,h,b,u,v⟩
  change meet X Y = m+a at u
  change meet X Z = m+(q+1)*a at v
  rw [add_mul,one_mul] at b v
  have f (U : State Ω k) (g : meet X U = m+q*a) :
      (factor false q).holds true m X Y U := ⟨a,h,by omega,u,g⟩
  obtain ⟨W,w,r⟩ := away_fill hn hk (w := meet X Z) (u := m+q*a+m)
    h u (by omega) (by omega) (plus_fill hn hk (by omega) f)
  exact ⟨W,r,⟨w,fun _ => by omega⟩,trivial⟩

theorem lower_factor (p : Sketch (factor true q) n) :
    Sketch (factor true (q+1)) (n+54) := by
  refine Scheme.grow (by omega) (Scheme.edit ?_ ((away_rule p).via line_rule))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,g,⟨w,_⟩,_⟩
    change meet X W ≤ meet X Z at w
    change ∀ a, a ≤ m → 2*m-a ≤ meet X Y → 2*m-(q+1)*a ≤ meet X Z
    intro a h y
    obtain ⟨V,U,l,j,e⟩ := away_le hn hk g (show m+(m-a) ≤ meet X Y by omega)
    have r : 2*m-q*a ≤ meet X U := j a h (by change 2*m-a ≤ _; omega)
    rw [add_mul,one_mul]
    omega
  rintro ⟨a,h,b,u,v⟩
  change meet X Y = 2*m-a at u
  change meet X Z = 2*m-(q+1)*a at v
  rw [add_mul,one_mul] at b v
  have f (U : State Ω k) (g : meet X U = 2*m-q*a) :
      (factor true q).holds true m X Y U := ⟨a,h,by omega,u,g⟩
  obtain ⟨W,w,r⟩ := away_fill hn hk (w := meet X Z) (u := 2*m-q*a)
    (by omega : m-a ≤ m) (show meet X Y = m+(m-a) by omega) (by omega) (by omega) f
  exact ⟨W,r,⟨w,fun _ => by omega⟩,trivial⟩

theorem factor_succ (p : Sketch (factor rev q) n) :
    Sketch (factor rev (q+1)) (n+54) := by
  cases rev
  · exact raise_factor p
  exact lower_factor p

theorem binary (rev : Bool) (hq : 0 < q) (h : q ≤ 2^t) :
    Sketch (factor rev q) (23+122*t) := by
  induction t generalizing q with
  | zero =>
    rw [pow_zero] at h
    rw [show q = 1 by omega]
    exact factor_one rev
  | succ t ih =>
    rw [pow_succ'] at h
    by_cases e : q = 1
    · subst q; exact (factor_one rev).grow (by omega)
    have r := factor_twice (ih (show 0 < q/2 by omega) (by omega))
    by_cases u : q = 2*(q/2)
    · exact u.symm ▸ r.grow (by omega : 23+122*t+68 ≤ 23+122*(t+1))
    have l : q = 2*(q/2)+1 := by omega
    exact l.symm ▸ (factor_succ r).grow (by omega : 23+122*t+68+54 ≤ 23+122*(t+1))

end FracDenom.Exchange
