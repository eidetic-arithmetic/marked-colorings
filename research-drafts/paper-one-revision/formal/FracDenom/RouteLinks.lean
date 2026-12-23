/-
A link tests an integer distance at each scale. Series with the
geodesic rule adds distances, retaining the original names.
-/
import FracDenom.RouteRule

namespace FracDenom.Exchange
open Excess Halves Balance Petal

abbrev Data := ℕ → ℕ → Prop

def Link (D : Data) (n : ℕ) :=
  ∃ P : Rule, Sketch P n ∧ ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ},
    Fintype.card Ω = 8*m → k = 3*m → ∀ A B T : State Ω k,
    (P.holds false m A B T → D m (gap A B)) ∧
    (gap A B ≤ m → D m (gap A B) → P.holds true m A B T)

def plus (D R : Data) (m z : ℕ) := ∃ a b, z = a+b ∧ D m a ∧ R m b

variable {D R : Data} {n l : ℕ}

theorem Link.grow (d : Link D n) (e : n ≤ l) : Link D l := by
  obtain ⟨P,p,h⟩ := d
  exact ⟨P,p.grow e,h⟩

theorem Link.add (d : Link D n) (r : Link R l) :
    Link (plus D R) (n+l+14) := by
  obtain ⟨P,p,h⟩ := d
  obtain ⟨Q,q,g⟩ := r
  refine ⟨_,(route_rule.node p.turn q.turn).grow (by omega),?_⟩
  intro Ω _ _ k m hn hk A B T
  constructor
  · rintro ⟨C,e,f,t⟩
    exact ⟨_,_,route_le hn hk e,(h hn hk A C T).1 f,(g hn hk B C T).1 t⟩
  rintro hz ⟨a,b,e,f,t⟩
  obtain ⟨C,w,u,v⟩ := divide e
  have ha : gap A C ≤ m := by omega
  have hb : gap B C ≤ m := by omega
  exact ⟨C,route_fill hn hk w ha (by omega),(h hn hk A C T).2 ha (u.symm ▸ f),
    (g hn hk B C T).2 hb (v.symm ▸ t)⟩

theorem nil : Link (fun _ z => z = 0) 1 := by
  refine ⟨_,blank.side (t := .low 3) (by decide),?_⟩
  intro Ω _ _ k m hn hk A B T
  constructor
  · rintro ⟨g,_⟩
    change 3*m ≤ meet A B at g
    exact show k - meet A B = 0 by omega
  intro _ h
  have := meet_le A B
  unfold gap at h
  exact ⟨show 3*m = meet A B by omega,trivial⟩

theorem Link.close (d : Link D n) : Quota.Gate (fun m => D m m) (n+3) := by
  obtain ⟨P,p,h⟩ := d
  have a := (p.side (t := .low 2) (by decide)).side (t := .high 2) (by decide)
  refine Scheme.edit ?_ (a.turn.node blank blank)
  intro Ω _ _ k m hn hk X Y T
  constructor
  · rintro ⟨W,⟨e,f,g⟩,_,_⟩
    change meet X W ≤ 2*m at e
    change 2*m ≤ meet X W at f
    exact (show gap X W = m by unfold gap; omega) ▸ (h hn hk X W Y).1 g
  intro u
  obtain ⟨W,w⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω) (by omega : 2*m ≤ k) X
  have e : gap X W = m := by unfold gap; omega
  exact ⟨W,⟨w,w.symm,(h hn hk X W Y).2 e.le (by rw [e]; exact u)⟩,trivial,trivial⟩

end FracDenom.Exchange
