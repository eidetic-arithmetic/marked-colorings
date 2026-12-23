/-
An invisible rule can test scales while ignoring all three
boundary lists. Such rules compose by conjunction.
-/
import FracDenom.QuotaCost

namespace FracDenom.Quota
open Balance Petal Halves Excess Rounded

def silent (A : Scales) : Rule := ⟨fun _ m _ _ _ => A m⟩
def Gate (A : Scales) (n : ℕ) := Sketch (silent A) n

variable {A B : Scales} {n l : ℕ} {f : Count}

theorem Gate.grow (g : Gate A n) (e : n ≤ l) : Gate A l := Scheme.grow e g

theorem allow : Gate (fun _ => True) 0 := by
  exact blank

theorem Gate.conj (a : Gate A n) (b : Gate B l) :
    Gate (fun m => A m ∧ B m) (n+l+1) := by
  refine Scheme.edit ?_ (Scheme.node a b blank)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,h,g,_⟩
    exact ⟨h,g⟩
  rintro ⟨h,g⟩
  exact ⟨X,h,g,trivial⟩

theorem interval (L : List Band) : Gate (Fits L) (budget L) := checks_rule L

theorem cap (c : Cost (fun m => f m ≤ m) f n) :
    Gate (fun m => f m ≤ m) (n+2) := by
  obtain ⟨P,p,h⟩ := c
  have d := p.side (t := .high 1) (by decide)
  refine Scheme.edit ?_ (d.turn.node blank blank)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,⟨e,r⟩,_,_⟩
    have a := (h hn hk X W Y).1 r
    change meet X W ≤ 1*m at e
    exact show f m ≤ m by omega
  intro t
  change f m ≤ m at t
  obtain ⟨W,w⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω) (by omega : m ≤ k) X
  exact ⟨W,⟨show meet X W = 1*m by omega,(h hn hk X W Y).2 t (by omega)⟩,trivial,trivial⟩

def present (D : Band) (A : Scales) : Rule :=
  ⟨@fun _ _ k _ m X Y W => meet Y W = k ∧ D.atScale m (meet X Y) ∧ A m⟩

theorem Gate.present (g : Gate A n) (D : Band) :
    Sketch (Quota.present D A) (62+180*D.bits+n) := by
  have h := (D.sketch.node g blank).second (t := .low 3) (by decide)
  refine Scheme.grow (by omega) (Scheme.edit ?_ h)
  intro Ω _ _ k m hn hk X Y W
  constructor
  · rintro ⟨b,U,e,f,_⟩
    have u := meet_le Y W
    change 3*m ≤ meet Y W at b
    exact ⟨by omega,e,f⟩
  rintro ⟨b,e,f⟩
  exact ⟨show 3*m = meet Y W by omega,X,e,f,trivial⟩

end FracDenom.Quota
