/-
The same triangular rule evaluates a binary coefficient on
all palette sizes. It is enough to fill at the floor of the
input threshold and the ceiling of the affine expression.
-/
import FracDenom.CeilResidue

namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {p q B c r h i r' t n : ℕ}

def evaluate (p q B c r : ℕ) : Rule :=
  ⟨fun s m X Y Z => if s then
    ∃ a v, a ≤ m ∧ v ≤ m ∧ AtFloor p q m a ∧ Round p q B c r m a v ∧
      meet X Y = m+a ∧ meet X Z = m+v
  else
    ∀ a, m+a ≤ meet X Y → Due p q B c r m a (meet X Z)⟩

theorem begin_rule : Sketch (evaluate p q 1 0 0) 1 := by
  refine Scheme.edit ?_ (blank.first (t := .low 1) (by decide))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨f,_⟩ a _
    have e : m ≤ meet X Z := by simpa using (show 1*m ≤ meet X Z from f)
    simpa [Due] using Nat.mul_le_mul_left q e
  rintro ⟨a,v,_,_,_,b,_,e⟩
  have g : q*v < q := by simpa using b.2
  have : v = 0 := by
    by_contra t
    have := Nat.mul_le_mul_left q (show 1 ≤ v by omega)
    omega
  exact ⟨show 1*m = meet X Z by omega,trivial⟩

theorem next_rule (hq : 0 < q) (hc : c < B) (hr : r < q) (d : Valid h i)
    (e : r+i*q+h*p = 2*r'+q) (s : Sketch (evaluate p q B c r) n) :
    Sketch (evaluate p q (2*B) (c+h*B) r') (n+90) := by
  refine Scheme.edit ?_ (calc_rule d s)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · intro g a l
    obtain ⟨V,U,f,t,y⟩ := calc_le hn hk d l g
    exact due_step e (t a f) y
  rintro ⟨a,v,ha,hv,f,y,u,w⟩
  obtain ⟨b,hb,x⟩ := exists_round hq hc hr f
  exact calc_fill hn hk d ha hb hv u w (round_step e x y)
    (fun _ z => ⟨a,b,ha,hb,f,x,u,z⟩)

theorem multiply (hp : p ≤ q) (hc : c < 2^t) (hr : r < q)
    (s : Aligned p q (2^t) c r) : Sketch (evaluate p q (2^t) c r) (1+90*t) := by
  induction t generalizing c r with
  | zero =>
    rw [pow_zero] at *
    have : c = 0 := by omega
    subst c
    rw [zero_residue hr s]
    exact begin_rule
  | succ t ih =>
    rw [pow_succ'] at *
    obtain ⟨d,h,hd,hh,rfl⟩ := split_binary hc
    obtain ⟨v,i,hv,b,e⟩ := split_residue hp hr hh
    have u := ih hd hv (previous s e)
    exact (next_rule (by omega) hd hv b e u).grow (by omega)

end FracDenom.Rounded
