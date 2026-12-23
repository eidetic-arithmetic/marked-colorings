/-
A change to a small input list leaves at most j members of X
on that side. The previous output lies entirely in the union of
the small side and the new output, losing at most those j.
-/
import FracDenom.PetalCarry

namespace FracDenom.Petal
open Balance Excess Halves

variable {Ω : Type} [DecidableEq Ω] {m k j a b n : ℕ}
    {X Y V W Z U : State Ω k} {P : Rule}

def replaceInput (P : Rule) := node (lower 2 1 2) P.turn idle

def subtract (P : Rule) := side₂₃ .edge
  (node (side₂₃ (.low 1) (replaceInput P)) (side₂₃ (.low 2) idle) idle)

def step (P : Rule) := via (node (upper 2 1 0) (subtract P).turn idle) line

theorem replace_rule (p : Sketch P n) : Sketch (replaceInput P) (n+6) :=
  ((low (by decide) rfl).node p.turn blank).grow (by omega)

theorem subtract_rule (p : Sketch P n) : Sketch (subtract P) (n+10) :=
  (Scheme.node ((replace_rule p).second (by decide)) (blank.second (by decide))
    blank).second (by decide)

theorem step_rule (p : Sketch P n) : Sketch (step P) (n+40) :=
  (((high (by decide) rfl).node (subtract_rule p).turn blank).via line_rule).grow (by omega)

theorem replace_le (h : (replaceInput (carry a b)).holds false m X V U)
    (e : m = (a+1)*j) (hv : meet X V ≤ j) :
    m+b*j ≤ meet X U := by
  obtain ⟨Y,⟨_,s,_⟩,p,_⟩ := h
  change 2*m ≤ meet X V + meet X Y at s
  have := offset a j
  exact p j e (by omega)

theorem subtract_le (hk : k = 3*m) (h : (subtract (carry a (b+1))).holds false m X V W)
    (e : m = (a+1)*j) (hv : meet X V ≤ j) :
    m+b*j ≤ meet X W := by
  obtain ⟨d,U,⟨u,p⟩,⟨v,_⟩,_⟩ := h
  have f := replace_le p e hv
  have g := covered (A := X) (H := U) d (show 1*m+2*m = k by omega) (by
    rw [meet_comm]; exact u) (by rw [meet_comm]; exact v) (le_refl _)
  rw [meet_comm U X] at g
  rw [offset] at f
  omega

theorem step_le (hk : k = 3*m) (p : (step (carry a (b+1))).holds false m X Y Z)
    (e : m = (a+1)*j) (h : m+a*j ≤ meet X Y) :
    m+b*j ≤ meet X Z := by
  obtain ⟨W,⟨V,⟨_,u,_⟩,g,_⟩,l,_⟩ := p
  change meet X Y + meet X V ≤ 2*m at u
  have := offset a j
  exact (subtract_le hk g e (by omega)).trans l.1

theorem subtract_fill (hk : k = 3*m) (e : m = (a+1)*j)
    (hy : meet X Y = m+a*j) (hv : meet X V = j) (hw : meet X W = m+b*j)
    (hb : b ≤ a) (d : apart Y V) (g : apart V W) :
    (subtract (carry a (b+1))).holds true m X V W := by
  have := offset a j
  have hu := Nat.mul_le_mul_right j hb
  obtain ⟨U,u,v,q⟩ := cover_fill (A := X) g
    (show 1*m+2*m = k by omega) (by omega) (by omega)
  rw [meet_comm U X] at q
  have hU : meet X U = m+(b+1)*j := by rw [offset]; omega
  refine ⟨g,U,⟨(meet_comm V U).trans u |>.symm,?_⟩,
    ⟨(meet_comm W U).trans v |>.symm,trivial⟩,trivial⟩
  exact ⟨Y,⟨sym _ _ d,show 2*m = meet X V + meet X Y by omega,fun _ => by omega⟩,
    ⟨j,e,hy,hU⟩,trivial⟩

theorem decrement (p : Sketch (carry a (b+1)) n) (hb : b < a) :
    Sketch (carry a b) (n+40) := by
  refine Scheme.edit ?_ (step_rule p)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · exact fun h j e s => step_le hk h e s
  rintro ⟨j,e,hy,hz⟩
  have := offset a j
  have hu := Nat.mul_le_mul_right j hb.le
  obtain ⟨V,d,hv⟩ := neighbor hn hk X Y (v := j) (by omega) (by omega)
  obtain ⟨W,g,hw⟩ := neighbor hn hk X V (v := m+b*j) (by omega) (by omega)
  have t := subtract_fill hk e hy hv hw hb.le d g
  exact ⟨W,⟨V,⟨d,show meet X Y + meet X V = 2*m by omega,fun _ => by omega⟩,t,trivial⟩,
    ⟨hw.trans hz.symm,fun _ => by omega⟩,trivial⟩

end FracDenom.Petal
