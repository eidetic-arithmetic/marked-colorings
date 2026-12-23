/-
A lower bound can serve as a cost. It is necessary on every
palette. We need the converse only on specified scales.
-/
import FracDenom.CeilGraph

namespace FracDenom.Quota
open Balance Petal Halves Excess Rounded

abbrev Scales := ℕ → Prop
abbrev Count := ℕ → ℕ

def Cost (A : Scales) (f : Count) (n : ℕ) :=
  ∃ P : Rule, Sketch P n ∧ ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ},
    Fintype.card Ω = 8*m → k = 3*m → ∀ X Y Z : State Ω k,
    (P.holds false m X Y Z → f m ≤ meet X Y) ∧
    (A m → f m ≤ meet X Y → P.holds true m X Y Z)

variable {A B : Scales} {n l q x t : ℕ} {f g h : Count}

theorem Cost.grow (c : Cost A f n) (hn : n ≤ l) : Cost A f l := by
  obtain ⟨P,p,r⟩ := c
  exact ⟨P,p.grow hn,r⟩

theorem Cost.restrict (c : Cost A f n) (e : ∀ m, B m → A m) : Cost B f n := by
  obtain ⟨P,p,r⟩ := c
  refine ⟨P,p,?_⟩
  intro Ω _ _ k m hn hk X Y Z
  exact ⟨(r hn hk X Y Z).1,fun a => (r hn hk X Y Z).2 (e _ a)⟩

theorem zero (A : Scales) : Cost A (fun _ => 0) 0 := by
  refine ⟨idle,blank,?_⟩
  intro Ω _ _ k m hn hk X Y Z
  exact ⟨fun _ => Nat.zero_le _,fun _ _ => trivial⟩

theorem term (A : Scales) (hq : 0 < q) (hx : x ≤ 3*q) (ht : q ≤ 2^t) :
    Cost A (height q x) (29+90*t) := by
  obtain ⟨P,p,r⟩ := threshold hq ht hx
  refine ⟨P,p,?_⟩
  intro Ω _ _ k m hn hk X Y Z
  exact ⟨(r hn hk X Y Z).1,fun _ => (r hn hk X Y Z).2⟩

theorem Cost.up (c : Cost A f n) : Cost A (fun m => f m + m) (n+8) := by
  obtain ⟨R,r,h⟩ := c
  have a := (r.turn.second (t := .edge) (by decide)).node blank blank
  have b := (blank.first (t := .edge) (by decide)).second (t := .edge) (by decide)
  have c := (b.node a.turn.swap blank).first (t := .edge) (by decide)
  have g := (c.second (t := .edge) (by decide)).node blank blank
  refine ⟨_,g.grow (by omega),?_⟩
  intro Ω _ _ k m hn hk P Q T
  constructor
  · rintro ⟨U,⟨qu,pu,W,⟨qw,pw,_⟩,⟨V,⟨wv,u⟩,_,_⟩,_⟩,_,_⟩
    have j : Dyad.Shift U V W P Q := ⟨sym _ _ pu,sym _ _ qu,sym _ _ pw,sym _ _ qw,wv⟩
    have z := j.bound (a := m) (e := 0) (by omega) (by omega)
    exact (Nat.add_le_add_right ((h hn hk U V W).1 u) _).trans z
  intro hm v
  obtain ⟨U,V,W,e,j⟩ := raise_lists hn hk P Q v
  exact ⟨U,⟨sym _ _ j.ad,sym _ _ j.ac,W,⟨sym _ _ j.cd,sym _ _ j.cc,trivial⟩,
    ⟨V,⟨j.cb,(h hn hk U V W).2 hm e.ge⟩,trivial,trivial⟩,trivial⟩,trivial,trivial⟩

theorem Cost.series (c : Cost A f n) (d : Cost A g l)
    (hs : ∀ m, h m + 3*m ≤ f m + g m)
    (hf : ∀ m, A m → f m ≤ 3*m ∧ g m ≤ 3*m ∧ f m + g m = h m + 3*m) :
    Cost A h (n+l+1) := by
  obtain ⟨P,p,c⟩ := c
  obtain ⟨Q,r,d⟩ := d
  refine ⟨_,p.turn.node blank r.turn,?_⟩
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,u,_,v⟩
    have a := (c hn hk X W Y).1 u
    have b := (d hn hk Y W Z).1 v
    have e := Dyad.triangle X W Y
    rw [meet_comm Y W] at b
    have := hs m
    omega
  intro e t
  obtain ⟨a,b,j⟩ := hf m e
  obtain ⟨W,u,v⟩ := Balance.middle (q := false) (a.trans_eq hk.symm) (b.trans_eq hk.symm)
    (show f m + g m = h m + k by omega) X Y t
  exact ⟨W,(c hn hk X W Y).2 e u,trivial,(d hn hk Y W Z).2 e v⟩

theorem Cost.add (c : Cost A f n) (d : Cost A g l)
    (hf : ∀ m, A m → f m ≤ 2*m) (hg : ∀ m, A m → g m ≤ m) :
    Cost A (fun m => f m + g m) (n+l+25) := by
  refine (Cost.series (h := fun m => f m + g m) c.up d.up.up (fun m => by omega)
    (fun m a => ?_)).grow (by omega)
  have := hf m a
  have := hg m a
  omega

end FracDenom.Quota
