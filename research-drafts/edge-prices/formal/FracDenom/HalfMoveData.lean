/-
Splitting names outside the marks and their common neighborhood.
-/
import FracDenom.NeighborhoodJump

open Finset SimpleGraph
namespace FracDenom.HalfMove

open scoped Classical
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n z j k m : ℕ}

variable [DecidableEq Ω] {f : Fold G Ω s} {T E H : Finset Ω}


def Available (f : Fold G Ω s) (a b : V) (T : Finset Ω) :=
  Disjoint T (f.colors a) ∧ Disjoint T (f.colors b) ∧
    ∀ v, G.Adj a v → G.Adj b v → Disjoint T (f.colors v)

structure Data (f : Fold G Ω s) (a b : V) (T E H : Finset Ω) (m : ℕ) : Prop where
  distinct : a ≠ b
  missing : ¬ G.Adj a b
  outside : Available f a b T
  left : E ⊆ f.colors a ∩ f.colors b
  right : H ⊆ f.colors a ∩ f.colors b
  apart : Disjoint E H
  first : #E = #T+m
  second : #H = #T

theorem select (u : a ≠ b) (e : ¬ G.Adj a b) (v : Available f a b T)
    (l : 2*#T+m ≤ f.joint a b) : ∃ E H, Data f a b T E H m := by
  unfold Fold.joint at l
  obtain ⟨E,p,g⟩ := exists_subset_card_eq
    (show #T+m ≤ #(f.colors a ∩ f.colors b) by omega)
  obtain ⟨H,q,t⟩ := exists_subset_card_eq
    (show #T ≤ #((f.colors a ∩ f.colors b) \ E) by rw [card_sdiff_of_subset p]; omega)
  exact ⟨E,H,u,e,v,p,q.trans sdiff_subset,(sdiff_disjoint.mono_left q).symm,g,t⟩

noncomputable def kept (f : Fold G Ω s) (a b : V) (T E H : Finset Ω) (v : V) :=
  if v = a then (f.colors a \ E) ∪ T else if v = b then f.colors b \ H
    else if G.Adj a v then f.colors v \ T else f.colors v

noncomputable def bonus (f : Fold G Ω s) (a b : V) (T : Finset Ω) (v : V) : Finset T :=
  if v = b then univ else if G.Adj a v then (f.colors v).subtype (· ∈ T) else ∅

noncomputable def single (a : V) (m : ℕ) (v : V) : Finset (Fin m) :=
  if v = a then univ else ∅

end FracDenom.HalfMove
