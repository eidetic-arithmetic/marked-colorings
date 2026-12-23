/-
At every frame and in each factor, at most one block lies below another.
-/
import FracDenom.WholeLow

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger
variable (p : Color I t κ m L) (q : Packing κ m g v)
include p q

noncomputable def orient (f : Frame U I) (x y z : U)
    (σ τ υ : Equiv.Perm I) (w : U) : Equiv.Perm I :=
  if w = x then σ.trans (f w) else if w = y then τ.trans (f w) else
    if w = z then υ.trans (f w) else f w

theorem no_two_low (h : g x = g z) (k : g y = g z) (d : x ≠ y)
    (l : TwoLow (cube L v) x y z f n) : False := by
  have e : x ≠ z := fun a => l.2.2.ne (l.1.symm.trans (by rw [a]))
  have u : y ≠ z := fun a => l.2.2.ne (l.2.1.symm.trans (by rw [a]))
  obtain ⟨o,w⟩ := pin p q h k d l
  let F := orient f x y z
  have ax (σ τ υ) : col v (F σ τ υ) x = col v f x ∘ σ := by
    funext i; simp [col,F,orient]
  have ay (σ τ υ) : col v (F σ τ υ) y = col v f y ∘ τ := by
    funext i; simp [col,F,orient,d.symm]
  have az (σ τ υ) : col v (F σ τ υ) z = col v f z ∘ υ := by
    funext i; simp [col,F,orient,e.symm,u.symm]
  let G := fun σ τ υ => rows v (F σ τ υ)
  refine Panels.forbid (k:=g z) (n:=n) p o (col v f x) (col v f y) (col v f z) G ?_ ?_ ?_
  · intro σ τ υ p'
    rw [← ax σ τ υ,← ay σ τ υ,← az σ τ υ]
    obtain ⟨a,b,c⟩ := w (F σ τ υ) (fun i b1 b2 b3 => by simp [F,orient,b1,b2,b3])
      (by simp [F,orient,e.symm,u.symm,p'])
    rw [q.one] at a b c
    exact ⟨q.board _,q.at_key _ h,q.at_key _ k,q.path _ _,q.apart _ d,q.apart _ e,
      q.apart _ u,a,b,c⟩
  · intro σ τ υ _
    have j := q.fix (x:=x) (y:=z) (f':=F σ τ υ) (f:=F (Equiv.refl _) τ (Equiv.refl _))
      (fun i a b => by simp [F,orient,a,b])
    rw [ax,az,ax,az] at j
    exact j
  intro σ τ υ _
  have j := q.fix (x:=y) (y:=z) (f':=F σ τ υ) (f:=F σ (Equiv.refl _) (Equiv.refl _))
    (fun i a b => by simp [F,orient,a,b])
  rw [ay,az,ay,az] at j
  exact j

theorem unique_low (h : g x = g z) (k : g y = g z)
    (a : one (cube L v) x f < one (cube L v) z f)
    (b : one (cube L v) y f < one (cube L v) z f) : x = y := by
  by_contra d
  have := gap p q h.symm f
  have := gap p q k.symm f
  exact no_two_low p q h k d (f:=f) (n:=one (cube L v) x f) ⟨rfl,by omega,a⟩

end FracDenom.Whole
