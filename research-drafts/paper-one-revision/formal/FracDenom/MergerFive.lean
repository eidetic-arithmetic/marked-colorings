/-
Five positions cannot be a first counterexample.
-/
import FracDenom.MergerWhole

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}
variable {D : X → Marks X I} {w a b : X}


theorem Profile.mod_two (p : Profile F x M) (h : M.src.Nonempty)
    (e : ¬Group F x M) : ModTwo F x M := by
  rcases p with ⟨q,_⟩|⟨_,u⟩
  · exact (h.ne_empty q).elim
  exact u.resolve_left e

theorem Bad.five (p : Bad U t F f) (hc : U.card = 5) : False := by
  obtain ⟨D,q⟩ := p.book
  obtain ⟨x,hx,y,hy,d,m,n,e⟩ := common_type (fun z => (D z).src = U.erase z)
    (fun z => Group F z (D z)) (by omega) (p.whole_or hc q)
  have hr := (pair_rest hx hy d).2.2
  obtain ⟨u,v,w,a,b,c,h⟩ := card_eq_three.mp (show (others U x y).card = 3 by omega)
  have pair (z) (hz : z ∈ ({u,v,w} : Finset X)) : z ≠ x ∧ z ≠ y := by
    rw [← h] at hz
    exact ⟨(mem_others.mp hz).1,(mem_others.mp hz).2.1⟩
  obtain ⟨ux,uy⟩ := pair u (by simp)
  obtain ⟨vx,vy⟩ := pair v (by simp)
  obtain ⟨wx,wy⟩ := pair w (by simp)
  have hx' : (D x).src = {u,v,w,y} := by
    rw [m,whole_erase hy d,h]
    ext z
    simp only [mem_insert,mem_singleton]
    grind
  have hy' : (D y).src = {u,w,v,x} := by
    rw [n,whole_erase hx d.symm,others_swap,h]
    ext z
    simp only [mem_insert,mem_singleton]
    grind
  by_cases g : Group F x (D x)
  · exact p.trial.conflict hx hy d (p.available hc d)
      (M:=D x) (N:=D y) (.inr ⟨by simp [hx'],by simp [hx'],g⟩)
      (.inr ⟨by simp [hy'],by simp [hy'],e.mp g⟩) uy vy ux vx a
  have px := (q x).mod_two (by simp [hx']) g
  have py := (q y).mod_two (by simp [hy']) (mt e.mpr g)
  obtain ⟨f',h₁,h₂⟩ := align_marks (D x) (D y) a b c
  exact p.excludes d (px.four (q x) hx' a b uy c vy wy h₁)
    (py.four (q y) hy' b a ux c.symm wx vx h₂)

end FracDenom.Merger
