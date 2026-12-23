/-
A mark outside a bound pair is free to restore the old maximum.
-/
import FracDenom.MergerInfluence

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


omit [Fintype X] [Fintype I] [Fintype Ω] in
theorem pin_turn (f : Frame X I) (σ τ : Equiv.Perm I) (a : z ≠ x) (b : z ≠ y) :
    pin (turn f {z} τ) x y σ = turn (pin f x y σ) {z} τ := by
  funext u
  by_cases h : u=y <;> simp [pin,turn,h,a.symm,b.symm]

theorem Profile.survives (p : Profile F z M) (hc : 3 ≤ Fintype.card I)
    (a : z ≠ x) (b : z ≠ y) (d : x ≠ y) (n : M.src ≠ {x,y}) (σ : Equiv.Perm I) :
    peak F z ≤ peak (joinAt F x y σ) z := by
  let f : Frame X I := fun _ => Equiv.refl I
  have done (g : Frame X I) (e : one F z (pin g x y σ) = peak F z) :
      peak F z ≤ peak (joinAt F x y σ) z := by
    have hb := below (joinAt F x y σ) z g
    rw [bind_other F g a b,e] at hb
    exact hb
  by_cases h : Loss F z (pin f x y σ)
  · have hs : ¬ M.src ⊆ {x,y} := by
      intro sub
      apply n
      apply eq_of_subset_of_card_le sub
      simpa [d] using p.two h
    obtain ⟨u,hu,hn⟩ := not_subset.mp hs
    simp only [mem_insert,mem_singleton,not_or] at hn
    let i := place M (pin f x y σ) u
    obtain ⟨j,hj,_⟩ := third hc i i
    apply done (turn f {u} (Equiv.swap i j))
    rw [pin_turn _ _ _ hn.1 hn.2]
    apply p.escape hu h
    change (Equiv.swap i j).symm i ≠ i
    simpa using hj
  exact done f (not_loss.mp h)

def Book (F : (X → I) → Finset Ω) (D : X → Marks X I) := ∀ x, Profile F x (D x)

variable {D : X → Marks X I}

theorem System.book (p : System U t F) : ∃ D, Book F D := Classical.axiomOfChoice p.profile

theorem Book.free (q : Book F D) (p : System U t F) (d : x ≠ y)
    (a : ∀ z ∈ others U x y, (D z).src ≠ {x,y}) :
    Available F U x y := by
  intro z hz
  obtain ⟨h,g,_⟩ := mem_others.mp hz
  exact (q z).survives p.size h g d (a z hz)

end FracDenom.Merger
