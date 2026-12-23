/-
Two distinct copies balance a loss while saving one surplus at a prescribed third position.
-/
import FracDenom.OrbitSupply

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}
variable {f g c : I → ℕ} {n' : ℕ}


def owe (s : ℕ) (k i : I) := if k = i then s-1 else s+1
def save (s : ℕ) (k i : I) := if k = i then s+1 else s

theorem single (p : Band) (D : I → ℕ) (E : Finset ℕ) (k : I) :
    Supply p D E (fold p (D k)) (size p (D k)) (owe (fold p (D k)) k) := by
  refine ⟨Name p (D k),inferInstance,largeAt k,(ZMod.card _).le,
    fun _ _ h => h.2.2.1 k,fun X => (X.2 k).property.ge,?_⟩
  intro w
  rw [largeAt,owe]
  split_ifs
  · have := lose_size p (D k)
    omega
  exact (gain_size p (D k)).ge

theorem slack (p : Band) (D : I → ℕ) (E : Finset ℕ) (k : I) :
    HasFold (trial p D E) (fold p (D k)) (size p (D k)+1) := by
  have hh := (single p D E k).join (bonus p D E)
    (c := fun _ => fold p (D k)) (fun i => by unfold owe; split <;> omega)
  rw [add_zero] at hh
  exact hh.sufficient fun _ => le_rfl

theorem opening (D : I → ℕ) (E : Finset ℕ) (k : I) (hs : s < p.m) (hn : p.q*s < p.h*n) :
    Supply p D E s n (save s k) := by
  refine ⟨ZMod (budget p s),inferInstance,smallAt s,?_,fun _ _ h => h.2.2.2 s hs,?_,?_⟩
  · rw [ZMod.card]; exact fits.mpr hn
  · rintro ⟨x,X⟩
    rw [smallAt,full_offer]
  intro w
  rw [smallAt,full_extraOffer,save]
  split <;> omega

theorem cancel_saved (h : Supply p D E s n (owe s k)) (he : l ≠ k)
    (hu : Supply p D E t n' (save t k)) : Supply p D E (s+t) (n+n') (save (s+t) l) := by
  apply h.join hu
  intro i
  unfold save owe
  split_ifs <;> first | omega | solve_by_elim | grind

theorem cancel_other {r' : I} (h : Supply p D E s n (owe s k)) (he : l ≠ k)
    (hu : Supply p D E t n' (owe t r')) (hk : k ≠ r') (hl : l ≠ r') :
    Supply p D E (s+t) (n+n') (save (s+t) l) := by
  apply h.join hu
  intro i
  unfold save owe
  split_ifs <;> first | omega | grind

end FracDenom.Orbit
