/-
Compare one signed transform row with a disjoint event.
-/
import FracDenom.RadixSum
import FracDenom.RadixPositive

namespace FracDenom.Radix.Grid
open Branch

variable {A B : Type} {n s d e c : ℕ} (G : Grid A n)

def equal (X T : Test (Input A B)) (i : Place n) : Rule (Input A B) :=
  fun _ σ => tally σ (fun a => T a ∨ G.minus X i a) = tally σ (G.plus X i)

theorem compile_row {X T : Test (Input A B)} (hx : Local d X) (ht : Local e T)
    (hc : e+(d+2) ≤ c) (i : Place n) :
    Compiles c (2*budget c) (G.equal X T i) :=
  ((ht.or (G.local_minus hx i)).small hc).equal ((G.local_plus hx i).small (by omega))

variable {G} {σ : Fin s → Input A B → Bool}

theorem equal_iff (h : G.Legal B s σ) (X T : Test (Input A B))
    (hd : ∀ x, T (σ x) → ¬ X (σ x)) (i : Place n) :
    G.equal X T i s σ ↔ G.transform (fun j => ↑(G.counts σ X j)) i = ↑(tally σ T) := by
  unfold equal
  rw [tally_or σ _ _ (fun x ht hm => hd x ht hm.1),← difference h X i]
  omega

end FracDenom.Radix.Grid
