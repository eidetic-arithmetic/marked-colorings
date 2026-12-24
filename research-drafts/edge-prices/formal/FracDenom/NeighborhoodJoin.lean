/-
An integral inequality for a single new edge from any observed overlap.
-/
import FracDenom.NeighborhoodBalance

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}


theorem realign (ne : x ≠ y) (p : pairCount G x y s n z) (l : 2*s ≤ n)
    (k : HasFold (core G x y) (s*z) m) :
    HasFold (G ⊔ edge x y) (length n s*s) (length n s*n + z*(n-z) + m) := by
  have v := small_count p
  have b := split_loss ne (repeat_count p (length n s-z)) (loss_eq v l)
  have h := (((b.add ((cover_left p ne).mult z)).add ((cover_right p ne).mult z)).add
    (core_cover k))
  change Serves _ (remainingNeed G x y s n z) _ at h
  have a : (length n s-z)*n + z*n = length n s*n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by unfold length; omega)]
  rw [equalize ne G v l,add_right_comm _ (z*(n-z)),a] at h
  exact constant.mp h

theorem price_bound [Fintype V] (ne : x ≠ y) (p : pairCount G x y s n z) (l : 2*s ≤ n) :
    foldPrice (G ⊔ edge x y) (length n s*s) ≤
      length n s*n + z*(n-z) + foldPrice (core G x y) (s*z) :=
  (realign ne p l (foldPrice.has _ _)).bound

end FracDenom.Neighborhood
