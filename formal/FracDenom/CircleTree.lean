/-
One extra test per non-root block synchronizes the exterior portions of
all marked readings. Any tree directed toward its root suffices.
-/
import FracDenom.CircleRead

open SimpleGraph
namespace FracDenom.Rings

variable {V : Type} {F : SimpleGraph V}

def Toward (F : SimpleGraph V) (l : V → V) (r : V) : Prop :=
  ∀ v, v ≠ r → F.Adj v (l v) ∧ F.dist (l v) r < F.dist v r

theorem tree (F : SimpleGraph V) :
    ∃ l : V → V, F.Connected → ∃ r, Toward F l r := by
  classical
  by_cases hc : F.Connected
  · obtain ⟨r⟩ := hc.nonempty
    have step (v : V) : ∃ w, v ≠ r → F.Adj v w ∧ F.dist w r < F.dist v r := by
      obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist v r
      cases q with
      | nil => exact ⟨r,fun h => (h rfl).elim⟩
      | cons e p =>
        rw [Walk.length_cons] at hq
        exact ⟨_,fun _ => ⟨e,(dist_le p).trans_lt ((Nat.lt_succ_self _).trans_eq hq)⟩⟩
    choose l hl using step
    exact ⟨l,fun _ => ⟨r,hl⟩⟩
  · exact ⟨id,fun h => (hc h).elim⟩

noncomputable def parent (F : SimpleGraph V) := (tree F).choose

theorem parent_const (hc : F.Connected) {α : Type} (b : V → α)
    (hb : ∀ v, F.Adj v (parent F v) → b v = b (parent F v)) (v w : V) : b v = b w := by
  obtain ⟨r,hr⟩ := (tree F).choose_spec hc
  have he (n : ℕ) (x : V) (hx : F.dist x r ≤ n) : b x = b r := by
    induction n generalizing x with
    | zero =>
      by_cases h : x = r
      · rw [h]
      · have := (hr x h).2
        omega
    | succ n ih =>
      by_cases h : x = r
      · rw [h]
      · obtain ⟨a,hx'⟩ := hr x h
        exact (hb x a).trans (ih _ (show F.dist (parent F x) r ≤ n by unfold parent; omega))
  exact (he _ v le_rfl).trans (he _ w le_rfl).symm

end FracDenom.Rings
