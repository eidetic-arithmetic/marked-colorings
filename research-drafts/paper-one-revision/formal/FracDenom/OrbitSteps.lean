/-
One-site changes give exactly the transitions allowed by the
waiting-time calculation. A trace outside every interval is isolated.
-/
import FracDenom.OrbitMoves

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}

structure Rich (A : Finset (Site p)) : Prop where
  clear : Clear A
  many : p.h ≤ A.card+1

def AtMost (i : Site p) (A B : Finset (Site p)) :=
  ∀ j, j ≠ i → (j ∈ A ↔ j ∈ B)

theorem AtMost.symm (e : AtMost i A B) : AtMost i B A :=
  fun j hj => (e j hj).symm

theorem lost (hp : 2 ≤ p.h) (u : Rich A) (v : Rich B) (e : AtMost i A B)
    (ha : i ∈ A) (hb : i ∉ B) :
    A.card = p.h ∧ Fits A ∧ Fits B ∧ Change (state A) (state B) i := by
  have he : B = A.erase i := by
    ext j
    by_cases hn : j = i
    · simp [hn,hb]
    rw [mem_erase,and_iff_right hn,e _ hn]
  have hc : A.card = p.h := by
    have hh := v.many
    rw [he,card_erase_of_mem ha] at hh
    have := u.clear.bound (by omega)
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨_,ha⟩)
    omega
  obtain ⟨j,hj⟩ := u.clear.interval (by omega) hc
  have hu : Fits A := by rw [hj]; exact ⟨_,.large _⟩
  obtain ⟨k,hk,hk'⟩ := hu.rep.whole (by omega) hc
  rw [hk'] at he ha
  have hv : Fits B := by rw [he]; exact fits_erase (by omega) ha
  refine ⟨hc,hu,hv,?_⟩
  rw [hk]
  exact hv.rep.removal hp ha he

theorem AtMost.apart (e : AtMost i A B) (hp : 2 ≤ p.h) (u : Rich A) (v : Rich B)
    (hn : A ≠ B) :
    (A.card = p.h ∨ B.card = p.h) ∧ Fits A ∧ Fits B ∧ Change (state A) (state B) i := by
  by_cases hh : i ∈ A ↔ i ∈ B
  · exact (hn (Finset.ext fun j => if h : j = i then h.symm ▸ hh else e _ h)).elim
  by_cases ha : i ∈ A
  · obtain ⟨hc,hu,hv,he⟩ := lost hp u v e ha (fun hb => hh (iff_of_true ha hb))
    exact ⟨Or.inl hc,hu,hv,he⟩
  obtain ⟨hc,hu,hv,he⟩ := lost hp v u e.symm (by_contra fun hb => hh (iff_of_false ha hb)) ha
  exact ⟨Or.inr hc,hv,hu,he.reverse⟩

theorem AtMost.change (e : AtMost i A B) (hp : 2 ≤ p.h) (u : Rich A) (v : Rich B) :
    Change (state A) (state B) i := by
  by_cases h : A = B
  · rw [h]; exact .stay ..
  exact (e.apart hp u v h).2.2.2

end FracDenom.Orbit
