/-
Independent positions in a rectangle of scales and counts.
The lower bound only needs the answers inside this rectangle.
-/
import FracDenom.ShapeFolds
import FracDenom.WideClassify

open SimpleGraph Finset
namespace FracDenom.Shape
open PairTable

variable {w r L d N n : ℕ}

def pairs : Test Bool (ℕ × ℕ) :=
  fun _ G P u => entry G (P false) (P true) u.1 u.2

theorem move {G H : SimpleGraph (Fin n)} {P Q : Bool → Fin n}
    (e : Equiv.Perm (Fin n)) (a : ∀ v u, H.Adj (e v) (e u) ↔ G.Adj v u)
    (b : ∀ x, e (P x) = Q x) (z : ℕ × ℕ) (h : pairs n H Q z) : pairs n G P z := by
  obtain ⟨F,h⟩ := h
  refine ⟨F.pull e (fun ⦃v u⦄ g => (a v u).mpr g),?_⟩
  change F.joint (e (P false)) (e (P true)) = z.2
  rwa [b,b]

theorem pairs_hold : Preserved pairs := by
  intro n G H P Q e a b z
  refine ⟨move e.symm ?_ ?_ z,move e a b z⟩
  · intro v u
    simpa using (a (e.symm v) (e.symm u)).symm
  intro x
  rw [← b,Equiv.symm_apply_apply]

def box (L : ℕ) := line L ×ˢ Ioc 0 (3*L)

theorem cells (L : ℕ) : #(box L) = 3*L^2 := by
  rw [box,card_product,length]
  simp
  ring

theorem inside {u : ℕ × ℕ} : u ∈ box L ↔
    (L < u.1 ∧ u.1 ≤ 2*L) ∧ (0 < u.2 ∧ u.2 ≤ 3*L) := by
  simp [box,line]

theorem box_iff {T : Finset (ℕ × ℕ)} (h : T ⊆ box L) {u : ℕ × ℕ} (v : u ∈ box L) :
    u ∈ AddSubmonoid.closure (T : Set (ℕ × ℕ)) ↔ u ∈ T :=
  strip (AddMonoidHom.fst ℕ ℕ) (L := L) (T := (T : Set (ℕ × ℕ)))
    (fun _ f => (inside.mp (h f)).1.1) (x := u) (inside.mp v).1.1 (inside.mp v).1.2

def Fits (T : Finset (ℕ × ℕ)) (L w N : ℕ) :=
  ∃ n ≤ N, ∃ (G : SimpleGraph (Fin n)) (a b : Fin n), TreewidthLE G w ∧
    ∀ u ∈ box L, entry G a b u.1 u.2 ↔ u ∈ T

theorem rare {B : Finset (Finset (ℕ × ℕ))}
    (h : ∀ T ∈ B, T ⊆ box L ∧ Fits T L w N) : #B ≤ 2^((2*w+6)*N+1) := by
  rw [show 2*w+6 = 2*w+4+Fintype.card Bool by simp]
  apply Preserved.rare (F := pairs) pairs_hold (box L) (w := w) (N := N)
  intro T p
  obtain ⟨j,n,e,G,a,b,g,t⟩ := h T p
  exact ⟨j,n,e,G,(fun x => if x then b else a),g,t⟩

theorem hard_sets (f : 2^((2*w+6)*N+1) < #(box L).powerset) :
    ∃ T ⊆ box L, ¬ Fits T L w N := by
  by_contra! e
  exact f.not_ge (rare (w := w) (N := N) (L := L) (B := (box L).powerset)
    (fun T h => ⟨mem_powerset.mp h,e T (mem_powerset.mp h)⟩))

theorem all_bits (f : (2*w+6)*N+1 < 3*L^2) :
    ∃ T ⊆ box L, ¬ Fits T L w N := by
  apply hard_sets
  rw [card_powerset,cells]
  exact Nat.pow_lt_pow_right (by decide) f

theorem sparse_bits (u : r*2^d ≤ 3*L^2) (f : (2*w+6)*N+1 < r*d) :
    ∃ T ⊆ box L, #T = r ∧ ¬ Fits T L w N := by
  by_contra! e
  have p := rare (w := w) (N := N) (L := L) (B := (box L).powersetCard r)
    (fun T h => ⟨(mem_powersetCard.mp h).1,e T (mem_powersetCard.mp h).1
      (mem_powersetCard.mp h).2⟩)
  have a := many (box L) (r := r) (d := d) (by rwa [cells])
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) f).not_ge (a.trans p)

end FracDenom.Shape
