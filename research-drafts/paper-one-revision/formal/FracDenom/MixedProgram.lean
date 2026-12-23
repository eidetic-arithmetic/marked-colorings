/-
One graph with all settings of a matching. Impose arbitrary
independent tests and an entire family of additive tables
simultaneously. At an overlap both conditions apply.
-/
import FracDenom.MixedKeys
import FracDenom.MixedLine

open Finset SimpleGraph
namespace FracDenom.Mixed
open Rings Low Swing Interpolation
open Tables (Directions Family)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {p k : ℕ} {E : Finset ℕ} {f : ℕ → ℕ} {R : Policy f I J} {D : Family J I}

def policy (p k : ℕ) (D : Family J I) (E : Finset ℕ) (R : Policy f I J) : Policy f I J :=
  fun A s X => (s ∈ E → R A s X) ∧ line p k f (D A) s X

theorem offer (h : Ratio p k) (hf : Price f) (hl : ∀ s, p*s ≤ k*f s)
    (hm : Antitone D) (hd : Directions p k (D univ))
    (he : ∀ t ∈ E, Price (bump f t)) (hr : Coherent E R) :
    Offers f (table (policy p k D E R)) := by
  let Q : Interpolation.Record f (Board I J) := fun s X => table R s (X ∘ some)
  have hq : ∀ t ∈ E, Invariant (Q t) :=
    fun t ht X hx r => hr.invariant t ht _ hx r
  have hb := Low.scale hf h hl
  have hu := Low.finite hb he hq
  have hw := Mixed.filter h hl (H := joint p k D) (fun _ hz => hz.1) (covers hm hd)
  apply (hu.filter hw).thin hb (Option.some_injective (Sites I J))
  intro s X
  refine and_congr Iff.rfl ?_
  exact forall_congr' fun t => forall_congr' fun hs => forall_congr' fun hn =>
    read hm X hs hn

omit [Fintype J] [DecidableEq J] in
theorem zero (h : Ratio p k) (A : Finset J) (X : I → Palette (f 0) 0) :
    line p k f (D A) 0 X := by
  intro t ht hn
  have hz := (Nat.mul_eq_zero.mp ht.symm).resolve_left h.den.ne'
  have hv : Tables.Valid p k (t,Tables.data (lists X)) :=
    ⟨(Tables.data_total (lists X)).trans ((Fintype.card_fin _).trans hn),
      fun i => (Tables.data_count (lists X) i).trans ((X i).property.trans ht)⟩
  rw [hv.zero hz]
  exact (D A).zero_mem

theorem build (h : Ratio p k) (hf : Price f) (hl : ∀ s, p*s ≤ k*f s)
    (hm : Antitone D) (hd : Directions p k (D univ))
    (he : ∀ t ∈ E, Price (bump f t)) (hr : Coherent E R) :
    Program f (policy p k D E R) := by
  have hb := Low.scale hf h hl
  refine run hb (offer h hf hl hm hd he hr) ?_ ?_
  · intro A B e s X hx
    exact ⟨fun hs => (hr s hs).2 e _ (hx.1 hs),fun t ht hn => hm e (hx.2 t ht hn)⟩
  · intro A X
    refine ⟨fun h0 => ?_,zero h A X⟩
    have hu : Low.Input f k 0 := ⟨hb,he _ h0⟩
    exact (Nat.lt_irrefl _ hu.pos_fold).elim

end FracDenom.Mixed
