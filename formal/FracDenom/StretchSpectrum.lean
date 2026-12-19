/-
Two integral laws for all odd subdivisions, with constants
depending only on the cycle rank and the number of marks.
-/
import FracDenom.StretchDecompose

open Finset SimpleGraph
namespace FracDenom.Stretch
open Tables

variable {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {G : SimpleGraph V} [Fintype G.edgeSet] {a : M → V} {r t u d D N : ℕ}
    {z y : Record M}

theorem assemble (ht : Odd t) (hu : Odd u) (hy : RecordAt G a t d y)
    {q : Record M} (hq : Frame G a D 0 q) (he : t*d+D = u*d) :
    RecordAt G a u d (y+q) :=
  Frame.fill hu (by simpa only [he,add_zero] using (hy.read ht).add hq)

theorem criterion (h : G.Connected) (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (ht : Odd t) (hu : Odd u)
    (hb : buffer r (Fintype.card M) + small r (Fintype.card M)*d ≤ t*d)
    (he : t*d+N*period r (Fintype.card M) = u*d) :
    RecordAt G a u d z ↔
      ∃ y : Record M, ∃ f : Fin N → Record M, z = y + ∑ i, f i ∧ RecordAt G a t d y ∧
        ∀ i, Frame G a (period r (Fintype.card M)) 0 (f i) := by
  constructor
  · intro hz
    obtain ⟨y,f,hf,hy,hh⟩ := decompose h hr (Nat.le_mul_of_pos_left d hu.pos)
      (at_price hu d) (at_price ht d) (hz.read hu) he hb
    exact ⟨y,f,hf,Frame.fill ht hy,hh⟩
  rintro ⟨y,f,rfl,hy,hh⟩
  exact assemble ht hu hy (Frame.sum hh) he

theorem integer (h : G.Connected) (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (ht : Odd t) (hu : Odd u) (hl : t ≤ u) (hd : 0 < d)
    (hb : onset r (Fintype.card M) ≤ t)
    (he : period r (Fintype.card M) ∣ (u-t)*d) :
    RecordAt G a u d z ↔
      ∃ y : Record M, ∃ f : Fin ((u-t)*d/period r (Fintype.card M)) → Record M,
        z = y + ∑ i, f i ∧ RecordAt G a t d y ∧
        ∀ i, Frame G a (period r (Fintype.card M)) 0 (f i) := by
  apply criterion h hr ht hu
  · refine le_trans ?_ (Nat.mul_le_mul_right d hb)
    rw [onset,add_mul,add_comm]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _
  rw [mul_comm (_ / _),Nat.mul_div_cancel' he,← add_mul,Nat.add_sub_of_le hl]

theorem later (h : G.Connected) (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (ht : Odd t) (hd : 0 < d) (hb : onset r (Fintype.card M) ≤ t) :
    RecordAt G a (t+period r (Fintype.card M)) d z ↔
      ∃ y : Record M, ∃ f : Fin d → Record M,
        z = y + ∑ i, f i ∧ RecordAt G a t d y ∧
        ∀ i, Frame G a (period r (Fintype.card M)) 0 (f i) := by
  refine criterion h hr ht (ht.add_even (period_even ..)) ?_ ?_
  · refine le_trans ?_ (Nat.mul_le_mul_right d hb)
    rw [onset,add_mul,add_comm]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _
  rw [add_mul,mul_comm d]

theorem replicate (h : G.Connected) (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (ht : Odd t) (hu : Odd u) (hl : t ≤ u) (hd : 0 < d)
    (hb : small r (Fintype.card M) < t) (hz : RecordAt G a u d z) :
    ∃ y : Record M, ∃ f : Fin ((u-t)*d) → Record M,
      period r (Fintype.card M) • z = y + ∑ i, f i ∧
      RecordAt G a t (period r (Fintype.card M)*d) y ∧
      ∀ i, Frame G a (period r (Fintype.card M)) 0 (f i) := by
  let P := period r (Fintype.card M)
  have hh := (hz.read hu).copies P
  rw [Nat.mul_left_comm P u] at hh
  apply (criterion h hr ht hu _ _).mp (Frame.fill hu hh)
  · refine le_trans ?_ (Nat.mul_le_mul_right (P*d) (show small r (Fintype.card M)+1 ≤ t from hb))
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add_left ((buffer_le ..).trans (Nat.le_mul_of_pos_right _ hd)) _
  rw [mul_assoc (u-t),mul_comm d,← add_mul,Nat.add_sub_of_le hl]

end FracDenom.Stretch
