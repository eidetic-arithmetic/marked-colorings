/-
Rotate all input frames. A circuit confined to the short auxiliary factor has zero winding.
-/
import FracDenom.ClockSeries

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}
variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}
variable {x : Option I → ℕ}

noncomputable def initial (h : ℕ) (D : I → ℕ) (x : Option I → ℕ) : Series h D :=
  fun k => panel 1 (x (some k))

theorem legal (hp : 3 ≤ h) (D : I → ℕ) (x : Option I → ℕ) : Legal (initial h D x) :=
  fun _ => proper_panel hp 1 _

def lengths (h : ℕ) (D : I → ℕ) : Option I → ℕ
  | none => period (h-2)
  | some k => size h (D k)

noncomputable def record (A : Extra h → Tuples h D → Prop) (x : Option I → ℕ) :=
  traceOf A (smaller h (x none)) (initial h D x)

theorem Transversal.shift (u : Transversal A) (x : Option I → ℕ) (i : Site h) :
    i ∈ record A (x+lengths h D) ↔ i+1 ∈ record A x := by
  have he : row (initial h D (x+lengths h D)) i = row (initial h D x) (i+1) :=
    funext fun k => panel_shift u.wide 1 _ _
  rw [record,record,trace_mem,trace_mem,he,Pi.add_apply,lengths,smaller_shift u.wide]

noncomputable def extraRows (A : Extra h → Tuples h D → Prop) (R : Series h D) (i : Site h) :=
  open Classical in univ.filter fun y => A y (row R i)

theorem extra_mem {y : Extra h} : y ∈ extraRows A R i ↔ A y (row R i) := by
  classical
  simp [extraRows]

theorem extra_hits (A : Extra h → Tuples h D → Prop) (C : Site h → Extra h) (R : Series h D) :
    hits (extraRows A R) C = traceOf A C R := by
  ext i
  rw [sees,trace_mem,extra_mem]

theorem Transversal.rows (u : Transversal A) (hr : Legal R) : Rows (extraRows A R) := by
  constructor
  · intro i x hx y hy hn
    exact u.blocked hn (fun k => hr k i) (extra_mem.mp hx) (extra_mem.mp hy)
  intro L hl
  rw [extra_hits]
  exact u.many hl hr

variable [DecidableEq I]

theorem record_short (A : Extra h → Tuples h D → Prop) (x : Option I → ℕ) (n : ℕ) :
    record A (x+along none n) =
      hits (extraRows A (initial h D x)) (smaller h (x none+n)) := by
  have he : initial h D (x+along none n) = initial h D x := by
    funext l; simp [initial,along]
  rw [record,he,extra_hits]
  simp [along]

theorem record_along (A : Extra h → Tuples h D → Prop) (x : Option I → ℕ) (k : I) (n : ℕ) :
    record A (x + along (some k) n) =
      long (vary A (smaller h (x none)) (initial h D x) k) 1 (x (some k)) n := by
  have he : initial h D (x+along (some k) n) =
      Function.update (initial h D x) k (panel 1 (x (some k)+n)) := by
    funext l
    by_cases hl : l = k
    · subst l; simp [initial,along]
    simp [initial,along,hl,Ne.symm hl]
  rw [record,he,traceOf]
  simp_rw [row_edit]
  simp [along,long,follow,vary]

end FracDenom.OddPal
