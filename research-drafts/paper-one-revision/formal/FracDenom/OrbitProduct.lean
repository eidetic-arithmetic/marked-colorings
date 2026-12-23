/-
Rotate all coordinates, including the circular window.
-/
import FracDenom.OrbitSeries

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}

noncomputable def initial (p : Band) (D : I → ℕ) (x : Option I → ℕ) : Series p D :=
  fun k => panel 1 (x (some k))

theorem legal (hp : 2 ≤ p.h) (D : I → ℕ) (x : Option I → ℕ) : Legal (initial p D x) :=
  fun _ => proper_panel hp 1 _

def lengths (p : Band) (D : I → ℕ) : Option I → ℕ
  | none => p.n
  | some k => size p (D k)

noncomputable def record (A : Extra p → Tuples p D → Prop) (x : Option I → ℕ) :=
  traceOf A (pivot p (x none)) (initial p D x)

theorem Transversal.shift (u : Transversal A) (x : Option I → ℕ) (i : Site p) :
    i ∈ record A (x+lengths p D) ↔ i+1 ∈ record A x := by
  have he : row (initial p D (x+lengths p D)) i = row (initial p D x) (i+1) :=
    funext fun k => panel_shift u.wide 1 _ _
  rw [record,record,trace_mem,trace_mem,he,Pi.add_apply,lengths,rotation p]

noncomputable def extraRows (A : Extra p → Tuples p D → Prop) (R : Series p D) (i : Site p) :=
  open Classical in univ.filter fun y => A y (row R i)

theorem extra_mem {y : Extra p} : y ∈ extraRows A R i ↔ A y (row R i) := by
  classical
  simp [extraRows]

theorem extra_hits (A : Extra p → Tuples p D → Prop) (C : Site p → Extra p) (R : Series p D) :
    hits (extraRows A R) C = traceOf A C R := by
  ext i
  rw [sees,trace_mem,extra_mem]

theorem Transversal.rows (u : Transversal A) (hr : Legal R) : Rows (extraRows A R) := by
  constructor
  · intro i j h x hx y hy hn
    exact u.blocked hn (fun k => hr k h) (extra_mem.mp hx) (extra_mem.mp hy)
  intro L hl
  rw [extra_hits]
  exact u.many hl hr

variable [DecidableEq I]

theorem record_short (A : Extra p → Tuples p D → Prop) (x : Option I → ℕ) (n : ℕ) :
    record A (x+along none n) =
      hits (extraRows A (initial p D x)) (pivot p (x none+n)) := by
  have he : initial p D (x+along none n) = initial p D x := by
    funext l; simp [initial,along]
  rw [record,he,extra_hits]
  simp [along]

theorem record_along (A : Extra p → Tuples p D → Prop) (x : Option I → ℕ) (k : I) (n : ℕ) :
    record A (x + along (some k) n) =
      long (vary A (pivot p (x none)) (initial p D x) k) 1 (x (some k)) n := by
  have he : initial p D (x+along (some k) n) =
      Function.update (initial p D x) k (panel 1 (x (some k)+n)) := by
    funext l
    by_cases hl : l = k
    · subst l; simp [initial,along]
    simp [initial,along,hl,Ne.symm hl]
  rw [record,he,traceOf]
  simp_rw [row_edit]
  simp [along,long,follow,vary]

end FracDenom.Orbit
