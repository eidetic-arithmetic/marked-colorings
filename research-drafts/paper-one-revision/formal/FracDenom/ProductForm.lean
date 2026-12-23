/-
Linear observations of the full distribution distinguish the
multiplicity of each projection, over both naturals and reals.
-/
import FracDenom.ProductStack

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I Ω R : Type} [Fintype I] [DecidableEq I] {p k t : ℕ} {P : I → Layer p k}

def column (z : Name P) : Finset (Point P) := univ.filter (shows z)

@[simp] lemma mem_column {v : Point P} {z : Name P} : v ∈ column z ↔ shows z v := by simp [column]

theorem column_injective (h : Ratio p k) : Function.Injective (column (P := P)) := by
  intro a b e
  apply separate_names h
  intro v
  rw [← mem_column,← mem_column,e]

variable [CommSemiring R]

def Form (P : I → Layer p k) (w : Finset (Point P) → R) (c : I → R) : Prop :=
  ∀ f : Finset (Point P) → R, ∑ J, w J * f J = ∑ z : Name P, c z.1 * f (column z)

theorem Form.coeff (h : Ratio p k) {w : Finset (Point P) → R} {c : I → R}
    (e : Form P w c) (z : Name P) : w (column z) = c z.1 := by
  have hl := e (fun J => if J = column z then 1 else 0)
  simpa [mul_ite,(column_injective h).eq_iff] using hl

theorem Form.unique (h : Ratio p k) {w : Finset (Point P) → R} {c d : I → R}
    (e : Form P w c) (f : Form P w d) : c = d := by
  funext i
  let z : Name P := ⟨i,((P i).start h).some⟩
  exact (e.coeff h z).symm.trans (f.coeff h z)

theorem Form.ext {w w' : Finset (Point P) → R} {c : I → R}
    (e : Form P w c) (e' : Form P w' c) : w = w' := by
  funext J
  let f (K) : R := if K = J then 1 else 0
  simpa [f,mul_ite] using (e f).trans (e' f).symm

variable [Nonempty I]

theorem column_indep (z : Name P) : (graph P).IsIndepSet ↑(column z) := by
  intro u hu v hv _ e
  exact Finset.disjoint_left.mp (e z.1) (mem_column.mp hu) (mem_column.mp hv)

variable [Fintype Ω] [DecidableEq Ω] {s : ℕ}

theorem sum_names {f : Fold (graph P) Ω s} {m : I → ℕ} (e : Copies P m ≃ Ω)
    (he : ∀ u v, e u ∈ f.colors v ↔ shows u.1 v)
    (q : Finset (Point P) → R) :
    ∑ o, q (f.cls o) = ∑ z : Name P, (m z.1:R)*q (column z) := by
  have hc (u) : f.cls (e u) = column u.1 := by
    ext v; rw [Fold.mem_cls,he,mem_column]
  rw [← Equiv.sum_comp e,Fintype.sum_sigma]
  simp [hc]

theorem mult_form {f : Fold (graph P) Ω s} {m : I → ℕ} (e : Copies P m ≃ Ω)
    (he : ∀ u v, e u ∈ f.colors v ↔ shows u.1 v) : Form P f.mult m := by
  intro q
  have h := hist_sum f.cls univ q
  simp only [Nat.cast_id] at h
  simpa only [Nat.cast_id,Fold.mult,hist,mul_comm] using h.trans (sum_names e he q)

theorem integer (h : Ratio p k) (w : Finset (Point P) → ℕ) :
    (∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (f : Fold (graph P) Ω (k*t)),
      Fintype.card Ω = p*t ∧ f.mult = w) ↔
    ∃ m : I → ℕ, (∀ i, m i ≠ 0 → Exact (P i)) ∧ amount P m = k*t ∧ Form P w m := by
  constructor
  · rintro ⟨Ω,j,l,f,hn,rfl⟩
    obtain ⟨m,e,ht,hm,_,he⟩ := decompose h f hn
    refine ⟨m,ht,hm,mult_form e ?_⟩
    intro u v
    rw [← he]
    exact (mem_map' e.toEmbedding).trans (by simp [block])
  · rintro ⟨m,ht,hm,hw⟩
    refine ⟨Copies P m,inferInstance,inferInstance,stack P m hm,(copies_size ..).trans (exact_total m h ht hm),?_⟩
    exact Form.ext (mult_form (f := stack P m hm) (m := m) (Equiv.refl _) (fun _ _ => stack_mem hm _ _)) hw

end FracDenom.Palettes
