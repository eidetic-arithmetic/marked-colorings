/-
A system of routes with arbitrary positive integer lengths.
Parallel routes are allowed, and their interiors stay distinct.
-/
import FracDenom.StretchRoad
import FracDenom.EarGraph

open SimpleGraph
namespace FracDenom

structure Roads (V E : Type) where
  src : E → V
  dst : E → V
  num : E → ℕ
  ne : ∀ e, src e ≠ dst e

namespace Roads
variable {V E : Type} (R : Roads V E)

abbrev Site := V ⊕ (Σ e, Fin (R.num e))
def len (e : E) := R.num e+1

variable {e f : E} {i j : ℕ}

def localMap (e : E) : Ear.Vertex V (R.num e) ↪ R.Site where
  toFun := Sum.elim Sum.inl (fun a => .inr ⟨e,a⟩)
  inj' := by
    rintro (a|a) (b|b) h <;> simp_all

def pt (e : E) (i : ℕ) : R.Site :=
  R.localMap e (Ear.row (R.src e) (R.dst e) (R.num e) i)

@[simp] theorem start (e : E) : R.pt e 0 = .inl (R.src e) := by rw [pt,Ear.start]; rfl
@[simp] theorem finish (e : E) : R.pt e (R.len e) = .inl (R.dst e) := by
  rw [pt,len,Ear.finish]; rfl
@[simp] theorem interior (e : E) (i : Fin (R.num e)) : R.pt e (i.val+1) = .inr ⟨e,i⟩ := by
  rw [pt,Ear.at_new];rfl

theorem old {x : V} (hi : i ≤ R.len e) (he : R.pt e i = .inl x) :
    (i = 0 ∧ R.src e = x) ∨ (i = R.len e ∧ R.dst e = x) :=
  Ear.old_row hi ((R.localMap e).injective (a₂ := .inl x) he)

theorem unique (hi : i ≤ R.len e) (hj : j ≤ R.len e) (h : R.pt e i = R.pt e j) :
    i = j := Ear.unique (R.ne e) hi hj ((R.localMap e).injective h)

theorem inner {x : Fin (R.num f)} (h : R.pt e i = .inr ⟨f,x⟩) :
    e = f ∧ i = x.val+1 := by
  unfold pt at h
  cases he : Ear.row (R.src e) (R.dst e) (R.num e) i with
  | inl => rw [he] at h; cases h
  | inr y =>
    rw [he] at h
    change (Sum.inr ⟨e,y⟩ : R.Site) = .inr ⟨f,x⟩ at h
    cases Sum.inr.inj h
    exact ⟨rfl,Ear.new_row he⟩

def graph : SimpleGraph R.Site where
  Adj x y := ∃ e i, i < R.len e ∧ Theta.Ends x y (R.pt e i) (R.pt e (i+1))
  symm := ⟨by rintro x y ⟨e,i,hi,h⟩; exact ⟨e,i,hi,h.reverse⟩⟩
  loopless := ⟨by
    rintro x ⟨e,i,hi,h|h⟩
    · have := R.unique hi.le hi (h.1.symm.trans h.2); omega
    have := R.unique hi.le hi (h.2.symm.trans h.1); omega⟩

theorem link {e : E} (hi : i < R.len e) : R.graph.Adj (R.pt e i) (R.pt e (i+1)) :=
  ⟨e,i,hi,Or.inl ⟨rfl,rfl⟩⟩

theorem size [Fintype V] [Fintype E] :
    Fintype.card R.Site = Fintype.card V + ∑ e, R.num e := by
  simp [Site,Fintype.card_sigma]

end Roads
end FracDenom
