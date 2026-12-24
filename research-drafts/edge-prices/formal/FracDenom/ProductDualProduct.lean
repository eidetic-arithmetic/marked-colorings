/-
Private and repeated entries of an independent set in the categorical product.
-/
import FracDenom.ProductDualExpansion

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable {S T : V × W → Prop} {U : V → Prop} {z : W → ℝ}


def product (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj a b := G.Adj a.1 b.1 ∧ H.Adj a.2 b.2
  symm := ⟨fun _ _ a => ⟨a.1.symm,a.2.symm⟩⟩
  loopless := ⟨fun _ a => a.1.ne rfl⟩

def col (S : V × W → Prop) (j : W) (i : V) := S (i,j)
def row (S : V × W → Prop) (i : V) (j : W) := S (i,j)

def solo (G : SimpleGraph V) (S : V × W → Prop) (v : V × W) :=
  S v ∧ ¬ near G (col S v.2) v.1

def twice (G : SimpleGraph V) (S : V × W → Prop) (v : V × W) :=
  S v ∧ near G (col S v.2) v.1

def across (G : SimpleGraph V) (S : V × W → Prop) (v : V × W) :=
  near G (col (solo G S) v.2) v.1

def along (G : SimpleGraph V) (H : SimpleGraph W) (S : V × W → Prop) (v : V × W) :=
  near H (row (twice G S) v.1) v.2

theorem solo_free (G : SimpleGraph V) (S : V × W → Prop) (j : W) :
    Free G (col (solo G S) j) := by
  intro i u h g e
  exact h.2 ⟨u,g.1,e⟩

theorem twice_free (h : Free (product G H) S) (i : V) :
    Free H (row (twice G S) i) := by
  intro j u p q e
  obtain ⟨t,k,l⟩ := p.2
  exact h k q.1 ⟨l.symm,e⟩

lemma no_across {u : V × W} (p : S u) : ¬ across G S u := by
  rintro ⟨i,⟨-,k⟩,e⟩
  exact k ⟨u.1,p,e.symm⟩

lemma no_along (h : Free (product G H) S) {u : V × W} (p : S u) : ¬ along G H S u := by
  rintro ⟨j,⟨-,i,k,l⟩,e⟩
  exact h p k ⟨l,e⟩

theorem separate (h : Free (product G H) S) {u : V × W} (p : across G S u) :
    ¬ along G H S u := by
  obtain ⟨i,k,b⟩ := p
  rintro ⟨j,g,e⟩
  exact h k.1 g.1 ⟨b.symm,e⟩

end FracDenom.ProductDual
