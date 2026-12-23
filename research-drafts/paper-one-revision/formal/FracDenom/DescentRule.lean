/-
The same reduction of two names works at all prescribed sites.
A list containing exactly one of the deleted pair is sent to
its restriction. The pair can be chosen separately at every site.
-/
import FracDenom.DescentPair

open Finset SimpleGraph
namespace FracDenom.Descent
open Interpolation

abbrev Names (n : ℕ) := Fin n ⊕ Bool

def old {n : ℕ} (X : Finset (Names n)) := univ.filter fun i => Sum.inl i ∈ X
def pair {n : ℕ} (X : Finset (Names n)) := univ.filter fun i => Sum.inr i ∈ X

variable {I V : Type} {G : SimpleGraph V} {a : I → V} {n s r : ℕ} {X U : Finset (Names n)}

theorem split (X : Finset (Names n)) : (old X).card + (pair X).card = X.card := by
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp [old,pair]

theorem safe (hd : Disjoint X U) : Disjoint (old X) (old U) ∧ Disjoint (pair X) (pair U) :=
  ⟨disjoint_left.mpr fun _ hx hu =>
    disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hu).2,
   disjoint_left.mpr fun _ hx hu =>
    disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hu).2⟩

theorem descend (hn : s ≤ n) (f : Fold G (Names n) (s+1)) :
    ∃ g : Fold G (Fin n) s, ∀ v, (old (f.colors v)).card = s →
      g.colors v = old (f.colors v) := by
  have hs (v : V) := (split (f.colors v)).trans (f.size v)
  have h (v : V) : ∃ Y, Adjust s (old (f.colors v)) Y := by
    have hc : (pair (f.colors v)).card ≤ 2 := (card_le_univ _).trans_eq Fintype.card_bool
    have := hs v
    exact adjust hn (by omega) (by omega)
  choose Y hy using h
  refine ⟨⟨Y,fun v => (hy v).size,?_⟩,fun v => (hy v).fixed⟩
  intro v w e
  obtain ⟨h₁,h₂⟩ := safe (f.separate e)
  have hh := (card_union_of_disjoint h₂).symm.trans_le
    ((card_le_univ _).trans_eq Fintype.card_bool)
  exact (hy v).disjoint (hy w) h₁ (by have := hs v; have := hs w; omega)

theorem prescribed (hn : s ≤ n) (X : I → Palette n s) (b : I → Bool)
    (f : Fold G (Names n) (s+1))
    (h : ∀ i, f.colors (a i) = (X i).val.disjSum {b i}) : Supports G a X := by
  obtain ⟨g,hg⟩ := descend hn f
  refine ⟨g,fun i => ?_⟩
  have he : old (f.colors (a i)) = (X i).val := by ext; simp [old,h]
  exact (hg _ ((congrArg card he).trans (X i).property)).trans he

def FreeAt (G : SimpleGraph V) (a : I → V) (s n : ℕ) : Prop :=
  ∀ X : I → Palette n s, Supports G a X

theorem FreeAt.named {Ω : Type} [Fintype Ω] (hu : FreeAt G a s n) (he : Fintype.card Ω = n)
    (X : I → Finset Ω) (hx : ∀ i, (X i).card = s) :
    ∃ f : Fold G Ω s, ∀ i, f.colors (a i) = X i := by
  let e := Fintype.equivFinOfCardEq he
  obtain ⟨f,hf⟩ := hu (fun i => ⟨(X i).map e.toEmbedding,by rw [card_map,hx]⟩)
  exact ⟨f.relabel e.symm,fun i => by
    change (f.colors (a i)).map e.symm.toEmbedding = _
    rw [hf]
    ext x
    simp⟩

theorem FreeAt.down (h : FreeAt G a (s+1) (n+2)) (hn : s ≤ n) : FreeAt G a s n := by
  intro X
  obtain ⟨f,hf⟩ := h.named (Ω := Names n) (by simp [Names])
    (fun i => (X i).val.disjSum {false}) (by simp)
  exact prescribed hn X (fun _ => false) f hf

theorem FreeAt.lower (h : FreeAt G a (s+r) (n+2*r)) (hn : s ≤ n) : FreeAt G a s n := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [← add_assoc,Nat.mul_succ,← add_assoc] at h
    exact ih (h.down (by omega))

end FracDenom.Descent
