/-
A complete criterion for one fold and an arbitrary number of marks.
The only condition on the table at the comparison price is
invariance under simultaneous permutations of all names.
-/
import FracDenom.TablePower

open SimpleGraph Finset
namespace FracDenom.Interpolation
variable {I V : Type} {G : SimpleGraph V} {a : I → V} {s n t : ℕ} {f : ℕ → ℕ}

def Invariant (R : (I → Palette n s) → Prop) :=
  ∀ X, R X → ∀ p : Equiv.Perm (Fin n), R (permute p ∘ X)

theorem supports_invariant (G : SimpleGraph V) (a : I → V) (s n : ℕ) :
    Invariant (fun X : I → Palette n s => Supports G a X) := by
  rintro X ⟨u,hu⟩ p
  exact ⟨u.relabel p,fun i => congrArg (·.map p.toEmbedding) (hu i)⟩

theorem Viable.invariant {R : (I → Palette (f t) t) → Prop} (h : Viable f t R) :
    Invariant R := by
  obtain ⟨_,_,_,h⟩ := h
  obtain ⟨V,i,G,a,_,_,_,j⟩ := h 0
  exact fun X hx p => (j.atPrice _).mp
    (supports_invariant G a _ _ X ((j.atPrice _).mpr hx) p)

variable [Fintype I]
variable {R : (I → Palette n s) → Prop}

def rows (R : (I → Palette n s) → Prop) (i : I) (j : {X // R X}) := j.val i

theorem by_rows (h : Invariant R) (hs : 0 < s) (hn : 2*s < n)
    [Nonempty {X // R X}] (Y : I → Palette n s) :
    Supports (power {X // R X} n s hs) (rows R) Y ↔ R Y := by
  classical
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨j,p,hp⟩ := projection hs hn u
    have he : permute p ∘ j.val = Y := funext fun i =>
      Subtype.ext ((hp (rows R i)).symm.trans (hu i))
    exact he ▸ h _ j.property p
  intro hy
  let z : {X // R X} := ⟨Y,hy⟩
  exact ⟨⟨fun v => (v z).val,fun v => (v z).property,fun _ _ e => e z⟩,fun _ => rfl⟩

theorem Rich.any (h : Rich f t) (R : (I → Palette (f t) t) → Prop) (hi : Invariant R) :
    Viable f t R := by
  classical
  cases isEmpty_or_nonempty {X // R X} with
  | inl he =>
    convert (h.empty (I := I)) using 1
    exact funext fun X => eq_false (fun hh => isEmptyElim (⟨X,hh⟩ : {X // R X}))
  | inr he =>
    have hh := h.room t
    have ht := h.pos
    convert h.simulate (power {X // R X} _ _ ht) (rows R) using 1
    exact funext fun X => propext (by_rows hi ht (by omega) X).symm

theorem single (h : Rich f t) (R : (I → Palette (f t) t) → Prop) :
    Viable f t R ↔ Invariant R := ⟨Viable.invariant,h.any R⟩

end FracDenom.Interpolation
