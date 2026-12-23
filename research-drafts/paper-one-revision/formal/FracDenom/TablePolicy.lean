/-
A single antitone family of extension problems can now be read
by closing the indicated edges. The converse uses only monotonicity
under taking subgraphs and the action of palette permutations.
-/
import FracDenom.TableRead

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Diagram

abbrev Policy (f : ℕ → ℕ) (I J : Type) := Finset J → Record f I

def Coherent {f : ℕ → ℕ} {I J : Type} (E : Finset ℕ) (R : Policy f I J) :=
  ∀ s ∈ E, (∀ A, Invariant (R A s)) ∧
    ∀ ⦃A B⦄, A ⊆ B → ∀ X, R B s X → R A s X

variable {V I J : Type} {G : SimpleGraph V} {a : Sites I J → V} {b : I → V}
  {e : J → V × V} {f : ℕ → ℕ} {E : Finset ℕ} {R : Policy f I J}

theorem necessary (h : ∀ A, Report (Diagram.select G e A) b f E (R A)) : Coherent E R := by
  intro s hs
  refine ⟨fun A => (h A).invariant hs,fun A B he X hx => ?_⟩
  obtain ⟨u,hu⟩ := ((h B).budget ..).mpr (fun _ => hx)
  exact ((h A).budget ..).mp ⟨u.pull id (fun _ _ h => select_mono G e he h),hu⟩ hs

variable [Fintype J]

def table (R : Policy f I J) : Record f (Sites I J) :=
  fun s Y => R (decoded Y) s (Y ∘ Sum.inl)

theorem Coherent.invariant (h : Coherent E R) (s : ℕ) (hs : s ∈ E) :
    Invariant (table R s) := by
  intro X hx p
  rw [table,read_permute]
  exact (h s hs).1 _ _ hx p

theorem Report.selected (h : Report G a f E (table R)) (ha : Function.Injective a)
    (hb : Basis f) (hp : ∀ s ∈ E, 0 < s) (hr : Coherent E R) (A : Finset J) :
    Report (Diagram.select G (keys a) A) (a ∘ Sum.inl) f E (R A) := by
  constructor
  · rintro s n ⟨Ω,i,he,⟨u⟩⟩
    exact h.floor ⟨Ω,i,he,⟨u.pull id (fun _ _ e => Or.inl e)⟩⟩
  · intro s X
    rw [read_supported ha]
    constructor
    · rintro ⟨Y,hy,rfl,hh⟩ hs
      exact (hr _ hs).2 hh _ ((h.budget ..).mp hy hs)
    intro he
    obtain ⟨Y,hy,hA,hd⟩ := read_all A X (hb.room s)
    refine ⟨Y,(h.budget ..).mpr (fun hs => ?_),hy,hA⟩
    rw [table,hd (hp _ hs),hy]
    exact he hs
  intro s n hn X
  obtain ⟨Y,hy,hA,_⟩ := read_all A X ((hb.room s).trans hn.le)
  exact (read_supported ha ..).mpr ⟨Y,h.extra hn Y,hy,hA⟩

end FracDenom.Interpolation
