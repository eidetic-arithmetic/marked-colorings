/-
Incidence at an upper vertex, transport of a word, and consistency on triangles.
-/
import FracDenom.MedianRead

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}
variable {I J : Type} [Fintype J] {P : I → List Ω} {B : J → I} {s t : ℕ}
variable {A C R : Finset Ω}
variable {D : I → I → Prop} {U V : I → Finset Ω} {Q : I → List Ω}
    {i j k l : I} {g : I → I → Ω}
variable {S T : Finset Ω}

def Fits (A T : Finset Ω) : Prop := ∃ x, x ∉ A ∧ insert x A = T

def Match (A C : Finset Ω) (p q : List Ω) : Prop :=
  ∀ ⦃x y⦄, x ∉ A → y ∉ C → insert x A = insert y C → move x p = move y q

theorem Match.refl (A : Finset Ω) (p : List Ω) : Match A A p p := by
  intro x y hx _ e
  have := mem_insert.mp (e ▸ mem_insert_self x A : x ∈ insert y A)
  rw [this.resolve_right hx]

theorem Match.symm (h : Match A C p q) : Match C A q p :=
  fun _ _ hx hy e => (h hy hx e.symm).symm

theorem make_match (hp : Clean p) (hq : Clean q) (hx : x ∉ A) (hy : y ∉ C)
    (h : insert x A = insert y C) (e : move x p = move y q) : Match A C p q := by
  by_cases he : x = y
  · subst y
    have hpq : p = q := by simpa only [twice hp,twice hq] using congrArg (move x) e
    have hac : A = C := by simpa [hx,hy] using congrArg (fun S => erase S x) h
    rw [hpq,hac]
    exact Match.refl ..
  have ha : x ∈ C :=
    (mem_insert.mp (h ▸ mem_insert_self x A : x ∈ insert y C)).resolve_left he
  have hc : y ∈ A :=
    (mem_insert.mp (h.symm ▸ mem_insert_self y C : y ∈ insert x A)).resolve_left (Ne.symm he)
  intro a b _ _ g
  have ex := (mem_insert.mp (g.symm ▸ (show x ∈ insert b C from mem_insert_of_mem ha) : x ∈ insert a A)).resolve_right hx
  have ey := (mem_insert.mp (g ▸ (show y ∈ insert a A from mem_insert_of_mem hc) : y ∈ insert b C)).resolve_right hy
  rwa [← ex,← ey]

theorem Fits.transfer (h : Fits A T) (g : Fits C T) (hp : Clean p) :
    ∃ q, Clean q ∧ Match A C p q := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,he⟩ := g
  exact ⟨_,(hp.move x).move y,make_match hp ((hp.move x).move y) hx hy he.symm
    (twice (hp.move x) y).symm⟩

theorem triangle (ha : Fits A T) (hb : Fits C T) (hc : Fits S T) (hp : Clean p)
    (hr : Clean r) (h : Match A C p q) (g : Match C S q r) : Match A S p r := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  obtain ⟨z,hz,ez⟩ := hc
  exact make_match hp hr hx hz (ex.trans ez.symm)
    ((h hx hy (ex.trans ey.symm)).trans (g hy hz (ey.trans ez.symm)))

end FracDenom.Median
