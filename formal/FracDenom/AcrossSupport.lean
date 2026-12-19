/-
At the boundary a sum of two support conditions means two
subpalettes. A global equality on a pair survives in both summands.
-/
import FracDenom.AcrossCharacter

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Rings Sample

variable {M Ω : Type} [Fintype M] [DecidableEq M] [Fintype Ω] [DecidableEq Ω]
    {p k s : ℕ} {S T : Word M → Prop} {z : Record M}

def forget (M : Type) : Sample M →+ Record M where
  toFun x := (grade x,col x)
  map_zero' := rfl
  map_add' _ _ := rfl

def rows (p k : ℕ) (S : Word M → Prop) :=
  (space p k S).map (forget M)

def Only (S : Word M → Prop) (z : Record M) := ∀ w, z.2 w ≠ 0 → S w

theorem rows_iff : z ∈ rows p k S ↔ Fits p k z ∧ Only S z := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have he : Good p k S x := hx
    exact ⟨⟨(Nat.le_add_right _ _).trans_eq he.budget,he.count⟩,he.allow⟩
  · rintro ⟨hz,he⟩
    exact ⟨pack z.1 (k*size z-p*z.1) z.2,
      (show Good p k S _ from ⟨Nat.add_sub_of_le hz.lower,hz.count,he⟩),rfl⟩

theorem merge (p k : ℕ) (S T : Word M → Prop) :
    Input p k (rows p k S ⊔ rows p k T) := by
  refine ⟨(Sample.finite.map _).sup (Sample.finite.map _),?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubmonoid.mem_sup.mp hz
  have r := (rows_iff.mp hx).1
  have t := (rows_iff.mp hy).1
  constructor
  · simpa [size,sum_add_distrib,mul_add] using Nat.add_le_add r.lower t.lower
  · intro i; simp [sum_add_distrib,r.count,t.count]

theorem offer (X : M → Finset Ω) (hx : ∀ i, (X i).card = s)
    (hn : p*s ≤ k*Fintype.card Ω) (hS : ∀ o, S (membership X o)) :
    (s,data X) ∈ rows p k S := ⟨_,encode X hx hn hS,rfl⟩

theorem occurs (hz : Fits p k z) {w : Word M} (hw : z.2 w ≠ 0) {i : M} (hi : w i) :
    0 < z.1 := by
  rw [← hz.count i]
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hw)
    (single_le_sum (f := z.2) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hi⟩))

theorem lock {x y : M} (hz : z ∈ rows p k S ⊔ rows p k (fun w => w x → ¬w y))
    (he : Only (fun w => w x = w y) z) (hb : S (fun _ => false)) :
    Only S z := by
  obtain ⟨u,hu,v,hv,rfl⟩ := AddSubmonoid.mem_sup.mp hz
  obtain ⟨hf,hd⟩ := rows_iff.mp hv
  have h₀ : v.1 = 0 := by
    rw [← hf.count x]
    apply sum_eq_zero
    intro w hw
    by_contra hn
    have hi := (mem_filter.mp hw).2
    have hm : w x = w y := he w (show u.2 w + v.2 w ≠ 0 by omega)
    exact hd w hn hi (hm ▸ hi)
  intro w hw
  by_cases hl : u.2 w ≠ 0
  · exact (rows_iff.mp hu).2 w hl
  have hr : v.2 w ≠ 0 := by change u.2 w + v.2 w ≠ 0 at hw; omega
  have hr' : w = fun _ => false := by
    funext i
    cases e : w i with
    | false => rfl
    | true => exact (h₀.not_gt (occurs hf hr e)).elim
  rwa [hr']

end FracDenom.Tables.Across
