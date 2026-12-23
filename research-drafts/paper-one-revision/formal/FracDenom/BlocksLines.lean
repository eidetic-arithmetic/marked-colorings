/-
A name on three coordinate lines determines its center. Mixed centers miss the constant diagonal.
-/
import FracDenom.BlocksDiagonal

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

variable {x y z u v w : I} {a : Ω}

structure Lines (W : I → I → I → Finset Ω) (a : Ω) (x y z : I) : Prop where
  first : ∀ u, ∃ i, i ≠ u ∧ a ∈ W i y z
  second : ∀ v, ∃ j, j ≠ v ∧ a ∈ W x j z
  third : ∀ w, ∃ k, k ≠ w ∧ a ∈ W x y k

omit [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω] in
theorem Lines.rot (h : Lines W a x y z) :
    Lines (fun i j k => W k i j) a y z x := ⟨h.second,h.third,h.first⟩

omit [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω] in
theorem Lines.of_perm {a₁ a₂ a₃ : Equiv.Perm I}
    (h : Lines (fun i j k => W (a₁ i) (a₂ j) (a₃ k)) a x y z) :
    Lines W a (a₁ x) (a₂ y) (a₃ z) := by
  constructor
  · intro u
    obtain ⟨i,hi,he⟩ := h.first (a₁.symm u)
    exact ⟨a₁ i, mt a₁.eq_symm_apply.mpr hi, he⟩
  · intro u
    obtain ⟨i,hi,he⟩ := h.second (a₂.symm u)
    exact ⟨a₂ i, mt a₂.eq_symm_apply.mpr hi, he⟩
  · intro u
    obtain ⟨i,hi,he⟩ := h.third (a₃.symm u)
    exact ⟨a₃ i, mt a₃.eq_symm_apply.mpr hi, he⟩

omit [DecidableEq I] [DecidableEq Ω] in
theorem Cube.close (p : Cube t d W) (h : Lines W a x y z)
    (e : a ∈ W u v w) : x = u ∨ y = v := by
  obtain ⟨k,hk,hc⟩ := h.third w
  exact or_iff_not_imp_left.mpr fun hx => by_contra fun hy =>
    disjoint_left.mp (p.apart hx hy hk) hc e

omit [DecidableEq I] [DecidableEq Ω] in
theorem Cube.first_eq (p : Cube t d W) (h : Lines W a x y z) (k : Lines W a u v w) :
    x = u := by
  obtain ⟨j,hj,he⟩ := k.second y
  exact (p.close h he).resolve_right hj.symm

omit [DecidableEq I] [DecidableEq Ω] in
theorem Cube.unique (p : Cube t d W) (h : Lines W a x y z) (k : Lines W a u v w) :
    x = u ∧ y = v ∧ z = w :=
  ⟨p.first_eq h k,p.rot.first_eq h.rot k.rot,p.rot.rot.first_eq h.rot.rot k.rot.rot⟩

omit [DecidableEq I] [DecidableEq Ω] in
theorem Cube.missing (p : Cube t d W) (h : Lines W a x y z) (hxy : x ≠ y)
    (hyz : y ≠ z) (hzx : z ≠ x) (i : I) : a ∉ W i i i := by
  intro e
  rcases p.close h e with ha | ha
  · have hb := p.rot.close h.rot (u := i) (v := i) (w := i) e
    exact hb.elim (fun he => hxy (ha.trans he.symm)) (fun he => hzx (he.trans ha.symm))
  have hb := p.rot.rot.close h.rot.rot (u := i) (v := i) (w := i) e
  exact hb.elim (fun he => hyz (ha.trans he.symm)) (fun he => hxy (he.trans ha.symm))

end FracDenom.Blocks
