/-
Read the prescribed integral histogram law from any answer,
including when a setting does not attain the comparison price.
-/
import FracDenom.MixedBase

open SimpleGraph Finset
namespace FracDenom.Mixed
open Rings Tables
open Interpolation (Policy Palette Supports)

variable {p k s t n : ℕ} {f : ℕ → ℕ} {I J V : Type}
    [Fintype I] [DecidableEq I] {z : Word I → ℕ}
    {G : SimpleGraph V} {a : I → V} {R : Policy f I J}
    {D : Family J I} {E : Finset ℕ} {A : Finset J}

def Admissible (p k : ℕ) (f : ℕ → ℕ) (H : AddSubmonoid (Record I)) :=
  ∀ z ∈ H, Valid p k z ∧ f (k*z.1) = p*z.1

theorem names (hv : Valid p k (t,z)) (hs : s = k*t) (hn : n = p*t) :
    ∃ X : I → Palette n s, data (lists X) = z := by
  obtain ⟨g,_,he⟩ := list_of_counts z (hv.total.trans hn.symm)
  let Y (i : I) := univ.filter fun o => g o i
  have hy (i : I) : (Y i).card = s := (he _).trans ((hv.count i).trans hs.symm)
  have hm : membership Y = g := by funext o i; simp [Y,membership]
  refine ⟨fun i => ⟨Y i,hy i⟩,?_⟩
  change data Y = z
  funext b
  rw [data,hm,hist,he (fun w => w = b)]
  simp [sum_filter]

omit [DecidableEq I] in
theorem read_loose (h : Base f p k) (hs : s ∈ E) (hn : s ∉ h.tight)
    (e : Low.Answer G a f (policy p k D E R A)) (X : I → Palette (f s) s) :
    Supports G a X ↔ R A s X := by
  rw [e.budget]
  exact ⟨fun hx => hx.1 hs,fun hx => ⟨fun _ => hx,
    fun t he ht => (hn (h.grid.mpr ⟨t,he,ht⟩)).elim⟩⟩

omit [DecidableEq I] in
theorem read_tight (h : Base f p k) (hl : ∀ s ∈ E, s ∉ h.tight)
    (e : Low.Answer G a f (policy p k D E R A))
    (ht : f (k*t) = p*t) (X : I → Palette (f (k*t)) (k*t)) :
    Supports G a X ↔ (t,data (lists X)) ∈ D A := by
  rw [e.budget]
  refine ⟨fun hx => hx.2 t rfl ht,fun hx => ⟨?_,?_⟩⟩
  · exact fun hs => (hl _ hs (h.grid.mpr ⟨t,rfl,ht⟩)).elim
  intro r hr _
  rwa [← Nat.eq_of_mul_eq_mul_left h.den hr]

theorem exact [Fintype V] [DecidableEq V] (h : Base f p k)
    (hl : ∀ s ∈ E, s ∉ h.tight) (hv : Admissible p k f (D A))
    (e : Low.Answer G a f (policy p k D E R A)) :
    spectrum p k G a = D A := by
  ext ⟨t,z⟩
  rw [spectrum_iff]
  have he : Seen G a (k*t) (p*t) z → Valid p k (t,z) ∧ f (k*t) = p*t := by
    rintro ⟨Ω,i,j,u,hn,hu⟩
    have hf : f (k*t) ≤ p*t := e.floor ⟨Ω,i,hn,⟨u⟩⟩
    have ht := h.floor (k*t)
    rw [mul_left_comm] at ht
    exact ⟨hu ▸ valid_fold a u hn,hf.antisymm (Nat.le_of_mul_le_mul_left ht h.den)⟩
  by_cases hp : Valid p k (t,z) ∧ f (k*t) = p*t
  · obtain ⟨X,hx⟩ := names hp.1 rfl hp.2
    have hb := (seen_named (G := G) (a := a) (s := k*t) (lists X)).trans
      (read_tight h hl e hp.2 X)
    rw [Fintype.card_fin,hx,hp.2] at hb
    exact hb
  exact ⟨fun hx => (hp (he hx)).elim,fun hx => (hp (hv _ hx)).elim⟩

end FracDenom.Mixed
