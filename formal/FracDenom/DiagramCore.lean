/-
A named homogeneous system at every scale. The same readout
vertices support the exact image and the ceiling window.
-/
import FracDenom.DiagramRows
import FracDenom.Window

open SimpleGraph Finset
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 10000

namespace FracDenom.Diagram
open SectorProg Direct

variable {I R V : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V]

structure Core (F : ℝ → (I → ℝ) → Prop) (G : SimpleGraph V) (a : V) (b : I → V) : Prop where
  apart : ∀ i, a ≠ b i
  distinct : Function.Injective b
  real : ∀ f : FracColoring G, f.weight = 3 → F 1 (fun i => eventMass f.w {a} {b i})
  exact : ∀ s : ℕ, 0 < s → ∀ z : I → ℕ,
    Occurs G a b s (3*s) z ↔ F s (fun i => z i)
  window : ∀ s d : ℕ, 0 < s → 0 < d → ∀ x : I → ℝ, F s x →
    ∀ z : I → ℕ, (∀ i, Window s d (x i) (z i)) → Occurs G a b s (3*s+d) z

variable {m : ℕ} (g : Fin m ≃ I) (Q : R → Form I)

omit [Fintype R] [DecidableEq R] in
lemma at_one (x : I → ℝ) :
    Condition Q 1 x ↔ Poly.Mem (mat g Q) (rhs Q) (x ∘ g) := by
  rw [matrix_iff g]
  simp only [mul_one,Poly.Mem]

omit [Fintype R] [DecidableEq R] in
lemma box (x : Fin m → ℝ) (h : Poly.Mem (mat g Q) (rhs Q) x) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  have hs := (at_one g Q (x ∘ g.symm)).mpr (by simpa [Function.comp_def] using h)
  intro i
  simpa using hs.1 (g i)

omit [Fintype I] [DecidableEq I] in
lemma import_int {a : V} {b : I → V} {G : SimpleGraph V} (ht : ∀ v, TriangleAt G v)
    (s : ℕ) (z : I → ℕ) :
    Occurs G a b s (3*s) z ↔ ∃ l : IntColoring G 3 s, ∀ i,
      (intEvent l.w {a} {b (g i)} : ℤ) = (z (g i) : ℤ) := by
  constructor
  · intro h
    obtain ⟨l,he⟩ := h.toInt
    exact ⟨l,fun i => by rw [he]⟩
  · rintro ⟨l,he⟩
    apply Occurs.ofInt (ht a) (fun _ => ht _) l
    intro i
    simpa using he (g.symm i)

theorem core (Q : R → Form I) (hne : ∃ x, Condition Q 1 x) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U)
      (a : U) (b : I → U), Core (Condition Q) H a b := by
  classical
  let g := (Fintype.equivFin I).symm
  obtain ⟨f,hf⟩ := hne
  have hp : ∃ x, Poly.Mem (mat g Q) (rhs Q) x := ⟨_,(at_one g Q f).mp hf⟩
  obtain ⟨U,i,j,P,v,hv,hs,hc,_⟩ := CarrySave.polytopeProgram (mat g Q) (rhs Q)
  have H := core_exact hp (box g Q) P v
    (fun u hu r => by simpa [Poly.val] using hs 1 u hu r) (fun s _ z hz hA => hc s z hz hA)
  let a : Direct.V (PW P) (PC P) := alpha
  let b : I → Direct.V (PW P) (PC P) := fun i => beta (wv (v (g.symm i)))
  have hi : Function.Injective b := beta_inj.comp (Sum.inl_injective.comp
    (hv.comp g.symm.injective))
  refine ⟨_,inferInstance,inferInstance,graph (sys P),a,b,⟨fun i => ?_,hi,?_,?_,?_⟩⟩
  · exact disjoint_singleton.mp (H.disj _)
  · intro f hf
    apply (at_one g _ _).mpr
    exact (H.real _).mp ⟨f,hf,fun i => by simp [b,a]⟩
  · intro s hs z
    rw [integral_iff g,import_int g (core_triangles _)]
    simpa only [b,a,Equiv.symm_apply_apply] using H.int s hs (fun i => (z (g i) : ℤ))
  · intro s d hs hd x hx z hz
    have h1 := divide Q (by positivity : (0:ℝ) < s) hx
    obtain ⟨F,hF,he⟩ := (H.real _).mpr ((at_one g _ _).mp h1)
    refine Rounding.marked (Rounding.scale (Rounding.decode P F hF) s) hd
      (hv.comp g.symm.injective) ?_
    intro i
    have he' : (s:ℝ) * eventMass F.w {a} {b i} = x i := by
      unfold a b
      rw [he]
      simp [mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)]
    specialize hz i
    rw [← he'] at hz
    exact hz

end FracDenom.Diagram
