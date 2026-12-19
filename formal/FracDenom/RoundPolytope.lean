/-
At the minimum palette, marked counts read exactly the lattice points.
At one more symbol, all coordinate roundings of every real point are possible.
The same graph and the same marked vertices work throughout.
-/
import FracDenom.Round
import FracDenom.PortGeometry
import FracDenom.Connectivity
import FracDenom.DirectPolytope

open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000

namespace FracDenom

/-- Minimum size with the marked counts prescribed. -/
def LeastPalette {V I : Type} (G : SimpleGraph V) (a : V) (b : I → V)
    (s : ℕ) (z : I → ℕ) (n : ℕ) : Prop :=
  Occurs G a b s n z ∧ ∀ k, Occurs G a b s k z → n ≤ k

/-- Every rounding of every point read on the optimum face costs at most
one extra symbol. Ports record the independent geometry of the marks. -/
structure Rounds {V I : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (a : V) (b : I → V) : Prop where
  ports : Ports G a b
  connected : G.Connected
  triangles : ∀ v, TriangleAt G v
  spare : ∀ (f : FracColoring G), f.weight = 3 → ∀ (s : ℕ) (z : I → ℕ),
    (∀ i, Near (s * eventMass f.w {a} {b i}) (z i)) → Occurs G a b s (3*s+1) z

lemma Near.extend {I J : Type} {u : I → ℝ} {v : J → I} {z : J → ℕ}
    (hu : ∀ i, 0 ≤ u i) (hv : Function.Injective v) (h : ∀ j, Near (u (v j)) (z j)) :
    ∃ n : I → ℕ, (∀ i, Near (u i) (n i)) ∧ ∀ j, n (v j) = z j := by
  let f := fun i => ⌊u i⌋₊
  refine ⟨Function.extend v z f,fun i => ?_,hv.extend_apply z f⟩
  by_cases hs : ∃ j, v j = i
  · obtain ⟨j,rfl⟩ := hs
    rw [hv.extend_apply]; exact h j
  · rw [Function.extend_apply' _ _ _ hs]
    exact Near.floor (hu _)

namespace Rounds
variable {V I J : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : I → V}

theorem restrict (h : Rounds G a b) {v : J → I} (hv : Function.Injective v) :
    Rounds G a (b ∘ v) := by
  refine ⟨h.ports.restrict hv,h.connected,h.triangles,fun f hf s z hz => ?_⟩
  let u := fun i => s * eventMass f.w {a} {b i}
  have hu (i) : 0 ≤ u i := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => f.nonneg _)
  obtain ⟨n,hn,he⟩ := Near.extend hu hv hz
  obtain ⟨Ω,j,k,F,hN,hF⟩ := h.spare f hf s n hn
  exact ⟨Ω,j,k,F,hN,fun i => (hF (v i)).trans (he i)⟩

theorem tight (h : Rounds G a b) (s : ℕ) (z : I → ℕ) :
    Occurs G a b s (3*s) z ↔
      ∃ l : IntColoring G 3 s, ∀ i, intEvent l.w {a} {b i} = z i :=
  ⟨Occurs.toInt,fun ⟨l,hl⟩ => Occurs.ofInt h.ports.left h.ports.right l hl⟩

theorem minimum (h : Rounds G a b) (f : FracColoring G) (hf : f.weight = 3)
    {s : ℕ} {z : I → ℕ} (hz : ∀ i, Near (s * eventMass f.w {a} {b i}) (z i))
    {P : Prop} [Decidable P] (ht : Occurs G a b s (3*s) z ↔ P) :
    LeastPalette G a b s z (if P then 3*s else 3*s+1) := by
  split
  · exact ⟨ht.mpr ‹P›,fun _ hc => hc.lower h.ports.left⟩
  · refine ⟨h.spare f hf s z hz,fun k hc => ?_⟩
    have hl := hc.lower h.ports.left
    have hn : k ≠ 3*s := fun e => ‹¬P› (ht.mp (e ▸ hc))
    omega

end Rounds

namespace Rounding
open Direct SectorProg
variable {U I : Type} [Fintype U] [DecidableEq U] {P : Count.Prog U}

lemma scale {u : U → ℝ} (h : P.Sol 1 u) (s : ℕ) :
    P.Sol (s : ℝ) (fun i => s * u i) := by
  obtain ⟨⟨he,ha,hf,hz⟩,hb⟩ := h
  refine ⟨⟨fun e h => by simp only [he e h],fun t h => by simp only [← mul_add,ha t h],
    fun i h => by simp only [hf i h,mul_one],fun i h => by simp only [hz i h,mul_zero]⟩,
    fun i => ⟨mul_nonneg (Nat.cast_nonneg _) (hb i).1,?_⟩⟩
  simpa using mul_le_mul_of_nonneg_left (hb i).2 (Nat.cast_nonneg s : (0 : ℝ) ≤ s)

/-- Restrict a program to any list of distinct readout variables. -/
theorem program (P : Count.Prog U) {v : I → U} (hv : Function.Injective v) :
    Rounds (graph4 (sys P)) (a4 (sys P)) (fun i => b4 (sys P) (wv (v i))) := by
  classical
  have hg : Ports (graph4 (sys P)) (a4 (sys P)) (fun i => b4 (sys P) (wv (v i))) := by
    apply PortChain.ports (graph (sys P)) alpha (fun i => beta (wv (v i))) (has_neighbor _)
    · intro i j he
      apply hv; simpa [beta,Sectors.row,wv] using he
    · intro i; simp [alpha,beta]
  refine ⟨hg,graph4_connected (sys P),graph4_triangles (sys P),fun f hf s z hz => ?_⟩
  let u := fun j : U => eventMass f.w {a4 (sys P)} {b4 (sys P) (wv j)}
  have hu : P.Sol 1 u := by
    obtain ⟨Ω,_,p,σ,hm,he⟩ := (transfer_real4 (sys P)
      (fun w => eventMass f.w {a4 (sys P)} {b4 (sys P) w})).mp ⟨f,hf,fun w => rfl⟩
    simpa only [he] using SectorProg.sound P hm
  have hs := scale hu s
  obtain ⟨n,hn,he⟩ := Near.extend (fun j => (hs.2 j).1) hv hz
  obtain ⟨Ω,j,k,F,hN,hF⟩ := one_spare hs hn
  exact ⟨Ω,j,k,F,hN,fun i => (hF (v i)).trans (he i)⟩
end Rounding

namespace Direct
open Base3
variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- Exact minimum at every vertex of the smallest grid cell containing s*x.
The test in the conclusion is membership of the rounding itself in s*P. -/
theorem Model.minimum {A : R → Fin m → ℤ} {c : R → ℤ}
    {U : Type} [Fintype U] [DecidableEq U] {G : SimpleGraph U} {a : U} {b : Fin m → U}
    (h : Model A c G a b) (hr : Rounds G a b)
    {x : Fin m → ℝ} (hx : Poly.Mem A c x) {s : ℕ} (hs : 1 ≤ s)
    {z : Fin m → ℕ} (hz : ∀ i, Near (s * x i) (z i)) :
    LeastPalette G a b s z
      (if ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s then 3*s else 3*s+1) := by
  obtain ⟨f,hf,he⟩ := (h.exact.real x).mpr hx
  apply hr.minimum f hf (fun i => by rw [he]; exact hz i)
  rw [hr.tight,← h.exact.int s hs (fun i => (z i : ℤ))]
  simp only [Nat.cast_inj]

/-- The carry-save graph realizes every rounding with the sharp zero-or-one
excess, with the same size and degree bounds as the tight representation. -/
theorem rounded_polytope (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (a : U)
      (b : Fin m → U), Model A c G a b ∧ Rounds G a b ∧
      Fintype.card U ≤ 33 * (12 + 6 * m + 5421 *
        ∑ r, (CarrySave.rowOnes A c r + rowLength A c r)) := by
  obtain ⟨V, i1, i2, P, v, hv, hs, hc, hcost⟩ := CarrySave.polytopeProgram A c
  obtain ⟨h,hN⟩ := model_of_prog4 hne hbox P v
    (fun u hu r => by simpa [Poly.val] using hs 1 u hu r) (fun s _ z hz hA => hc s z hz hA)
  exact ⟨_,_,_,_,_,_,h,Rounding.program P hv,hN.trans
    ((programCost_le P).trans (Nat.mul_le_mul_left _ hcost))⟩

end Direct
end FracDenom
