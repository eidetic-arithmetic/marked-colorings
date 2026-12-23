/-
Necessity at any prescribed rational ratio. This argument applies
even when the ratio differs from the fractional chromatic number.
-/
import FracDenom.FullTable

open Finset SimpleGraph
namespace FracDenom.Tables

variable {J M V : Type} [Fintype M] [Fintype V] [DecidableEq V]
    {p k : ℕ} (G : SimpleGraph V) (a : M → V)

abbrev Variables (V : Type) := Option (Finset V) → ℕ

structure Equations (p k : ℕ) (G : SimpleGraph V) (y : Variables V) : Prop where
  indep : ∀ A, y (some A) ≠ 0 → G.IsIndepSet ↑A
  total : ∑ A, y (some A) = p*y none
  count : ∀ v, ∑ A ∈ univ.filter (fun A : Finset V => v ∈ A), y (some A) = k*y none

theorem zero : Equations p k G 0 := by
  constructor <;> simp

theorem add (x y : Variables V) (hx : Equations p k G x) (hy : Equations p k G y) :
    Equations p k G (x+y) := by
  constructor
  · intro A he
    by_cases h : x (some A) = 0
    · exact hy.indep A (by simpa [h] using he)
    · exact hx.indep A h
  · simp [Finset.sum_add_distrib,hx.total,hy.total,mul_add]
  · intro v; simp [Finset.sum_add_distrib,hx.count v,hy.count v,mul_add]

theorem diff (x y : Variables V) (hx : Equations p k G x) (hy : Equations p k G y)
    (hle : y ≤ x) : Equations p k G (x-y) := by
  have h (i) : (x-y) i + y i = x i := Nat.sub_add_cancel (hle i)
  constructor
  · intro A he
    apply hx.indep
    intro e; apply he
    rw [← h] at e
    omega
  · apply Nat.add_right_cancel (m := p*y none)
    rw [← hy.total,← Finset.sum_add_distrib]
    simp only [h,hx.total]
    rw [hy.total,← mul_add,h]
  · intro v
    apply Nat.add_right_cancel (m := k*y none)
    rw [← hy.count v,← Finset.sum_add_distrib]
    simp only [h,hx.count]
    rw [hy.count,← mul_add,h]

def output : Variables V →+ Record M where
  toFun y := (y none,observe a (fun J => y (some J)))
  map_zero' := Prod.ext rfl (funext fun b => by simp [observe])
  map_add' x y := Prod.ext rfl (funext fun b => by simp [observe,Finset.sum_add_distrib])

def spectrum (p k : ℕ) (G : SimpleGraph V) (a : M → V) :=
  (solMonoid (Equations p k G) (zero _) (add _)).map (output a)

theorem finite : (spectrum p k G a).FG :=
  (solMonoid_fg _ _ _ (diff G)).map _

theorem spectrum_iff (z : Record M) :
    z ∈ spectrum p k G a ↔ Seen G a (k*z.1) (p*z.1) z.2 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have e : Equations p k G y := hy
    obtain ⟨g,hg,he⟩ := list_of_counts _ e.total
    let c (v : V) := univ.filter fun i => v ∈ g i
    have hs (v) : (c v).card = k*y none := (he _).trans (e.count v)
    have hd : ∀ ⦃u v⦄, G.Adj u v → Disjoint (c u) (c v) := by
      intro u v h
      exact Finset.disjoint_left.mpr (fun i hu hv => e.indep (g i) (hg i)
        (mem_filter.mp hu).2 (mem_filter.mp hv).2 h.ne h)
    let f : Fold G (Fin (p*y none)) (k*y none) := ⟨c,hs,hd⟩
    have hm : f.mult = fun J => y (some J) := by
      have hc (i) : f.cls i = g i := by ext v; simp [f,Fold.cls,c]
      funext J
      simp only [Fold.mult,hc]
      rw [he (fun A => A = J)]
      simp [sum_filter]
    exact ⟨_,inferInstance,inferInstance,f,Fintype.card_fin _,congrArg (observe a) hm⟩
  · rintro ⟨Ω,i,j,f,hf,he⟩
    let y : Variables V := fun e => e.elim z.1 f.mult
    refine ⟨y,?_,Prod.ext rfl he⟩
    change Equations p k G y
    constructor
    · intro A ha
      obtain ⟨o,ho⟩ := card_pos.mp (show 0 < f.mult A from Nat.pos_of_ne_zero ha)
      rw [← (mem_filter.mp ho).2]; exact f.indep o
    · change ∑ A, f.mult A = p*z.1
      simpa [hf] using f.sum_mult (fun _ => True)
    · intro v
      change (∑ A ∈ univ.filter (fun A : Finset V => v ∈ A), f.mult A) = k*z.1
      rw [f.sum_mult (fun A => v ∈ A)]
      simp [f.size]

variable [DecidableEq M]

theorem necessary (F : Finset J → SimpleGraph V) (hm : Monotone F) (a : M → V) (p k : ℕ) :
    Regular p k (fun T => spectrum p k (F T) a) := by
  refine ⟨?_,?_,fun T => finite _ _⟩
  · intro U T e z hz
    rw [spectrum_iff] at hz ⊢
    exact hz.lift (fun _ _ _ _ f => ⟨f.pull id (fun _ _ d => hm e d),fun _ => rfl⟩)
  · intro T z hz
    obtain ⟨Ω,i,j,f,hf,he⟩ := (spectrum_iff ..).mp hz
    exact (show (z.1,observe a f.mult) = z from Prod.ext rfl he) ▸ valid_fold a f hf

end FracDenom.Tables
