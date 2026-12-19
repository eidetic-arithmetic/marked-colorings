/-
A single matrix for all weights. The optional total row is needed
only away from the optimum. The denominator of the ratio never enters
the matrix.
-/
import FracDenom.FaceBasis
import FracDenom.ColorInduction

open Finset SimpleGraph
namespace FracDenom.CoverMatrix
open LPBasis
noncomputable section
open Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

abbrev Slot (V : Type) := Finset V ⊕ V

def accept (G : SimpleGraph V) (y : Slot V → ℝ) (I : Finset V) :=
  if G.IsIndepSet (I : Set V) then y (.inl I) else 0

def row (G : SimpleGraph V) (v : V) : Slot V → ℤ
  | .inl I => if v ∈ I then if G.IsIndepSet (I : Set V) then 1 else 0 else 0
  | .inr x => if v = x then -1 else 0

def cost : Slot V → ℤ
  | .inl _ => 1
  | .inr _ => 0

def withTotal (G : SimpleGraph V) : Option V → Slot V → ℤ
  | none => cost
  | some v => row G v

def rhs (p k : ℕ) : Option V → ℤ
  | none => p
  | some _ => k

lemma small (G : SimpleGraph V) (i : Option V) (j : Slot V) : withTotal G i j ^ 2 ≤ 1 := by
  cases i <;> cases j <;> simp only [withTotal,cost,row] <;> (try split_ifs) <;> norm_num

variable [Fintype V] {p k : ℕ} {x y : Slot V → ℝ}

omit [DecidableEq V] in
lemma total (x : Slot V → ℝ) : obj cost x = ∑ I, x (.inl I) := by
  simp [obj,cost,Fintype.sum_sum_type]

lemma vertex (G : SimpleGraph V) (v : V) (x : Slot V → ℝ) :
    (∑ j, (row G v j : ℝ)*x j) =
      (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), accept G x I) - x (.inr v) := by
  simp [Fintype.sum_sum_type,row,accept,ite_mul,sum_filter,sub_eq_add_neg]

lemma feasible : Feas (row G) (fun _ => (k:ℤ)) x ↔
    (∀ j, 0 ≤ x j) ∧ ∀ v,
      ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), accept G x I = x (.inr v) + k := by
  simp only [Feas,vertex,Int.cast_natCast,sub_eq_iff_eq_add',add_comm]

lemma prescribed : Feas (withTotal G) (rhs p k) x ↔
    Feas (row G) (fun _ => (k:ℤ)) x ∧ obj cost x = p := by
  constructor
  · rintro ⟨hn,he⟩
    exact ⟨⟨hn,fun i => he (some i)⟩,by simpa only [rhs,Int.cast_natCast,withTotal,obj] using he none⟩
  · rintro ⟨⟨hn,he⟩,ht⟩
    refine ⟨hn,?_⟩
    rintro (_|v)
    · simpa only [rhs,Int.cast_natCast,withTotal,obj] using ht
    · exact he v

lemma rigid (hx : Feas (row G) (fun _ => (k:ℤ)) x)
    (hy : Feas (row G) (fun _ => (k:ℤ)) y)
    (he : obj cost x = obj cost y) (hl : ∀ j, y j ≤ x j) : x = y := by
  have hh (I : Finset V) : y (.inl I) = x (.inl I) :=
    (sum_eq_sum_iff_of_le (s := univ) (fun I _ => hl (.inl I))).mp
      ((total y).symm.trans (he.symm.trans (total x))) I (mem_univ _)
  have ha : accept G y = accept G x := by funext I; simp [accept,hh]
  funext j
  cases j with
  | inl I => exact (hh I).symm
  | inr v =>
    have h := (feasible.mp hy).2 v
    rw [ha,(feasible.mp hx).2] at h
    exact add_right_cancel h

lemma fixed_bounded (G : SimpleGraph V) (p k : ℕ) :
    Antichain (withTotal G) (rhs p k) (fun _ => 0) := by
  intro x y hx hy
  obtain ⟨fx,ex⟩ := prescribed.mp hx.1
  obtain ⟨fy,ey⟩ := prescribed.mp hy.1
  exact rigid fx fy (ex.trans ey.symm)

lemma optimal_bounded (G : SimpleGraph V) :
    Antichain (row G) (fun _ => 1) cost := by
  intro x y hx hy
  exact rigid (k := 1) hx.1 hy.1 (le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1))

def encode (k : ℕ) (f : FracColoring G) : Slot V → ℝ
  | .inl I => k * f.w I
  | .inr v => k * ((∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), f.w I) - 1)

lemma encode_accept (k : ℕ) (f : FracColoring G) (I) :
    accept G (encode k f) I = k * f.w I := by
  by_cases a : G.IsIndepSet (I : Set V)
  · simp [accept,a,encode]
  · simp [accept,a,f.indep I a]

lemma encode_feas (k : ℕ) (f : FracColoring G) :
    Feas (row G) (fun _ => (k:ℤ)) (encode k f) := by
  rw [feasible]
  constructor
  · rintro (I|v)
    · exact mul_nonneg (Nat.cast_nonneg _) (f.nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (f.cover _))
  · intro v
    simp only [encode_accept,← Finset.mul_sum,encode]
    ring

lemma encode_cost (k : ℕ) (f : FracColoring G) :
    obj cost (encode k f) = k * f.weight := by
  simp only [total,encode,← Finset.mul_sum,FracColoring.weight]

lemma encode_fixed (f : FracColoring G) (hk : 0 < k) (hf : f.weight = (p:ℝ)/k) :
    Opt (withTotal G) (rhs p k) (fun _ => 0) (encode k f) := by
  refine ⟨prescribed.mpr ⟨encode_feas _ _,?_⟩,fun y _ => by simp [obj]⟩
  rw [encode_cost,hf,mul_div_cancel₀ _ (by positivity)]

lemma encode_optimal (f : FracColoring G) (hf : f.weight = fracChromaticNumber G) :
    Opt (row G) (fun _ => 1) cost (encode 1 f) := by
  refine ⟨encode_feas 1 f,fun z hz => ?_⟩
  obtain ⟨hn,he⟩ := (feasible (k := 1)).mp hz
  let g : FracColoring G := {
    w := accept G z
    nonneg := fun I => by unfold accept; split <;> [apply hn; exact le_rfl]
    indep := fun I h => by simp [accept,h]
    cover := fun v => by rw [he v,Nat.cast_one]; exact le_add_of_nonneg_left (hn _) }
  rw [encode_cost,Nat.cast_one,one_mul,hf,total]
  apply (fracChromaticNumber_le g).trans
  exact sum_le_sum fun I _ => by
    change accept G z I ≤ _
    unfold accept
    split <;> [exact le_rfl; apply hn]

end
end FracDenom.CoverMatrix
