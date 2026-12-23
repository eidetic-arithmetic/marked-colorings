/-
A common Boolean switch for an entire trial system. With the switch off
the old, compared, and displayed bits coincide. With it on, the compared
bits can all vanish while the displayed bits are arbitrary.
-/
import FracDenom.FreeSystem

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors

variable {W C E Ω : Type} {s : ℕ} [Fintype Ω]
    {p : Ω → ℝ} {σ : Ω → W → Bool}

lemma mass_zero (hn : ∀ o, 0 ≤ p o) (w : W) :
    mass p σ w = 0 ↔ ∀ o, p o ≠ 0 → σ o w = false := by
  unfold mass
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hn o)]
  constructor
  · intro he o ho
    by_contra hx
    exact ho (he o (mem_filter.mpr ⟨mem_univ _,by simpa using hx⟩))
  · intro he o ho
    by_contra hz
    exact Bool.false_ne_true ((he _ hz).symm.trans (mem_filter.mp ho).2)

lemma mass_congr {v w : W} (h : ∀ o, p o ≠ 0 → σ o v = σ o w) :
    mass p σ v = mass p σ w := by
  unfold mass; rw [Finset.sum_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases ho : p o = 0
  · simp [ho]
  · rw [h o ho]

lemma freq_zero {τ : Fin s → W → Bool} (w : W) (h : ∀ i, τ i w = false) :
    freq τ w = 0 := by simp [freq,h]

lemma freq_full {τ : Fin s → W → Bool} (w : W) (h : ∀ i, τ i w = true) :
    freq τ w = s := by simp [freq,h]

lemma batch_uniform {Y : Sys W C E} {τ : Fin s → W → Bool} (h : Batch Y τ)
    (hs : 1 ≤ s) : Y.Meets (fun _ : Fin s => 1 / (s : ℝ)) τ := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨fun _ => by positivity,by simp [hp.ne'],fun i _ => h.1 i,fun e => ?_⟩
  have he := h.2 e
  unfold freq at he
  simp only [Finset.sum_const,nsmul_eq_mul,he]

lemma uniform_mass (τ : Fin s → W → Bool) (w : W) :
    mass (fun _ : Fin s => 1 / (s : ℝ)) τ w = (freq τ w : ℝ) / s := by
  simp [mass,freq,div_eq_mul_inv]

namespace Conditional

abbrev Bit (W : Type) := Bool ⊕ W × Fin 7
abbrev Row (W C : Type) := C ⊕ Unit ⊕ W × Fin 4
abbrev off : Bit W := .inl false
abbrev gate : Bit W := .inl true
abbrev x (w : W) : Bit W := .inr (w,0)
abbrev share (w : W) : Bit W := .inr (w,1)
abbrev y (w : W) : Bit W := .inr (w,2)
abbrev left (w : W) : Bit W := .inr (w,3)
abbrev right (w : W) : Bit W := .inr (w,4)
abbrev remL (w : W) : Bit W := .inr (w,5)
abbrev remR (w : W) : Bit W := .inr (w,6)

def add (a b c : Bit W) : Fin 3 → Bit W × Bool := ![(a,true),(b,true),(c,false)]

def sys (Y : Sys W C E) : Sys (Bit W) (Row W C) E where
  lit
    | .inl d => fun j => (x (Y.lit d j).1,(Y.lit d j).2)
    | .inr (.inl _) => add off off off
    | .inr (.inr (w,i)) =>
        ![add (share w) (left w) (x w),add (share w) (right w) (y w),
          add (left w) (remL w) gate,add (right w) (remR w) gate] i
  eqn e := (share (Y.eqn e).1,share (Y.eqn e).2)

lemma add_iff (τ : Bit W → Bool) (a b c : Bit W) :
    (∃! j, Holds τ (add a b c j)) ↔ (τ a).toNat + (τ b).toNat = (τ c).toNat := by
  rw [add,SectorProg.triple_iff]
  simp only [Holds]; cases τ a <;> cases τ b <;> cases τ c <;> decide

variable (Y : Sys W C E)

def matchesRow (τ : Bit W → Bool) (w : W) : Prop :=
  (τ (share w)).toNat + (τ (left w)).toNat = (τ (x w)).toNat ∧
  (τ (share w)).toNat + (τ (right w)).toNat = (τ (y w)).toNat ∧
  (τ (left w)).toNat + (τ (remL w)).toNat = (τ gate).toNat ∧
  (τ (right w)).toNat + (τ (remR w)).toNat = (τ gate).toNat

lemma ok (τ : Bit W → Bool) :
    (sys Y).Ok τ ↔ Y.Ok (τ ∘ x) ∧ τ off = false ∧ ∀ w, matchesRow τ w := by
  constructor
  · intro h
    refine ⟨fun d => h (.inl d),?_,fun w => ?_⟩
    · have he := (add_iff τ off off off).mp (h (.inr (.inl ())))
      cases e : τ off <;> simp [e] at he ⊢
    · exact ⟨(add_iff _ _ _ _).mp (h (.inr (.inr (w,0)))),
        (add_iff _ _ _ _).mp (h (.inr (.inr (w,1)))),
        (add_iff _ _ _ _).mp (h (.inr (.inr (w,2)))),
        (add_iff _ _ _ _).mp (h (.inr (.inr (w,3))))⟩
  · rintro ⟨hok,hf,hr⟩ (d|_|⟨w,i⟩)
    · exact hok d
    · exact (add_iff τ off off off).mpr (by simp [hf])
    · obtain ⟨h0,h1,h2,h3⟩ := hr w
      fin_cases i
      · exact (add_iff _ _ _ _).mpr h0
      · exact (add_iff _ _ _ _).mpr h1
      · exact (add_iff _ _ _ _).mpr h2
      · exact (add_iff _ _ _ _).mpr h3

lemma locked {τ : Bit W → Bool} (ht : (sys Y).Ok τ) (hg : τ gate = false) (w : W) :
    τ (x w) = τ (share w) ∧ τ (y w) = τ (share w) := by
  have hi : Function.Injective Bool.toNat := by decide
  obtain ⟨h0,h1,h2,h3⟩ := (ok Y τ).mp ht |>.2.2 w
  rw [hg] at h2 h3
  simp only [Bool.toNat_false] at h2 h3
  constructor <;> apply hi <;> omega

def keep (τ : W → Bool) : Bit W → Bool
  | .inl _ => false
  | .inr (w,j) => ![τ w,τ w,τ w,false,false,false,false] j

def release (τ ρ : W → Bool) : Bit W → Bool
  | .inl b => b
  | .inr (w,j) => ![τ w,false,ρ w,τ w,ρ w,!τ w,!ρ w] j

lemma keep_ok {τ : W → Bool} (h : Y.Ok τ) : (sys Y).Ok (keep τ) := by
  refine (ok _ _).mpr ⟨h,rfl,fun w => ?_⟩
  simp [matchesRow,keep]

lemma release_ok {τ : W → Bool} (h : Y.Ok τ) (ρ : W → Bool) : (sys Y).Ok (release τ ρ) := by
  refine (ok _ _).mpr ⟨h,rfl,fun w => ?_⟩
  simp only [matchesRow,release,Matrix.cons_val]
  cases τ w <;> cases ρ w <;> decide

end Conditional
end FracDenom.Direct
