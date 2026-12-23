/-
Relabel an ordered encoding in every possible way. The factorial
cancels against the number of injections into the places.
-/
import FracDenom.ShapeCode

open Finset SimpleGraph
namespace FracDenom.Shape

variable {V I A : Type} {w : ℕ} {a b : Code V w} {σ τ : Equiv.Perm V}

def label (a : Code V w) (σ : Equiv.Perm V) : Code V w :=
  ⟨(σ.toEmbedding.trans a.1).trans (change σ.symm).toEmbedding,fun v => a.2 (σ v)⟩

theorem match_of_eq (h : label a σ = label b τ) : Matches a b (σ.symm.trans τ) := by
  constructor
  · intro v
    have e := congrArg (fun c : Code V w => c.1 (σ.symm v)) h
    change change σ.symm (a.1 (σ (σ.symm v))) = change τ.symm (b.1 (τ (σ.symm v))) at e
    rw [Equiv.apply_symm_apply] at e
    rw [Equiv.trans_apply,← (change τ.symm).injective.eq_iff,← e]
    cases a.1 v with
    | none => rfl
    | some p =>
      change some (p.1,σ.symm p.2) = some (p.1,τ.symm (τ (σ.symm p.2)))
      rw [Equiv.symm_apply_apply]
  intro v
  have e := congrArg (fun c : Code V w => c.2 (σ.symm v)) h
  change a.2 (σ (σ.symm v)) = b.2 (τ (σ.symm v)) at e
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem unique_label {G : SimpleGraph V} (aG : Encodes G a) (h : label a σ = label a τ) :
    σ = τ := by
  have e := aG.rigid (match_of_eq h)
  ext v
  have := DFunLike.congr_fun e (σ v)
  simpa using this.symm

theorem encode_any [Fintype V] (G : SimpleGraph V) (h : TreewidthLE G w) :
    ∃ a : Code V w, Encodes G a := by
  cases isEmpty_or_nonempty V with
  | inr u => exact encode h
  | inl u =>
    exact ⟨⟨⟨isEmptyElim,fun {x} => isEmptyElim x⟩,isEmptyElim⟩,isEmptyElim,isEmptyElim,
      isEmptyElim,⟨fun v => isEmptyElim v,fun v => isEmptyElim v⟩,fun v => isEmptyElim v,
      fun v => isEmptyElim v⟩

variable [Fintype V] [Fintype I] [Fintype A]

def marked (G : I → SimpleGraph V) (P : I → A → V) :=
  ∀ i j (e : Equiv.Perm V), (∀ v u, (G j).Adj (e v) (e u) ↔ (G i).Adj v u) →
    (∀ x, e (P i x) = P j x) → i = j

omit [Fintype V] [Fintype I] [Fintype A] in
theorem inject (G : I → SimpleGraph V) (P : I → A → V) (d : marked G P)
    (a : I → Code V w) (g : ∀ i, Encodes (G i) (a i)) :
    Function.Injective (fun z : I × Equiv.Perm V =>
      (label (a z.1) z.2,fun x => z.2.symm (P z.1 x))) := by
  rintro ⟨i,σ⟩ ⟨j,τ⟩ h
  obtain ⟨f,t⟩ := Prod.mk.inj h
  have m := match_of_eq f
  have e := d i j _ ((g i).recover (g j) m) fun x => by
    rw [Equiv.trans_apply,show σ.symm (P i x) = τ.symm (P j x) from congrFun t x,
      Equiv.apply_symm_apply]
  subst j
  exact Prod.ext rfl (unique_label (g i) f)

def bound (w n : ℕ) := (2*n+1).choose n * ((w+1)*2^(w+1))^n

omit [Fintype I] [Fintype A] in
theorem card [DecidableEq V] (w : ℕ) :
    Fintype.card (Code V w) = (Fintype.card V).factorial * bound w (Fintype.card V) := by
  simp only [Code,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,Label,
    Fintype.card_finset,Index,Fintype.card_fin,Place,Fintype.card_option,
    Fintype.card_bool,Nat.descFactorial_eq_factorial_mul_choose,
    bound,mul_assoc]

theorem count (G : I → SimpleGraph V) (P : I → A → V) (d : marked G P)
    (g : ∀ i, TreewidthLE (G i) w) :
    Fintype.card I ≤ bound w (Fintype.card V) * (Fintype.card V)^(Fintype.card A) := by
  classical
  choose a f using fun i => encode_any (G i) (g i)
  have u := Fintype.card_le_of_injective _ (inject G P d a f)
  rw [Fintype.card_prod,Fintype.card_prod,card,Fintype.card_perm,Fintype.card_fun,
    mul_comm (Fintype.card I),mul_assoc] at u
  exact Nat.le_of_mul_le_mul_left u (Nat.factorial_pos _)

theorem plain (G : I → SimpleGraph V)
    (d : ∀ i j (e : Equiv.Perm V), (∀ v u, (G j).Adj (e v) (e u) ↔ (G i).Adj v u) → i = j)
    (g : ∀ i, TreewidthLE (G i) w) : Fintype.card I ≤ bound w (Fintype.card V) := by
  simpa using count G (fun _ (x : Empty) => x.elim) (fun i j e z _ => d i j e z) g

end FracDenom.Shape
