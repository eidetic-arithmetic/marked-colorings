/-
The four classes of rows for a freely adjustable horizon.
Each summand of a controlled row gets its own copy of the allowance.
-/
import FracDenom.GuardSignal

open Finset
namespace FracDenom.Guard
open Branch
noncomputable section
open Classical

variable {W X I : Type} {d s : ℕ}

def pay (W X : Type) (M : ℕ) : Rule (Wire W X) := fun _ σ =>
  tally σ extra ≤ (M+1)*tally σ spare

def stop (W : Type) (b : X) : Rule (Wire W X) := fun s σ =>
  s ≤ tally σ (fun a => ¬ active a) +
      (tally σ (fun a => active a ∧ a (control b) = false) + tally σ extra)

def unlock (X : Type) (L : Row W) : Rule (Wire W X) := fun s σ =>
  s ≤ tally σ active + ∑ i, tally (main σ) (hit (L.body i))

def guard (W : Type) (L : Row X) : Rule (Wire W X) := fun s σ =>
  s ≤ tally σ (fun a => ¬ active a) +
    ∑ i, (tally σ (hit (select (L.body i))) + tally σ extra)

theorem pay_ok (W X : Type) (d M : ℕ) :
    Compiles (d+2) (3*(M+2)+1) (pay W X M) := by
  let T : Option (Fin (M+1)) → Term (Wire W X)
    | .none => {(aux 1,false)}
    | .some _ => {(aux 2,true)}
  have h (i) : (T i).card ≤ d+2 := by cases i <;> simp [T]
  have p := terms T h
  rw [Fintype.card_option,Fintype.card_fin] at p
  refine p.iff ?_
  intro s σ
  simp only [Fintype.sum_option,T,sing,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pay]
  have e : (fun a : Word W X => a (aux 1) = false) = fun a => ¬ extra a := by ext; simp [extra]
  rw [e]
  change s ≤ tally σ (fun a => ¬ extra a) + (M+1)*tally σ spare ↔ tally σ extra ≤ (M+1)*tally σ spare
  have := tally_not σ extra
  omega

theorem stop_ok (W : Type) (b : X) (d : ℕ) : Compiles (d+2) 10 (stop W b) := by
  let T : Fin 3 → Term (Wire W X) := ![{(aux 0,false)},select {(b,false)},{(aux 1,true)}]
  have h (i) : (T i).card ≤ d+2 := by
    fin_cases i
    · change ({(aux 0,false)} : Term (Wire W X)).card ≤ d+2
      simp
    · change (insert (aux 0,true) (lift control {(b,false)}) : Term (Wire W X)).card ≤ d+2
      exact (card_insert_le ..).trans ((Nat.succ_le_succ (lift_le ..)).trans (by simp))
    · change ({(aux 1,true)} : Term (Wire W X)).card ≤ d+2
      simp
  have p := terms T h
  rw [Fintype.card_fin] at p
  refine p.iff ?_
  intro s σ
  have e : (fun a : Word W X => a (aux 0) = false) = fun a => ¬ active a := by ext; simp [active]
  simp only [Fin.sum_univ_three,show T 0 = {(aux 0,false)} from rfl,
    show T 1 = select {(b,false)} from rfl,show T 2 = {(aux 1,true)} from rfl,
    sing,select_hit,e,stop,Function.comp_apply,add_assoc]
  rfl

theorem unlock_ok (X : Type) (L : Row W) (h : L.Small d) :
    Compiles (d+2) (4*(3*L.n+1)) (unlock X L) := by
  let T : Option (Fin L.n) → Term (Wire W X)
    | .none => {(aux 0,true)}
    | .some i => lift target (L.body i)
  have ht (i) : (T i).card ≤ d+2 := by
    cases i with
    | none => simp [T]
    | some i => exact (lift_le ..).trans ((h i).trans (by omega))
  refine ((terms T ht).weaken le_rfl (show _ ≤ 4*(3*L.n+1)
    by rw [Fintype.card_option,Fintype.card_fin]; omega)).iff ?_
  intro s σ
  simp only [Fintype.sum_option,T,map_tally,sing,unlock]
  rfl

theorem guard_ok (W : Type) (L : Row X) (h : L.Small d) :
    Compiles (d+2) (4*(3*L.n+1)) (guard W L) := by
  let T : Option (Fin L.n ⊕ Fin L.n) → Term (Wire W X)
    | .none => {(aux 0,false)}
    | .some (.inl i) => select (L.body i)
    | .some (.inr _) => {(aux 1,true)}
  have ht (i) : (T i).card ≤ d+2 := by
    rcases i with _|i|i
    · simp [T]
    · exact (card_insert_le ..).trans
        ((Nat.succ_le_succ ((lift_le ..).trans (h i))).trans (by omega))
    · simp [T]
  refine ((terms T ht).weaken le_rfl (show _ ≤ 4*(3*L.n+1)
    by rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]; omega)).iff ?_
  intro s σ
  have e : (fun a : Word W X => a (aux 0) = false) = fun a => ¬ active a := by ext; simp [active]
  simp only [guard,Fintype.sum_option,T,sing,Fintype.sum_sum_type,e,sum_add_distrib]
  rfl

end
end FracDenom.Guard
