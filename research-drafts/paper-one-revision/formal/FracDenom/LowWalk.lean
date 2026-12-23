/-
Two lists joined by the required number of short exchanges.
The active relation will instead insist on a constant sequence.
-/
import FracDenom.LowDouble

open Finset
namespace FracDenom.Low
open Interpolation Switch Swing

variable {n s k m : ℕ}

theorem route {X Y : Palette n s} (he : Close X.val Y.val (m*(n-2*s))) :
    ∃ P : ℕ → Palette n s, P 0 = X ∧ P m = Y ∧ ∀ i < m, near (P i) (P (i+1)) := by
  induction m generalizing X with
  | zero =>
    rw [zero_mul] at he
    exact ⟨fun _ => X,rfl,Subtype.ext (he.eq X.property Y.property),by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul m,add_comm (m*_)] at he
    obtain ⟨B,hb,hx,hy,_⟩ := middle X.property Y.property he
    obtain ⟨P,he,hl,h⟩ := ih (X := ⟨B,hb⟩) hy
    let Q : ℕ → Palette n s
      | 0 => X
      | i+1 => P i
    refine ⟨Q,rfl,hl,?_⟩
    rintro (_|i) hi
    · change near X (P 0)
      rw [he]
      exact hx
    exact h i (Nat.lt_of_succ_lt_succ hi)

def step (i j : Fin (k+1)) := i.val+1 = j.val

def ends (k : ℕ) : Bool → Fin (k+1) := marks 0 (Fin.last k)

theorem ends_inj (hk : 0 < k) : Function.Injective (ends k) :=
  marks_inj (fun e => hk.ne (congrArg Fin.val e))

theorem fixed (Y : Fin (k+1) → Palette n s) (h : ∀ i j, step i j → Y i = Y j) :
    Y 0 = Y (Fin.last k) := by
  suffices ∀ i, ∀ hi : i < k+1, Y 0 = Y ⟨i,hi⟩ from this k (by omega)
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    exact (ih (by omega)).trans (h _ _ rfl)

theorem constant (k : ℕ) (X : Bool → Palette n s) :
    (∃ Y : Fin (k+1) → Palette n s,
      (∀ i j, step i j → Y i = Y j) ∧ Y ∘ ends k = X) ↔ binary Eq X := by
  constructor
  · rintro ⟨Y,h,rfl⟩
    exact fixed Y h
  intro e
  exact ⟨fun _ => X false,fun _ _ _ => rfl,by funext i; cases i; exact rfl; exact e⟩

theorem between {f : ℕ → ℕ} (h : Scale f k) (hn : f s ≤ n) (X : Bool → Palette n s) :
    ∃ Y : Fin (k+1) → Palette n s,
      (∀ i j, step i j → near (Y i) (Y j)) ∧ Y ∘ ends k = X := by
  obtain ⟨P,hx,hy,hp⟩ := route (X := X false) (Y := X true) (reach h hn _ _)
  refine ⟨fun i => P i.val,fun i j e => ?_,by funext i;cases i; exact hx; exact hy⟩
  unfold step at e
  change near (P i.val) (P j.val)
  rw [← e]
  exact hp i.val (by omega)

end FracDenom.Low
