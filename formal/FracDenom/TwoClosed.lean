/-
A closed collection of signed distances. Only triangle inequalities
on the doubled index set and the natural pairwise bounds are used.
-/
import FracDenom.TwoChoose

open Finset
namespace FracDenom.Two

abbrev Lengths (V : Type) := V → V → Bool → ℕ

structure Closed {V : Type} (n : ℕ) (a : V → ℕ) (D : Lengths V) : Prop where
  room : ∀ i, a i ≤ n
  swap : ∀ i j b, D i j b = D j i b
  add : ∀ i j k b c, D i k (b ^^ c) ≤ D i j b + D j k c
  parity : ∀ i j b, D i j b % 2 = (a i + a j + (if b then n else 0)) % 2
  circuit : ∀ i, n ≤ D i i true
  cap : ∀ i j, D i j false ≤ a i+a j
  ceil : ∀ i j, D i j false+a i+a j ≤ 2*n
  gap : ∀ i j, D i j true+a i ≤ n+a j

def Allows {V : Type} (n : ℕ) (D : Lengths V) (i j : V) (d : ℕ) :=
  d ≤ D i j false ∧ n ≤ d + D i j true

variable {V Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {n : ℕ} {a : V → ℕ} {D : Lengths V} {i j k : V}
    (h : Closed n a D)
include h

namespace Closed

theorem bound (i j : V) : Bounds n (a i) (a j) (n-D i j true) (D i j false) := by
  have h₁ := h.cap i j
  have h₂ := h.ceil i j
  have h₃ := h.gap i j
  have h₄ := h.gap j i
  rw [h.swap j i] at h₄
  have h₅ := h.parity i j true
  have h₆ := h.parity i j false
  simp only [ite_true,Bool.false_eq_true,ite_false,add_zero] at h₅ h₆
  have h₇ : n ≤ D i j false + D i j true :=
    (h.circuit i).trans ((h.add i j i false true).trans_eq (by rw [h.swap j i]))
  refine ⟨by omega,?_,?_⟩ <;> constructor <;> omega

theorem flip {d : ℕ} (hd : Allows n D i j d) : Allows n D j i d := by
  rw [Allows,h.swap j i,h.swap j i]
  exact hd

theorem same (i : V) : Allows n D i i 0 :=
  ⟨Nat.zero_le _,by simpa using h.circuit i⟩

theorem extend_pair (hn : Fintype.card Ω = n) {A B : Finset Ω}
    (ha : A.card = a i) (hb : B.card = a j) (hd : Allows n D i j (dist A B)) (k : V) :
    ∃ C : Finset Ω, C.card = a k ∧ Allows n D i k (dist A C) ∧ Allows n D j k (dist B C) := by
  have he := natural A B
  rw [ha,hb,hn] at he
  have h₁ := h.add i k j true false
  have h₂ := h.add i k j false true
  have h₃ := h.add i k j false false
  have h₄ := h.add i k j true true
  rw [h.swap k j] at h₁ h₂ h₃ h₄
  change D i j true ≤ _ at h₁ h₂
  change D i j false ≤ _ at h₃ h₄
  have hg (v : V) : D v k true ≤ n := by
    have hh := h.gap v k
    have hj := h.gap k v
    rw [h.swap k v] at hj
    omega
  have hi := hg i
  have hj := hg j
  obtain ⟨ht,hu⟩ := hd
  obtain ⟨x,y,hx,hx',hy,hy',ex,ey,hl,hr,hm,hs⟩ := choose_both
    (h.bound i k) (h.bound j k) he (by omega) (by omega) (by omega) (by omega)
  obtain ⟨C,hc,hA,hB⟩ := regions A B ha hb rfl hn ex ey hl hr hm hs
  refine ⟨C,hc,?_⟩
  rw [hA,hB]
  exact ⟨⟨hx',by omega⟩,⟨hy',by omega⟩⟩

end Closed
end FracDenom.Two
