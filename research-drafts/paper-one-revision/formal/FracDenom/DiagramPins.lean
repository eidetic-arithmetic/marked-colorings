/-
Setting controls equal to zero removes exactly the forbidden
generators. Conversely, every surviving expression fits inside
the common box, with all unused Boolean controls at full value.
-/
import FracDenom.DiagramSystem

open Finset
namespace FracDenom.Diagram

variable {J R : Type} {m : ℕ} {M : Family J m} {L : ℕ}

def Locked {B : Type} [Zero B] (T : Finset J) (x : Index J R m → B) :=
  x (ctrl none) = 0 ∧ ∀ j ∈ T, x (ctrl (some j)) = 0

def flags [DecidableEq J] {B : Type} [Zero B] (T : Finset J) (s b : B) : Option J → B
  | none => b
  | some j => if j ∈ T then 0 else s

namespace ListOf

variable [Fintype R] [DecidableEq J] {A : ListOf M R}
    {T : Finset J} {s : ℝ} {t : R → ℝ} {x : Index J R m → ℝ}

theorem Feasible.decode (e : A.Feasible L s x) (h : Locked T x) :
    A.Weights T s (x ∘ coeff) ∧ ∀ i, A.observation (x ∘ coeff) i = x (out i) := by
  have h0 (r) : 0 ≤ (x ∘ coeff) r := (e.box _).1
  have he : A.degree (x ∘ coeff) = s :=
    e.bound.antisymm (by simpa [h.1] using e.fill)
  refine ⟨⟨h0,A.off h0 (fun j hj => (e.gate j).trans_eq (h.2 j hj)),he⟩,fun i => ?_⟩
  have eq := e.close i
  rw [h.1,mul_zero,abs_nonpos_iff,sub_eq_zero] at eq
  exact eq.symm

theorem pack {b : ℝ} {z : Fin m → ℝ} (hb : 0 ≤ b ∧ b ≤ s)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ s) (ht : ∀ r, 0 ≤ t r)
    (hdeg : A.degree t ≤ s)
    (hf : s - A.degree t ≤ (↑(L+1:ℕ):ℝ)*b)
    (hc : ∀ i, |z i - A.observation t i| ≤ (↑(L+1:ℕ):ℝ)*b)
    (ha : ∀ j ∈ T, A.banned t j ≤ 0) :
    A.Feasible L s (put z t (flags T s b)) := by
  refine ⟨?_,hdeg,hf,hc,?_⟩
  · rintro (j|i|r)
    · rcases j with _|j
      · exact hb
      · have hs : 0 ≤ s := hb.1.trans hb.2
        by_cases h : j ∈ T <;> simp [put,flags,hs,h]
    · exact hz _
    · exact ⟨ht _,(A.component ht r).trans hdeg⟩
  · intro j
    change A.banned t j ≤ if j ∈ T then 0 else s
    split
    · exact ha _ ‹_›
    · exact (A.bans ht _).2.trans hdeg

theorem integer (A : ListOf M R) {s : ℕ} {z : Fin m → ℕ} (L : ℕ) :
    (s,z) ∈ M T ↔ ∃ n : Index J R m → ℕ,
      A.Feasible L s (fun i => n i) ∧ Locked T n ∧ ∀ i, n (out i) = z i := by
  rw [A.mem_iff]
  constructor
  · rintro ⟨n,hn,he⟩
    have hz (i) : 0 ≤ (z i:ℝ) ∧ (z i:ℝ) ≤ s := ⟨Nat.cast_nonneg _,by
      rw [← he i]; exact (A.upper hn.pos i).trans_eq hn.total⟩
    let y := put z n (flags T s 0)
    have hy : (fun i => (y i : ℝ)) =
        put (fun i => (z i:ℝ)) (fun r => (n r:ℝ)) (flags T (s:ℝ) 0) := by
      funext i
      rcases i with (_|_)|_|_ <;> simp [y,put,flags]
    refine ⟨y,?_,⟨rfl,fun j hj => by simp [y,ctrl,put,flags,hj]⟩,fun _ => rfl⟩
    rw [hy]
    exact pack ⟨le_rfl,Nat.cast_nonneg _⟩ hz hn.pos hn.total.le
      (by rw [hn.total]; simp) (fun i => by rw [he]; simp)
      (fun j hj => (hn.allowed j hj).le)
  · rintro ⟨n,hn,hk,he⟩
    have h0 : Locked T (fun i => (n i:ℝ)) :=
      ⟨by simp only [hk.1,Nat.cast_zero],fun j hj => by simp only [hk.2 j hj,Nat.cast_zero]⟩
    obtain ⟨hw,ho⟩ := hn.decode h0
    exact ⟨n ∘ coeff,hw,fun i => (ho i).trans (congrArg Nat.cast (he i))⟩

theorem controls (A : ListOf M R) (L : ℕ) :
    ∃ n : Index J R m → ℕ, A.Feasible L 1 (fun i => n i) ∧ ∀ j, n (ctrl j) = 1 := by
  let n := put (fun _ => (0:ℕ)) (fun _ => 0) (flags (∅ : Finset J) 1 1) (R := R) (m := m)
  have he : (fun i => (n i:ℝ)) = put (fun _ => (0:ℝ)) (fun _ => 0) (flags ∅ 1 1) := by
    funext i; rcases i with (_|_)|_|_ <;> simp [n,put,flags]
  refine ⟨n,?_,fun j => by cases j <;> simp [n,ctrl,put,flags]⟩
  rw [he]
  exact pack ⟨zero_le_one,le_rfl⟩ (fun _ => by simp) (fun _ => le_rfl)
    (by simp [degree]) (by simp [degree]) (fun _ => by simp [observation]; positivity) (by simp)

end ListOf
end FracDenom.Diagram
