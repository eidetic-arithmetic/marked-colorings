/-
Exact prices, including the joined endpoint, from a cover and one aligned block.
-/
import FracDenom.PlaneJumpBill

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {L : Fin (2*q+1) → V} {D : Fin (2*q+1) → Fin q}


structure Sharp (G : SimpleGraph V) (a b : V) (q : ℕ) : Prop where
  pos : 0 < q
  color : ∃ F : V → Option (Fin 2), Ends G a b F
  block : Block G a b q
  lower : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s}, ∀ f : Fold G Ω s,
    goal s #(f.colors a \ f.colors b) q ≤ Fintype.card Ω

theorem sharp {F : V → Option (Fin 2)} (p : Ends G a b F) (h : Block G a b q)
    (c : Cover G a b q L D) (l : 0 < q) : Sharp G a b q :=
  ⟨l,⟨F,p⟩,h,fun f => lower c l f⟩

lemma goal_zero (s q : ℕ) : goal s 0 q = 3*s := by simp [goal]

lemma rounded (hq : 0 < q) : goal s s q ≤ n ↔ (4*q-1)*s ≤ q*n := by
  have e : (4*q-1)*s+s = 4*q*s := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have r : (4*q-1)*s ≤ q*n ↔ (3*s+s)*q ≤ s+n*q := by constructor <;> intro h <;> linarith
  rw [r,← Nat.le_div_iff_mul_le hq,Nat.add_mul_div_right _ _ hq]
  unfold goal
  omega

variable [Fintype V] [DecidableEq V]

theorem Sharp.test (h : Sharp G a b q) (e : d ≤ s) :
    pairCount G a b s n (s-d) ↔ goal s d q ≤ n := by
  obtain ⟨F,p⟩ := h.color
  constructor
  · rintro ⟨Ω,i,j,f,rfl,t⟩
    have v := card_sdiff_add_card_inter (f.colors a) (f.colors b)
    rw [f.size,show #(f.colors a ∩ f.colors b) = s-d from t ()] at v
    simpa only [show #(f.colors a \ f.colors b) = d by omega] using h.lower f
  exact fun u => (upper p h.block h.pos e).pad u

theorem Sharp.named (h : Sharp G a b q) [Fintype Ω] [DecidableEq Ω]
    {A B : Finset Ω} (p : #A = s) (l : #B = s) :
    PairSets G a b s A B ↔ goal s #(A \ B) q ≤ Fintype.card Ω := by
  have w := card_sdiff_add_card_inter A B
  rw [PairSets.iff p l,show #(A ∩ B) = s- #(A \ B) by omega,h.test (by omega)]

theorem Sharp.before (h : Sharp G a b q) :
    HasFold G s n ↔ 3*s ≤ n := by
  classical
  constructor
  · rintro ⟨Ω,i,rfl,⟨f⟩⟩
    have o := h.lower f
    unfold goal at o
    have e := Nat.div_le_self (#(f.colors a \ f.colors b)) q
    omega
  intro l
  obtain ⟨Ω,i,j,f,v,_⟩ := (h.test (s := s) (n := n) (Nat.zero_le s)).mpr
    (by rwa [goal_zero])
  exact ⟨Ω,i,v,⟨f⟩⟩

theorem Sharp.after (h : Sharp G a b q) :
    HasFold (G ⊔ edge a b) s n ↔ (4*q-1)*s ≤ q*n := by
  obtain ⟨F,p⟩ := h.color
  rw [← pairCount.join_iff p.distinct,← rounded h.pos]
  simpa only [tsub_self] using h.test (n := n) (le_refl s)

theorem Sharp.values (h : Sharp G a b q) :
    fracChromaticNumber G = 3 ∧ fracChromaticNumber (G ⊔ edge a b) = (4*q-1:ℝ)/q := by
  constructor
  · simpa using Halves.fractional (p := 3) (q := 1) (G := G) (by decide)
      (fun s n => by rw [one_mul,h.before])
  simpa [Nat.cast_sub (show 1 ≤ 4*q by have := h.pos; omega)] using
    Halves.fractional (p := 4*q-1) (G := G ⊔ edge a b) h.pos (fun _ _ => h.after)

end FracDenom.PlaneJump
