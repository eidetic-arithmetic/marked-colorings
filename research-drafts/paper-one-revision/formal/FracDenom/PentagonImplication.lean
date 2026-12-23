/-
Finite implications on the strict side of five halves and
their transfer to any graph price there.
-/
import FracDenom.PentagonOmission

open Finset SimpleGraph
namespace FracDenom.Pentagon
open Swing Interpolation Rings

variable {a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

def Entails (H : Finset (ℕ × ℕ)) (t n : ℕ) :=
  ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    (∀ h ∈ H, HasFold G h.1 h.2) → HasFold G t n

theorem one (h : 2*n = 5*t+1) : ∃ b, t = fold b ∧ n = size b := by
  exact ⟨t/2,by unfold fold; omega,by unfold size; omega⟩

theorem spare (hp : fold b ≤ p) : HasFold (trial b p) (fold b) (size b+1) := by
  unfold fold size at *
  cases b with
  | zero =>
    have hv := offered (a := 1) (b := 0) (p := p) (by omega) (by decide)
    exact Descent.lower (by decide) (Descent.lower (by decide) hv)
  | succ b =>
    have hv := (even_offer (b := b+1) (a := b+1) (p := p) (by omega) (by omega)).add
      (offered (a := 0) (by omega) (by omega))
    unfold fold size at hv
    convert hv using 1

theorem implication {H : Finset (ℕ × ℕ)} (hh : ∀ h ∈ H, 5*h.1 < 2*h.2)
    (h : 2*n = 5*t+1) : Entails H t n ↔ (t,n) ∈ H := by
  refine ⟨fun he => ?_,fun hm _ _ _ hu => hu _ hm⟩
  obtain ⟨b,rfl,rfl⟩ := one h
  by_contra hn
  let p := H.sup Prod.fst
  apply failure b p
  apply he _ inferInstance
  intro u hu
  have hw := hh u hu
  by_cases e : u.1 = fold b
  · have he : u.2 ≠ size b :=
      fun hc => hn ((Prod.ext e hc : u = (fold b,size b)) ▸ hu)
    have hx : u.1 ≤ p := Finset.le_sup (f := Prod.fst) hu
    rw [e] at hx ⊢
    exact (spare hx).pad (by unfold size fold at *; omega)
  exact fit (Finset.le_sup (f := Prod.fst) hu) e hw

theorem gap (hf : Price f) (hh : ∀ s, 0 < s → 5*s < 2*f s)
    (ht : 2*f t = 5*t+1) : Erasure.Gap f t := by
  obtain ⟨b,rfl,hn⟩ := one ht
  obtain ⟨p,hp,hs⟩ := Erasure.choose_step hf (fold b)
  refine ⟨_,inferInstance,trial b (2*p),?_,fun s he => ?_⟩
  · rw [hn,← not_le,foldPrice.le]
    exact failure _ _
  refine hs.extend (Erasure.singleton hp) _ ?_ s (mt mem_singleton.mp he)
  intro i hi hl he
  exact (fit hl.le (mt mem_singleton.mpr he) (hh i hi)).bound

theorem independent (hf : Price f) (hh : ∀ s, 0 < s → 5*s < 2*f s)
    (he : ∀ t ∈ E, 2*f t = 5*t+1) : Universal f E := by
  refine (Low.unrestricted ..).mpr ⟨?_,hf,fun t ht => gap hf hh (he _ ht)⟩
  have := hh 1 Nat.one_pos
  omega

end FracDenom.Pentagon
