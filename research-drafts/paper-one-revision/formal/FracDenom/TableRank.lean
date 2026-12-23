/-
Injectivity of the inclusion sums. Exchange two letters,
induct on the size of the small sets, and use one equation
to recover the final constant.
-/
import FracDenom.ProductPath

open Finset
namespace FracDenom.Interpolation
open Palettes
variable {Ω : Type} [DecidableEq Ω] {U A B : Finset Ω} {x y : Ω}
    {a t : ℕ} {f : Finset Ω → ℤ}

theorem split_sum (hx : x ∉ A) (a : ℕ) (f : Finset Ω → ℤ) :
    ∑ T ∈ (insert x A).powersetCard (a+1), f T =
      (∑ T ∈ A.powersetCard (a+1), f T) + ∑ T ∈ A.powersetCard a, f (insert x T) := by
  rw [powersetCard_succ_insert hx,sum_union,sum_image]
  · intro B hB C hC he
    have hb : x ∉ B := fun e => hx ((mem_powersetCard.mp hB).1 e)
    have hc : x ∉ C := fun e => hx ((mem_powersetCard.mp hC).1 e)
    simpa [hb,hc] using congrArg (·.erase x) he
  apply disjoint_left.mpr
  intro T ht hu
  obtain ⟨S,_,rfl⟩ := mem_image.mp hu
  exact hx ((mem_powersetCard.mp ht).1 (mem_insert_self ..))

theorem constant_on
    (hf : ∀ ⦃x y A B⦄, A ∈ U.powersetCard a → B ∈ U.powersetCard a →
      Change x y A B → f A = f B)
    (ha : A ∈ U.powersetCard a) (hb : B ∈ U.powersetCard a) : f A = f B := by
  induction h : (A \ B).card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases e : A = B
    · rw [e]
    obtain ⟨x,y,C,hc,hl,hd,_,hu⟩ := closer
      ((mem_powersetCard.mp ha).2.trans (mem_powersetCard.mp hb).2.symm) e
    have he : C ∈ U.powersetCard a := mem_powersetCard.mpr
      ⟨hu.trans (union_subset (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1),
        hl.trans (mem_powersetCard.mp ha).2⟩
    exact (hf ha he hc).trans (ih _ (hd.trans_eq h) he rfl)

theorem rank (hat : a ≤ t) (hn : t+a ≤ U.card)
    (hf : ∀ X ∈ U.powersetCard t, ∑ T ∈ X.powersetCard a, f T = 0) :
    ∀ A ∈ U.powersetCard a, f A = 0 := by
  induction a generalizing t U f with
  | zero =>
    obtain ⟨X,hX⟩ := powersetCard_nonempty.mpr (show t ≤ U.card by omega)
    simpa using hf X hX
  | succ a ih =>
    have he : ∀ ⦃x y A B⦄, A ∈ U.powersetCard (a+1) → B ∈ U.powersetCard (a+1) →
        Change x y A B → f A = f B := by
      intro x y A B ha hb h
      obtain ⟨ha,ea⟩ := mem_powersetCard.mp ha
      have hx := ha h.old
      have hy := (mem_powersetCard.mp hb).1 h.used
      let W := (U.erase x).erase y
      have hw : t-1+a ≤ W.card := by
        unfold W
        rw [card_erase_of_mem (mem_erase.mpr ⟨h.ne.symm,hy⟩),card_erase_of_mem hx]
        omega
      have hh (X) (hX : X ∈ W.powersetCard (t-1)) :
          ∑ T ∈ X.powersetCard a, (f (insert x T) - f (insert y T)) = 0 := by
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hX
        have hn₁ : x ∉ X := fun e => notMem_erase x U (mem_of_mem_erase (hs e))
        have hn₂ : y ∉ X := fun e => notMem_erase _ _ (hs e)
        have hu : X ⊆ U := hs.trans ((erase_subset ..).trans (erase_subset ..))
        have h₁ := hf (insert x X) (mem_powersetCard.mpr
          ⟨insert_subset hx hu,by rw [card_insert_of_notMem hn₁]; omega⟩)
        have h₂ := hf (insert y X) (mem_powersetCard.mpr
          ⟨insert_subset hy hu,by rw [card_insert_of_notMem hn₂]; omega⟩)
        rw [split_sum hn₁] at h₁
        rw [split_sum hn₂] at h₂
        rw [sum_sub_distrib]
        omega
      have hd : A.erase x ∈ W.powersetCard a := by
        refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem h.old]; omega⟩
        intro z hz
        exact mem_erase.mpr ⟨fun e => h.fresh (e ▸ mem_of_mem_erase hz),
          mem_erase.mpr ⟨(mem_erase.mp hz).1,ha (mem_of_mem_erase hz)⟩⟩
      have hg := ih (f := fun T => f (insert x T) - f (insert y T)) (by omega) hw hh _ hd
      have e : insert y (A.erase x) = B := by ext z; simp [h.entry z]
      rwa [insert_erase h.old,e,sub_eq_zero] at hg
    intro A ha
    obtain ⟨X,hX⟩ := powersetCard_nonempty.mpr (show t ≤ U.card by omega)
    have hm := hf X hX
    rw [sum_congr (s₂ := X.powersetCard (a+1)) (g := fun _ => f A) rfl
      (fun _ hu => constant_on he (powersetCard_mono (mem_powersetCard.mp hX).1 hu) ha),
      sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp hX).2] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast (Nat.choose_pos hat).ne')

end FracDenom.Interpolation
