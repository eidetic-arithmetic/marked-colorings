/-
Exact independent sets on every least-surcharge schedule at all integer prices from three.
-/
import FracDenom.IntegerLineFirst

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}
open Swing Interpolation
variable {q h d L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ} {T : AddSubmonoid ℕ}

open Atoms

def Allowed (c d : ℕ) (T : AddSubmonoid ℕ) (t : ℕ) :=
  0 < t ∧ ((t < d ∧ (c = 3 → t+1 < d)) ∨ Atom T t)

theorem classify (a : First T d) (hc : 3 ≤ c) :
    Universal (base c T) E ↔ ∀ t ∈ E, Allowed c d T t := by
  constructor
  · intro hu t ht
    obtain ⟨k,hk⟩ := input hu ht
    refine ⟨hk.pos_fold,?_⟩
    rcases necessary a hu ht with hl|ha
    · exact Or.inl ⟨hl,(base_first a c).rise hu ht hl⟩
    exact Or.inr ha
  intro h
  have hf := price hc a.pos a.mem
  refine (Low.unrestricted ..).mpr ⟨by simpa using room hc T 1,hf,?_⟩
  intro t ht
  obtain ⟨hp,he⟩ := h _ ht
  rcases he with ⟨hl,hr⟩|ha
  · apply (base_first a c).early hc hf hp hl _ hr
    exact congrArg (c*t+·) (gap_one (show t ∉ T from fun e => hl.not_ge (a.least _ hp e)))
  exact Erasure.gap (Atoms.remove a hc hp ha)

theorem loose_prefix (a : First T d) (hc : 3 ≤ c) (hl : L < d) :
    Universal (base c T) (Icc 1 L) ↔ (c = 3 → 1 < d → L+1 < d) := by
  refine ⟨fun hu => ((base_first a c).limit hu).2,fun h => (classify a hc).mpr ?_⟩
  intro t ht
  have h1 := mem_Icc.mp ht
  refine ⟨h1.1,Or.inl ⟨by omega,fun e => ?_⟩⟩
  have := h e (by omega)
  omega

theorem periodic (hd : 0 < d) (hc : 3 ≤ c) (hl : L < d) :
    Universal (base c (multiples d)) (Icc 1 L) ↔ (c = 3 → 1 < d → L+1 < d) :=
  loose_prefix (multiples_first hd) hc hl

theorem tail (hd : 0 < d) (hc : 3 ≤ c) :
    Universal (base c (tailMonoid d)) (Icc 1 L) ↔
      L < 2*d ∧ (c = 3 → 1 < d → L+1 < d) := by
  refine ⟨(base_first (tail_first hd) c).limit,fun h => (classify (tail_first hd) hc).mpr ?_⟩
  intro t ht
  obtain ⟨ht,hl⟩ := mem_Icc.mp ht
  refine ⟨ht,?_⟩
  rcases lt_or_ge t d with he|he
  · exact Or.inl ⟨he,fun e => (Nat.succ_le_succ hl).trans_lt (h.2 e (ht.trans_lt he))⟩
  right
  refine ⟨Or.inr he,fun a ha b hb hab => ?_⟩
  change a = 0 ∨ d ≤ a at ha
  change b = 0 ∨ d ≤ b at hb
  omega

theorem range_iff (hd : 0 < d) (hc : 3 ≤ c) :
    (∃ f, FirstTight c f d ∧ Universal f (Icc 1 L)) ↔
      L < 2*d ∧ (c = 3 → 1 < d → L+1 < d) :=
  ⟨fun ⟨_,a,hu⟩ => a.limit hu,
    fun h => ⟨_,base_first (tail_first hd) c,(tail hd hc).mpr h⟩⟩

end FracDenom.IntegerLine
