/-
At any rational slope above two the same connected graph can prescribe
the entire monoid of tight orders and attain the rounded lower bound
on every remaining residue class.
-/
import FracDenom.CirclePrice

open SimpleGraph
namespace FracDenom.Rings

variable {p k s t : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : Ratio p k)
include h

theorem multiple (hc : fracChromaticNumber G = (p:ℝ)/k) (ht : TightFold G s) : k ∣ s := by
  obtain ⟨n,-,he⟩ := ht
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h.den.ne'
  rw [hc,div_mul_eq_mul_div] at he
  have e : n*k = p*s := by exact_mod_cast (eq_div_iff hk).mp he
  exact h.reduced.symm.dvd_of_dvd_mul_left (e ▸ dvd_mul_left _ _)

theorem tight_at (hc : fracChromaticNumber G = (p:ℝ)/k) (t : ℕ) :
    TightFold G (k*t) ↔ foldPrice G (k*t) = p*t := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h.den.ne'
  rw [foldPrice.tight_iff,hc,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hk,← Nat.cast_mul,
    Nat.cast_inj]

structure Curve (p k : ℕ) (A : ℕ → Prop) [DecidablePred A] (G : SimpleGraph V) : Prop where
  connected : G.Connected
  degree : DegLE G (15*p-1)
  chi : fracChromaticNumber G = (p:ℝ)/k
  at_order : ∀ s : ℕ, foldPrice G s = roundUp p k s +
    if k ∣ s ∧ ¬ A (s/k) then 1 else 0

variable {A : ℕ → Prop} [DecidablePred A]

theorem Curve.tight (e : Curve p k A G) (t : ℕ) : TightFold G (k*t) ↔ A t := by
  rw [tight_at h e.chi,e.at_order,rounded_mul h.den,Nat.mul_div_cancel_left _ h.den]
  by_cases ht : A t <;> simp [ht]

theorem Curve.exact (e : Curve p k A G) (s : ℕ) :
    TightFold G s ↔ ∃ t, A t ∧ s = k*t := by
  refine ⟨fun ht => ?_,?_⟩
  · obtain ⟨t,rfl⟩ := multiple h e.chi ht
    exact ⟨t,(e.tight h _).mp ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩; exact (e.tight h _).mpr ht

theorem curve [NeZero p] (hc : G.Connected) (hd : DegLE G 4) (ha : ∃ t, A t ∧ 0 < t)
    (hf : ∀ t, foldPrice G t = if A t then 3*t else 3*t+1) :
    Curve p k A (graph p k G) := by
  obtain ⟨t,ht,hp⟩ := ha
  have hb (n) : foldPrice G n ≤ 3*n+1 := by rw [hf]; split <;> omega
  have he (n) : 3*n < foldPrice G n ↔ ¬ A n := by by_cases a : A n <;> simp [hf,a]
  refine ⟨graph_connected h hc,?_,fractional h hc hp (foldPrice.le.mp ?_),?_⟩
  · simpa only [show 3*p*(4+1)-1 = 15*p-1 by omega] using degree p k hd
  · simp [hf,ht]
  · intro s
    simp only [price h hc hb,he]

omit [Fintype V] [DecidableEq V] in
theorem prescribed (S : AddSubmonoid ℕ) [DecidablePred (fun s => s ∈ S)]
    (hs : ∃ s ∈ S, 0 < s) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      Curve p k (fun t => t ∈ S) H ∧ (∀ s, TightFold H s ↔ ∃ t ∈ S, s = k*t) := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  obtain ⟨U,i,j,F,hc,-,-,hd,hf⟩ := prescribed_folds S hs
  have e := curve h hc hd (A := fun t => t ∈ S) hs (fun t => (hf t).eq)
  exact ⟨_,inferInstance,inferInstance,graph p k F,e,e.exact h⟩

end FracDenom.Rings
