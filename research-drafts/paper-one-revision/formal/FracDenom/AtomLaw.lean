/-
At the smallest integral excess above a prescribed tight
monoid, strict subadditivity has a simple arithmetic form.
-/
import FracDenom.AtomCommon
import FracDenom.ScalarCriterion
import FracDenom.SwingSignal

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing

variable {f : ℕ → ℕ} {E : Finset ℕ} {t a b : ℕ}

theorem raised (h : Price (bump f t)) (ha : 0 < a) (hb : 0 < b) (he : t = a+b) :
    f t < f a + f b := by
  have hh := h.subadd a b
  rw [← he,bump,bump,bump,ite_eq_left rfl,ite_eq_right (show a ≠ t by omega),
    ite_eq_right (show b ≠ t by omega)] at hh
  omega

theorem Universal.bump_price (h : Universal f E) (ht : t ∈ E) : Price (bump f t) := by
  obtain ⟨V,i,G,a,hg⟩ := h.some {t}
  refine ⟨V,i,G,fun s => ?_⟩
  have hl := hg.floor (foldPrice.has G s)
  unfold bump
  split
  · rename_i he
    subst s
    have hu := (hg.extra (s := t) (Nat.lt_succ_self _) Empty.elim).has.bound
    have hn : ¬foldPrice G t ≤ f t := by
      intro e
      obtain ⟨_,hx⟩ := (hg.fits t).mp (foldPrice.le.mp e)
      exact hx ht (mem_singleton_self _)
    omega
  rename_i he
  have hu := ((hg.fits s).mpr ⟨Empty.elim,fun _ hx => he (mem_singleton.mp hx)⟩).bound
  omega

theorem Universal.strict (h : Universal f E) (ht : t ∈ E)
    (ha : 0 < a) (hb : 0 < b) (he : t = a+b) :
    f t < f a + f b := raised (h.bump_price ht) ha hb he

theorem Universal.double (h : Universal f (Icc 1 b))
    (ha : 0 < a) (he : f (2*a) = 2*f a) : b < 2*a := by
  by_contra! hl
  have := h.strict (mem_Icc.mpr ⟨by omega,hl⟩) ha ha (by omega)
  omega

theorem Universal.tight {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : Universal (foldPrice G) (Icc 1 b))
    (ha : 0 < a) (he : TightFold G a) : b < 2*a :=
  h.double ha (foldPrice.mult he 2)

end FracDenom.Interpolation

namespace FracDenom.Atoms
open Interpolation Swing

structure First (T : AddSubmonoid ℕ) (d : ℕ) : Prop where
  pos : 0 < d
  mem : d ∈ T
  least : ∀ s, 0 < s → s ∈ T → d ≤ s

def Atom (T : AddSubmonoid ℕ) (t : ℕ) :=
  t ∈ T ∧ ∀ a ∈ T, ∀ b ∈ T, a+b = t → a = 0 ∨ b = 0

open scoped Classical in
noncomputable def gap (T : AddSubmonoid ℕ) (s : ℕ) := if s ∈ T then 0 else 1
noncomputable def base (c : ℕ) (T : AddSubmonoid ℕ) (s : ℕ) := c*s + gap T s

variable {T : AddSubmonoid ℕ} {t s d c : ℕ} {E : Finset ℕ}

theorem gap_le (T : AddSubmonoid ℕ) (s : ℕ) : gap T s ≤ 1 := by
  unfold gap; split <;> omega

theorem gap_iff : gap T s = 0 ↔ s ∈ T := by
  simp [gap]

theorem gap_one (h : s ∉ T) : gap T s = 1 := by
  simp [gap,h]

theorem room (hc : 3 ≤ c) (T : AddSubmonoid ℕ) (s : ℕ) : 3*s ≤ base c T s :=
  (Nat.mul_le_mul_right _ hc).trans (Nat.le_add_right ..)

theorem price (hc : 3 ≤ c) (hd : 0 < d) (hm : d ∈ T) : Price (base c T) := by
  have ha := (Cost.signal T hd hm (gap_le T) (fun _ => gap_iff)).close
  convert ha.add (Price.linear (c-3)) using 1
  funext s
  simp only [charge,base,ite_true,Nat.sub_mul]
  have := Nat.mul_le_mul_right s hc
  omega

theorem necessary (h : First T d) (hu : Universal (base c T) E)
    (ht : t ∈ E) : t < d ∨ Atom T t := by
  classical
  rcases lt_or_ge t d with he|he
  · exact Or.inl he
  right
  have hm : t ∈ T := by
    by_contra hn
    have hl : d < t := lt_of_le_of_ne he (fun e => hn (e ▸ h.mem))
    have hh := hu.strict ht h.pos (show 0 < t-d by omega) (by omega)
    rw [base,base,base,gap_one hn,gap_iff.mpr h.mem,← add_assoc,add_zero,← mul_add,
      show d+(t-d) = t by omega] at hh
    have := gap_le T (t-d)
    omega
  refine ⟨hm,fun a ha' b hb he' => ?_⟩
  by_contra! hn
  have hh := hu.strict ht (Nat.pos_of_ne_zero hn.1) (Nat.pos_of_ne_zero hn.2) he'.symm
  simp only [base,gap_iff.mpr hm,gap_iff.mpr ha',gap_iff.mpr hb,add_zero,← mul_add,he'] at hh
  exact (lt_irrefl _ hh).elim

theorem remove (h : First T d) (hc : 3 ≤ c) (ht : 0 < t) (ha : Atom T t) :
    Price (bump (base c T) t) := by
  classical
  let S : AddSubmonoid ℕ := {
    carrier := {s | s ∈ T ∧ s ≠ t}
    zero_mem' := ⟨T.zero_mem,ht.ne⟩
    add_mem' := by
      intro x y hx hy
      change x ∈ T ∧ x ≠ t at hx
      change y ∈ T ∧ y ≠ t at hy
      refine ⟨T.add_mem hx.1 hy.1,fun e => ?_⟩
      rcases ha.2 x hx.1 y hy.1 e with rfl|rfl
      · exact hy.2 (by simpa using e)
      exact hx.2 (by simpa using e) }
  have hm : d+d ∈ S :=
    ⟨T.add_mem h.mem h.mem,fun e => (ha.2 d h.mem d h.mem e).elim h.pos.ne' h.pos.ne'⟩
  convert price hc (Nat.add_pos_left h.pos _) hm using 1
  funext s
  by_cases he : s = t
  · subst s
    rw [bump,base,base,gap_iff.mpr ha.1,gap_one (show t ∉ S from fun e => e.2 rfl)]
    simp
  simp [bump,base,gap,he,S]

end FracDenom.Atoms
