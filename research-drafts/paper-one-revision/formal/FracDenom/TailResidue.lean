/-
Every nonzero residue other than the half-period can carry
an infinite progression of single-edge changes in graphs of
logarithmic girth. All changes are at loose folds.
-/
import FracDenom.TailWindow

open SimpleGraph Finset
namespace FracDenom.Tail
open Critical Swing

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} {p a s : ℕ}

noncomputable def raised (p a s : ℕ) := bill p (late p a) s 0

theorem ray (ha : Away p a) : s ∈ late p a ↔ ∃ j, p+a+j*p = s := by
  constructor
  · rintro ⟨hs,he⟩
    have hp := ha.pos.trans ha.lt
    have hu : 1 ≤ s/p := Nat.div_pos hs hp
    refine ⟨s/p-1,?_⟩
    rw [Nat.sub_mul,one_mul,← he]
    have h := Nat.mod_add_div s p
    have hb := Nat.le_mul_of_pos_right p hu
    rw [mul_comm p (s/p)] at h hb
    omega
  rintro ⟨j,rfl⟩
  exact ⟨by omega,by rw [Nat.add_mul_mod_self_right,Nat.add_mod_left,Nat.mod_eq_of_lt ha.lt]⟩

theorem cost (ha : Away p a) (j : ℕ) :
    base p (p+a+j*p) = (8*p+6)*(p+a+j*p)+2*p := by
  have he := (ray (s := p+a+j*p) ha).mpr ⟨j,rfl⟩
  have hd : ¬ p ∣ p+a+j*p := fun e => ha.pos.ne (by
    rw [← he.2,Nat.mod_eq_zero_of_dvd e])
  simp [base,off,first,hd,show ¬(p+a+j*p < p) by omega]

theorem basic (hp : 0 < p) : Low.Scale (base p) 1 := by
  refine ⟨(backdrop hp).close,Nat.one_pos,fun s => ?_⟩
  rw [one_mul]
  exact (Nat.mul_le_mul_right s (by omega : 2*1+1 ≤ 8*p+6)).trans (base_le p s)

theorem control (ha : Away p a) : Window p (p+a) (base p) (raised p a) := by
  have hp := ha.pos.trans ha.lt
  refine ⟨hp,(basic hp).room,?_,fun j => ?_,fun j => ?_,fun s h => ?_⟩
  · have hn : p ∉ late p a := fun e => ha.pos.ne (by simpa using e.2)
    simp [raised,bill,hn]
  · rw [cost ha,cost ha,base_eq _ _ (dvd_refl p)]
    ring
  · have he : p+a+j*p ∈ late p a := (ray ha).mpr ⟨j,rfl⟩
    simp [raised,bill,he]
  have he := mt (ray ha).mp h
  simp [raised,bill,he]

theorem values [DecidableEq V] (hp : 0 < p) (hl : ∀ s, base p s ≤ foldPrice G s)
    (hu : ∀ s, p ∣ s → foldPrice G s ≤ base p s) :
    fracChromaticNumber G = ((8*p+6 : ℕ) : ℝ) ∧ ∀ s, TightFold G s ↔ p ∣ s := by
  have he (s) (h : p ∣ s) := ((hu s h).antisymm (hl s)).trans (base_eq _ _ h)
  have hc := value G hp (fun s => (base_le _ _).trans (hl s)) (he _ (dvd_refl _))
  refine ⟨hc,fun s => ?_⟩
  rw [foldPrice.tight_iff,hc,← Nat.cast_mul,Nat.cast_inj]
  exact ⟨fun e => by_contra fun h => ((base_strict p s h hp).trans_le (hl s)).ne e.symm,he s⟩

theorem Final.values [DecidableEq V] (ha : Away p a)
    (u : Final G x y p (p+a) (base p) (raised p a)) :
    ∀ K ∈ ({G,G ⊔ edge x y} : Set (SimpleGraph V)),
      fracChromaticNumber K = ((8*p+6 : ℕ) : ℝ) ∧ ∀ s, TightFold K s ↔ p ∣ s := by
  have w := control ha
  have hl (s) : base p s ≤ foldPrice G s := by
    by_cases e : ∃ j, p+a+j*p = s
    · obtain ⟨j,rfl⟩ := e
      rw [u.onset.choose_spec]
      exact Nat.le_add_right ..
    rw [u.outside s e]
  have he (s) (hp : p ∣ s) : ¬∃ j, p+a+j*p = s := by
    intro hi
    have ht := ((ray ha).mpr hi).2
    rw [Nat.mod_eq_zero_of_dvd hp] at ht
    exact ha.pos.ne ht
  rintro K (rfl | hK)
  · exact Tail.values w.period hl (fun s hs => (u.outside s (he s hs)).le)
  obtain rfl := Set.mem_singleton_iff.mp hK
  exact Tail.values w.period (fun s => (w.order s).trans_eq (u.after s).symm)
    (fun s hs => ((u.after s).trans (w.rest s (he s hs))).le)

theorem progression (ha : Away p a) :
    ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ N ≥ A,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
        Fintype.card V = N ∧ Place G x y (Nat.log B (N/A)) d ∧
        Final G x y p (p+a) (base p) (raised p a) :=
  (control ha).every (basic (ha.pos.trans ha.lt)) (Cost.tail ha).close

end FracDenom.Tail
