/-
A simultaneous first-half test detects a residue exactly.
One need only repeat a successful test in the empty slots.
-/
import FracDenom.SwingInside

namespace FracDenom.Swing

variable {p r s u a b d t : ℕ}

theorem Tests.fixed (h : Tests p r s) (hp : 0 < p) (hu : Pass p r u)
    (ha : 0 < a) (he : a*r ≡ r [MOD p]) : a*s ≡ s [MOD p] := by
  have ht : (a-1)*r ≡ 0 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' r
    simpa only [one_mul,Nat.sub_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left r ha),zero_add]
      using he
  have hs : (a-1)*s ≡ 0 [MOD p] :=
    h.kernel hp hu (by simpa only [Nat.ModEq,Nat.zero_mod] using ht) |>.trans (Nat.zero_mod _).symm
  simpa only [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left s ha),zero_add]
    using hs.add_right s

theorem Tests.identifies (h : Tests p r s) (hr : Away p r) : s%p = r := by
  have hp := hr.pos.trans hr.lt
  obtain ⟨u,_,hu⟩ := hr.generator
  have hd := hr.small
  have he : Pass p r u := by unfold Pass; rw [hu]; exact hd
  have hv := h u he
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right r p
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left r p
  have hb' : 0 < b := Nat.pos_of_ne_zero fun e => hp.ne' (hb.trans (by rw [e,mul_zero]))
  have hm : b*u*r%p = 0 := by
    rw [mul_assoc,← Nat.mul_mod_mod,hu,mul_comm,← hb,Nat.mod_self]
  have ht := h.kernel hp he hm
  rw [mul_assoc,← Nat.mul_mod_mod] at ht
  have ht' := Nat.dvd_of_mod_eq_zero ht
  have hh : r.gcd p ∣ u*s%p :=
    Nat.dvd_of_mul_dvd_mul_left hb' ((hb.trans (mul_comm ..)) ▸ ht')
  have hh' (n : ℕ) : Inside p (n*r.gcd p%p) → Inside p (n*(u*s%p)%p) := by
    rw [← hu,Nat.mul_mod_mod,Nat.mul_mod_mod,← mul_assoc,← mul_assoc]
    exact h (n*u)
  have ht'' := inside_equal hd hv hh hh'
  have hx : 0 < a*u := Nat.mul_pos
    (Nat.pos_of_ne_zero fun e => hr.pos.ne' (ha.trans (by rw [e,mul_zero])))
    (Nat.pos_of_ne_zero fun e => by have := he.1; simp [e] at this)
  have hl : a*u*r ≡ r [MOD p] := by
    unfold Nat.ModEq
    rw [mul_assoc,← Nat.mul_mod_mod,hu,mul_comm,← ha]
  have hi := h.fixed hp he hx hl
  unfold Nat.ModEq at hi
  rw [← hi,mul_assoc,← Nat.mul_mod_mod,ht'',mul_comm,← ha,Nat.mod_eq_of_lt hr.lt]

theorem Away.list (hr : Away p r) :
    ∃ f : Fin p → ℕ, (∀ i, 0 < f i ∧ f i < p) ∧
      ∀ s, (∀ i, Pass p s (f i)) ↔ s%p = r := by
  classical
  obtain ⟨u,hu,he⟩ := hr.generator
  have h : Pass p r u := by unfold Pass; rw [he]; exact hr.small
  let f (i : Fin p) := if Pass p r i.val then i.val else u
  have hf (i : Fin p) : Pass p r (f i) ∧ f i < p := by
    unfold f
    split
    · exact ⟨by assumption,i.isLt⟩
    · exact ⟨h,hu⟩
  refine ⟨f,fun i => ⟨Nat.pos_of_ne_zero (fun e => by
    have := (hf i).1.1; simp [e] at this),(hf i).2⟩,fun s => ⟨fun hs => ?_,fun hs i => ?_⟩⟩
  · refine Tests.identifies (fun v hv => ?_) hr
    let i : Fin p := ⟨v%p,Nat.mod_lt _ (hr.pos.trans hr.lt)⟩
    have hi : Pass p r i.val := by
      change Inside p (v%p*r%p)
      rw [Nat.mod_mul_mod]
      exact hv
    have hj := hs i
    rw [show f i = i.val from ite_eq_left hi] at hj
    change Inside p (v%p*s%p) at hj
    rwa [Nat.mod_mul_mod] at hj
  unfold Pass
  rw [← Nat.mul_mod_mod,hs]
  exact (hf i).1

end FracDenom.Swing
