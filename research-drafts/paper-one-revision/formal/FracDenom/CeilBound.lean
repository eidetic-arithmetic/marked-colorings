/-
From a closing inequality to any threshold in the middle third.
A lower bound needs extension just at the ceiling. A strong lower
bound requires it at every integer above the ceiling as well.
-/
import FracDenom.CeilHeight

namespace FracDenom.Rounded
open Balance Excess Halves Petal

def Bound (q x : ℕ) (eqOnly : Bool) (n : ℕ) :=
  ∃ P, Sketch P n ∧ ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = 8*m → k = 3*m → ∀ X Y Z : State Ω k,
    (P.holds false m X Y Z → height q x m ≤ meet X Y) ∧
    (Balance.cmp eqOnly (height q x m) (meet X Y) → P.holds true m X Y Z)

variable {q x c t n l m u v : ℕ} {s : Bool}

theorem Bound.grow (b : Bound q x s n) (h : n ≤ l) : Bound q x s l := by
  obtain ⟨P,p,b⟩ := b
  exact ⟨P,p.grow h,b⟩

theorem fixed (hq : 0 < q) (hc : c ≤ 3) : Bound q (c*q) true 1 := by
  refine ⟨_,blank.side (t := .low c) hc,?_⟩
  intro Ω _ _ k m hn hk X Y Z
  rw [height_const hq]
  exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩

theorem opposite_count (hq : 0 < q) (hx : x ≤ 2*q)
    (h : q*v ≤ (q+(2*q-x))*m) (e : 3*m ≤ u+v) :
    height q x m ≤ u := by
  apply (height_le hq).mpr
  linarith only [h,Nat.mul_le_mul_left q e,congrArg (· * m) (Nat.sub_add_cancel hx)]

theorem middle (hq : 0 < q) (ht : q ≤ 2^t) (hx : q ≤ x) (hy : x ≤ 2*q) :
    Bound q x true (9+90*t) := by
  by_cases e : x = 2*q
  · subst x
    exact (fixed hq (by decide : 2 ≤ 3)).grow (by omega)
  let i := Nat.log 2 q
  have hi : 2^i ≤ q := Nat.pow_log_le_self _ (by omega)
  have hg : q < 2*2^i := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _
  have hj : i ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hi.trans ht)
  have hc := cut_rule (p := 2*q-x) (by omega) (by omega) hi hg
  refine ⟨_,(cover_rule.node hc.turn blank).grow (by omega),?_⟩
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨V,g,w,_⟩
    exact opposite_count hq hy (cut_le hq (by omega) hi hk w) (cover_le hn hk g)
  intro r
  change height q x m = meet X Y at r
  obtain ⟨l,u,f⟩ := height_floor hq hx hy m
  obtain ⟨V,g,w⟩ := fill_cover hn hk X Y (by omega)
  exact ⟨V,g,cut_fill hn hk (by omega) (by omega) hi hg (by omega) (by omega) f,trivial⟩

end FracDenom.Rounded
