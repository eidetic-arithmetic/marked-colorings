/-
Divide the desired count by the denominator. A bounded integer
translation and two applications of the shift suffice. The small
counts use a final series operation to retain extension everywhere.
-/
import FracDenom.BalanceRaise

namespace FracDenom.Balance
open Halves Excess

variable {d x t : ℕ}

theorem small_count (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ 32*d) :
    Gives d x true (118+67*t) := by
  let a := x / d
  let r := x % d
  have ha : a ≤ 32 := (Nat.div_le_iff_le_mul_add_pred hd).mpr (by omega)
  have hr : r < d := Nat.mod_lt _ hd
  have e : r + a*d = x := by
    rw [mul_comm a]; exact Nat.mod_add_div x d
  have h := (gives_fraction hd hr ht).series
    (gives_constant (x := 64+a) (by omega)) (by omega)
    (Nat.mul_le_mul_right d (by omega)) (z := x) (by rw [add_mul]; omega)
  exact h.grow (by omega)

theorem medium_count (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ 64*d) :
    Gives d x true (126+67*t) := by
  by_cases h : x ≤ 32*d
  · exact (small_count hd ht h).grow (by omega)
  have g := (small_count hd ht (x := x-32*d) (by omega)).raise.exact
  rw [Nat.sub_add_cancel (by omega)] at g
  exact g.grow (by omega)

theorem all_count (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ 96*d) :
    Gives d x false (136+67*t) := by
  by_cases h : 32*d ≤ x
  · have g := (medium_count hd ht (x := x-32*d) (by omega)).raise
    rw [Nat.sub_add_cancel h] at g
    exact g.grow (by omega)
  have g := (small_count hd ht (x := x) (by omega)).raise
  have c := (gives_constant (x := 32) (d := d) (by decide)).raise
  exact (g.series c (z := x) (by omega) (by omega) (by omega)).grow (by omega)

def interval (d x y : ℕ) : Rule :=
  ⟨@fun _ _ _ b m X Y _ => if b then
    ∃ j, m = d*j ∧ x*j ≤ meet X Y ∧ meet X Y ≤ y*j
  else ∀ j, m = d*j → x*j ≤ meet X Y ∧ meet X Y ≤ y*j⟩

theorem interval_draw {y : ℕ} (hd : 0 < d) (ht : d ≤ 2^t)
    (he : x ≤ y) (hy : y ≤ 96*d) : Draw (interval d x y) (274+134*t) := by
  obtain ⟨P,p,h⟩ := all_count hd ht (he.trans hy)
  obtain ⟨Q,q,g⟩ := all_count hd ht (Nat.sub_le (96*d) y)
  have r := p.node q.turn (Draw.nil.first (t := .edge) (by decide))
  refine Draw.grow (by omega) (Draw.edit ?_ r)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,hW,gW,dW,_⟩ j rfl
    have hw : meet X Y + meet X W ≤ k := room _ _ dW
    have e := (g hn hk X W Z).1 gW
    have u : (96*d-y)*j+y*j = 96*(d*j) := by rw [← add_mul,Nat.sub_add_cancel hy,mul_assoc]
    exact ⟨(h hn hk X Y W).1 hW,by omega⟩
  rintro ⟨j,rfl,hl,hu⟩
  have u : (96*d-y)*j+y*j = 96*(d*j) := by rw [← add_mul,Nat.sub_add_cancel hy,mul_assoc]
  have hv := Finset.card_sdiff_add_card_inter X.val Y.val
  rw [X.property] at hv
  unfold meet at hu
  obtain ⟨W,dW,gW⟩ := on_exterior X (U := Y.val) (b := (96*d-y)*j)
    (by rw [Y.property]; omega) (by omega)
  exact ⟨W,(h hn hk X Y W).2 hl,(g hn hk X W Z).2 gW,dW,trivial⟩

end FracDenom.Balance
