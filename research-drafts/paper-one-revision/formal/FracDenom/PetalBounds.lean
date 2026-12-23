/-
Every count from zero to 3d can be imposed, with all higher
counts extending. The two interval constraints can be put into
one triangle, retaining the auxiliary count at a fourth vertex.
-/
import FracDenom.PetalShift
import FracDenom.BalanceBounds

namespace FracDenom.Petal
open Balance Excess Halves

variable {d x y t : ℕ}

theorem medium (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ 2*d) :
    Lower d x true (61+160*t) := by
  by_cases u : d ≤ x
  · exact (middle hd ht ⟨u,hx⟩).grow (by omega)
  have p := middle hd ht (x := x+d) (by omega)
  exact (p.series (constant (by decide : 2 ≤ 3)) (z := x)
    (by omega) (by omega) (by omega)).grow (by omega)

theorem all_count (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ 3*d) :
    Lower d x false (79+160*t) := by
  by_cases u : d ≤ x
  · have g := (medium hd ht (x := x-d) (by omega)).raise
    rw [Nat.sub_add_cancel u] at g
    exact g.grow (by omega)
  have g := (medium hd ht (x := x) (by omega)).raise
  have c := (constant (x := 1) (d := d) (by decide)).raise
  exact (g.series c (z := x) (by omega) (by omega) (by omega)).grow (by omega)

theorem interval_rule {y : ℕ} (hd : 0 < d) (ht : d ≤ 2^t)
    (he : x ≤ y) (hy : y ≤ 3*d) : Sketch (interval d x y) (160+320*t) := by
  obtain ⟨P,p,h⟩ := all_count hd ht (he.trans hy)
  obtain ⟨Q,q,g⟩ := all_count hd ht (Nat.sub_le (3*d) y)
  have r := p.node q.turn (blank.first (t := .edge) (by decide))
  refine Scheme.grow (by omega) (Scheme.edit ?_ r)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,hW,gW,dW,_⟩ j rfl
    have hw : meet X Y + meet X W ≤ k := Halves.room _ _ dW
    have e := (g hn hk X W Z).1 gW
    have u : (3*d-y)*j+y*j = 3*(d*j) := by rw [← add_mul,Nat.sub_add_cancel hy,mul_assoc]
    exact ⟨(h hn hk X Y W).1 hW,by omega⟩
  rintro ⟨j,rfl,hl,hu⟩
  have u : (3*d-y)*j+y*j = 3*(d*j) := by rw [← add_mul,Nat.sub_add_cancel hy,mul_assoc]
  have hv := Finset.card_sdiff_add_card_inter X.val Y.val
  rw [X.property] at hv
  unfold meet at hu
  obtain ⟨W,dW,gW⟩ := on_exterior X (U := Y.val) (b := (3*d-y)*j)
    (by rw [Y.property]; omega) (by omega)
  exact ⟨W,(h hn hk X Y W).2 hl,(g hn hk X W Z).2 gW,dW,trivial⟩

theorem visible_rule (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ y) (hy : y ≤ 3*d) :
    Sketch (node (interval d x y) idle (interval d 1 1)) (321+640*t) :=
  ((interval_rule hd ht hx hy).node blank
    (interval_rule hd ht (le_refl 1) (by omega))).grow (by omega)

end FracDenom.Petal
