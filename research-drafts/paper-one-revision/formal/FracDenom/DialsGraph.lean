/-
Exact order and logarithmic girth. A large control can protect
a much smaller target. It also supplies a uniform bound on the
price of closing the marked edge through the chosen horizon.
-/
import FracDenom.DialsBudget
import FracDenom.SoloFinal

open SimpleGraph
namespace FracDenom.Dials
open Branch Radix Base3
open Guard (Runs)

variable {v u L N n g Q : ℕ} {A : Type} [Fintype A] {F : Guard.Table}

theorem allowance (hN : 9600000000*forcingSize L ≤ (N:ℝ)) :
    ∃ h n, 2^h*2^h = n+1 ∧ 1 ≤ n ∧ 24*forcingSize L ≤ (↑(n+1:ℕ):ℝ) ∧
      100000000*(n+1) ≤ N ∧ (cap 8+1)^Guard.girth N ≤ 2^h := by
  rw [show cap 8+1 = 90900 by decide]
  apply select (by decide) (by decide) (by decide)
  push_cast
  linarith

theorem run_code (G : Grid A n) (hn : 1 ≤ n)
    (hg : (cap 8+1)^g ≤ Fintype.card A) (hN : 100000000*(n+1) ≤ N)
    (K : Code 6 F) (hw : K.bits ≤ 33*Fintype.card A) (ht : K.cost ≤ 18000*(n+1))
    (hQ : Q ≤ scale n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ Runs H x y F Q 90901 g := by
  obtain ⟨B,hb,hc,hr⟩ := G.rare hn
  obtain ⟨U,i,j,H,x,y,hu,hp⟩ := hr.realize hb K.rule K.output g
  rw [K.exact] at hp
  rw [wire_size] at hu
  have he := hu.trans ((charge G.area hg hw ht hc).1.trans hN)
  let t := N-Fintype.card U
  have hh := hp.more t
  rw [Guard.degree_eq] at hh
  refine ⟨Long U t,inferInstance,inferInstance,_,_,_,?_,hh.distinct,hh.missing,hh.connected,
    hh.degree,hh.wide,hh.lower,hh.tight,fun s hs ha => hh.spare s hs (ha.trans hQ)⟩
  rw [add_order,Nat.add_sub_of_le he]

theorem graph (hu : u ≤ v) (hv : 0 < v) (hl : v ≤ L)
    (hN : 9600000000*forcingSize L ≤ (N:ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ Runs H x y (ray u v) L 90901 (Guard.girth N) := by
  obtain ⟨h,n,he,hn,hc,hb,hg⟩ := allowance hN
  obtain ⟨G⟩ := exists_grid he
  rw [← half_card h] at hg
  have hv' := (mul_le_mul_of_nonneg_left (forcingSize_mono hl) (by norm_num : (0:ℝ) ≤ 24)).trans hc
  obtain ⟨-,K,hw,ht⟩ := encode hu hv he hv'
  rw [← half_card h] at hw
  have hh := (encode le_rfl (hv.trans_le hl) he hc).1
  exact run_code G hn hg hb K hw ht (hh.le.trans (at_least _))

theorem edits (ho : v%2 = 1) (hN : 9600000000*forcingSize v ≤ (N:ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : SimpleGraph V) (x y a b : V),
      Fintype.card V = N ∧ Solo.Edits G H x y a b v 90901 (Guard.girth N) := by
  obtain ⟨h,n,he,hn,hc,hb,hg⟩ := allowance hN
  obtain ⟨-,K,hw,ht⟩ := encode (by omega : 1 ≤ v) (by omega) he hc
  obtain ⟨U,i,j,P,hu,hp⟩ := (Solo.compile K.small K.output).precise (Guard.girth N)
  have hx : Fintype.card (Solo.Alphabet K.X) = 2+(K.bits+3) := by
    change Fintype.card (Bool ⊕ K.X ⊕ Fin 3) = _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    rfl
  rw [hx] at hu
  have ha := hu.trans ((charge he hg hw ht le_rfl).2.trans hb)
  let t := N-Fintype.card U
  refine ⟨Long U t,inferInstance,inferInstance,_,_,_,_,_,_,?_,
    Guard.degree_eq ▸ ((K.timer ho).edits hp).more t⟩
  rw [add_order,Nat.add_sub_of_le ha]

end FracDenom.Dials
