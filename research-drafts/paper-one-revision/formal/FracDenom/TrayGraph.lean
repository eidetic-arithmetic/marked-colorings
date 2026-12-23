/-
Exact simultaneous realization, at every sufficiently large
order. Both the degree and the logarithmic girth bound are
independent of the number of coordinates and of the boxes.
-/
import FracDenom.TraySelect
import FracDenom.TrayTail

namespace FracDenom.Tray
open Branch Base3 Radix

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] {L N M : ℕ}

theorem graph (B : I → Box J) (hb : ∀ i, (B i).scale ≤ M) (hL : 0 < L)
    (hN : budgetN (Fintype.card I) (Fintype.card J) M L ≤ (N:ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : Rack J V),
      Fintype.card V = N ∧ P.Works (span B) L 90903 (girth N) := by
  obtain ⟨h,r,p,n,ha,hl,hp,hn,hb',hq,ho,hg⟩ := select_areas hL hN
  have hj := Fintype.card_pos (α := J)
  have hi := (pools hp ha hj hb').1
  obtain ⟨T⟩ := plan B ha (hi.trans_eq hp.symm) fun i =>
    (mul_le_mul_of_nonneg_left (forcingSize_mono (hb i)) (by norm_num : (0:ℝ) ≤ 24)).trans hl
  obtain ⟨K,hk,ht,hu⟩ := T.book
  obtain ⟨G⟩ := exists_grid hp
  obtain ⟨F,hf,hc,he⟩ := G.rare hn
  have hd : F.Small 8 := fun i j => (hf i j).trans (by decide)
  obtain ⟨V,i,j,P,hv,hw⟩ := realize he hd hk ht hu (girth N)
  have hs : Fintype.card (Pool J (67*h) (2^p)) = 2*2^p + Fintype.card J*(67*h+1) := by
    simp only [Pool,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
      Fintype.card_bool,Fintype.card_fin]
  rw [hs,wire_size,half_card] at hv
  rw [half_card] at hc
  have hle := hv.trans ((charges hp ha hj hb' hg hc).trans ho)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let m := N-Fintype.card V
  refine ⟨Long V m,inferInstance,inferInstance,_,?_,degree ▸ (hw.shorten hq).more (P.x j₀) m⟩
  rw [add_order,Nat.add_sub_of_le hle]

end FracDenom.Tray
