/-
One blocked common symbol already limits the extension range by
a determinant on the unmarked vertices. This uses no restrictions
on degree, placement of switches, or girth.
-/
import FracDenom.SharedProgram
import FracDenom.CompletionSeen

open SimpleGraph Finset
namespace FracDenom.Shared
open Rings Tables Diagram

variable {M V : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    {p k g L d N : ℕ} {G : SimpleGraph V} {m : M → V} {e : M × M → V × V}
    {T : Finset (M × M)}

theorem blocked (h : Ratio p k) (he : Free G m p k L)
    (hm : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {t : ℕ}, 0 < t →
      ∀ f : Fold G Ω (k*t), Fintype.card Ω = p*t →
      ¬ ∃ o, ∀ j, o ∈ f.colors (m j)) :
    L ≤ limit m := by
  by_contra! ht
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin p)).card by rw [card_univ,Fintype.card_fin]; exact h.lt.le)
  let X : M → Finset (Fin p) := fun _ => A
  have hv : Valid p k (1,data X) :=
    ⟨by simpa only [mul_one,Fintype.card_fin] using data_total X,
      fun i => (data_count X i).trans (ha.trans (mul_one _).symm)⟩
  obtain ⟨q,hq,_,hs⟩ := line_rescue h he hv (by simpa using ht)
  have hz : Seen G m (k*q) (p*q) (q • data X) := by
    simpa using (spectrum_iff ..).mp hs
  obtain ⟨Ω,i,j,f,hn,hu⟩ := hz
  rw [data_of_fold] at hu
  obtain ⟨o,ho⟩ := card_pos.mp (ha.symm ▸ h.den : 0 < A.card)
  let w := membership X o
  have hw : data (f.colors ∘ m) w ≠ 0 := by
    rw [hu,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hq.ne' (Across.present X o)
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  apply hm hq f hn
  refine ⟨r,fun u => ?_⟩
  have hh := Bool.eq_iff_iff.mp (congrFun (mem_filter.mp hr).2 u)
  simp only [w,membership,X,Function.comp_apply,decide_eq_true_eq] at hh
  exact hh.mpr ho

theorem Behavior.cap (h : Ratio p k) (r : Behavior p k L G m T)
    (ht : T.Nonempty) : L ≤ limit m := by
  apply blocked h r.free
  intro Ω i j t _ f hn
  have he := (r.read f).resolve_left (by rw [hn]; exact (show p*(k*t) = k*(p*t) by ring).not_lt)
  obtain ⟨a,ha⟩ := ht
  rintro ⟨o,ho⟩
  exact Finset.disjoint_left.mp (he.2 a ha) (ho _) (ho _)

omit [DecidableEq M] in
theorem Program.ports (r : Program p k g L d G e m) :
    Fintype.card M + 2*(Fintype.card M)^2 ≤ Fintype.card V := by
  let f := Sum.elim m (endpoint e)
  have hi : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (r.marks h)
    · exact (r.apart x y h).elim
    · exact (r.apart y x h.symm).elim
    · exact congrArg Sum.inr (r.optional.independent h)
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,sq,mul_comm 2] using
    Fintype.card_le_of_injective f hi

theorem HasProgram.lower [Nonempty M] (h : Ratio p k) (r : HasProgram p k g L d N M) :
    Fintype.card M + 2*(Fintype.card M)^2 ≤ N ∧
    L^2 ≤ (N-Fintype.card M)^(N-Fintype.card M) ∧
    Base3.forcingSize L ≤ 4*((N-Fintype.card M:ℕ):ℝ) := by
  obtain ⟨V,i,j,G,e,m,rfl,r⟩ := r
  have hl := (r.run univ).cap h univ_nonempty
  unfold limit LPBasis.rayBound at hl
  rw [hidden_card r.marks] at hl
  have he := Nat.le_sqrt.mp hl
  have hb := r.ports
  have hm : 1 ≤ Fintype.card M := Fintype.card_pos
  have hn : 2 ≤ Fintype.card V - Fintype.card M := by
    have : 1 ≤ (Fintype.card M)^2 := Nat.one_le_pow _ _ hm
    omega
  refine ⟨hb,by rwa [sq],?_⟩
  rcases (Nat.zero_le L).eq_or_lt with hL|hL
  · rw [← hL,Base3.forcingSize]
    norm_num
    have : (2:ℝ) ≤ ((Fintype.card V - Fintype.card M:ℕ):ℝ) := by exact_mod_cast hn
    linarith
  · exact Base3.forcingSize_lower hn hL (by rwa [sq])

end FracDenom.Shared
