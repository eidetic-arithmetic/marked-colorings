/-
All strict extension questions reduce to a finite list over
standard named palettes. The determinant dimensions are explicit.
-/
import FracDenom.ReleaseCutoff
import FracDenom.BoardSpare

open Finset SimpleGraph
namespace FracDenom.Tables
open LPBasis Rings

variable {M V Ω : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype Ω] [DecidableEq Ω] {p k s L : ℕ} {G : SimpleGraph V} {a : M → V}

def Window (G : SimpleGraph V) (a : M → V) (p k L : ℕ) :=
  ∀ s, 0 < s → s ≤ k*L → ∀ n, p*s < k*n → n ≤ max (Fintype.card M*s) (p*s/k+1) →
    ∀ X : M → Finset (Fin n), (∀ i, (X i).card = s) →
      ∃ f : Fold G (Fin n) s, ∀ i, f.colors (a i) = X i

omit [Fintype V] [DecidableEq V] [DecidableEq M] [DecidableEq Ω] in
theorem Window.test (h : Window G a p k L) (hs : 0 < s) (hl : s ≤ k*L)
    (hn : p*s < k*Fintype.card Ω)
    (hb : Fintype.card Ω ≤ max (Fintype.card M*s) (p*s/k+1))
    (X : M → Finset Ω) (hx : ∀ i, (X i).card = s) :
    ∃ f : Fold G Ω s, ∀ i, f.colors (a i) = X i := by
  let e := Fintype.equivFin Ω
  obtain ⟨f,hf⟩ := h s hs hl _ hn hb (fun i => (X i).map e.toEmbedding)
    (fun i => (card_map ..).trans (hx i))
  refine ⟨f.relabel e.symm,fun i => ?_⟩
  ext o; simp [Fold.relabel,hf]

omit [Fintype V] [DecidableEq V] [DecidableEq M] in
theorem window (hk : 0 < k) : Free G a p k L ↔ Window G a p k L := by
  constructor
  · exact fun he s hs hl n hn _ => he hs hl (by rwa [Fintype.card_fin])
  intro h Ω i j s hs hl hn X hx
  let U := univ.biUnion X
  let n := max U.card (p*s/k+1)
  have hm : U.card ≤ Fintype.card M*s := by
    simpa [U] using card_biUnion_le_card_mul univ X s (fun i _ => (hx i).le)
  have ht : n ≤ Fintype.card Ω := max_le (card_le_univ _)
    ((Nat.div_lt_iff_lt_mul hk).mpr (by rwa [mul_comm (Fintype.card Ω)]))
  obtain ⟨T,hT,_,he⟩ := exists_subsuperset_card_eq (subset_univ U)
    (le_max_left _ _) (ht.trans_eq card_univ.symm)
  let e := Function.Embedding.subtype (· ∈ T)
  let Y (m : M) := (X m).subtype (· ∈ T)
  have hy (m) : (Y m).map e = X m :=
    subtype_map_of_mem fun _ hp => hT (mem_biUnion.mpr ⟨m,mem_univ _,hp⟩)
  have hcard := (Fintype.card_coe T).trans he
  have hv : p*s < k*Fintype.card ↥T := by
    rw [hcard,mul_comm k]
    exact (Nat.div_lt_iff_lt_mul hk).mp (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  obtain ⟨f,hf⟩ := h.test hs hl hv (hcard.trans_le (max_le_max hm le_rfl))
    Y (fun m => by rw [← card_map e,hy,hx])
  exact ⟨f.rename e,fun m => (congrArg (map e) (hf m)).trans (hy m)⟩

theorem release_test (h : Ratio p k) :
    (∀ L, Free G a p k L) ↔ Window G a p k (cutoff (Fintype.card M) (hidden a).card) :=
  (finite_release h).trans (window h.den)

theorem cutoff_bound (m u : ℕ) :
    cutoff m u ^ 2 ≤ (4*(m+u+1))^(m+u+1) := by
  have h (n : ℕ) : rayBound n ^ 2 ≤ n^n := by
    rw [sq]; exact Nat.sqrt_le _
  have he : 2^m+1 ≤ 2^(m+1) := by
    rw [pow_succ]
    have : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
    omega
  have hm : (2^m+1)^2 ≤ 4^(m+1) := by
    apply (Nat.pow_le_pow_left he 2).trans_eq
    rw [← pow_mul,mul_comm _ 2,pow_mul]
    norm_num
  rw [cutoff,mul_pow,mul_pow,height]
  calc
    _ ≤ 4^(m+1) * (m+1)^(m+1) * u^u := Nat.mul_le_mul (Nat.mul_le_mul hm (h _)) (h _)
    _ ≤ 4^(m+1) * (m+u+1)^(m+1) * (4*(m+u+1))^u :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← mul_pow,← pow_add,add_right_comm]

theorem order_penalty (h : Ratio p k) (ha : Function.Injective a)
    (e : Free G a p k L) (w : ¬∀ L, Free G a p k L) :
    L^2 < (4*(Fintype.card V+1))^(Fintype.card V+1) ∧
      (0 < L → Base3.forcingSize L ≤ 16*((Fintype.card V:ℝ)+1)) := by
  let N := Fintype.card V+1
  have hn : Fintype.card M + (hidden a).card + 1 = N := by
    rw [hidden_card ha,Nat.add_sub_of_le (Fintype.card_le_of_injective a ha)]
  have ht := (Nat.pow_lt_pow_left (finite_penalty h e w) (show 2 ≠ 0 by decide)).trans_le
    (cutoff_bound _ _)
  rw [hn] at ht
  refine ⟨ht,fun hl => ?_⟩
  have hv := Base3.forcingSize_lower (show 2 ≤ 4*N by unfold N; omega) hl
    (ht.le.trans (Nat.pow_le_pow_right (by unfold N; omega) (show N ≤ 4*N by omega)))
  unfold N at hv
  push_cast at hv
  linarith

end FracDenom.Tables
