/-
Fractional solutions for individual letters assemble, without multiplying
the integer error by the length or the alphabet size.
-/
import FracDenom.LetterCover

open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FracDenom
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : V} {b : I → V}
    {s n : ℕ}

namespace Corner

lemma letter (h : FreeMarks G a b) (u : I → Bool) :
    ∃ (C : Type) (_ : Fintype C) (J : C → Finset V) (x : C → ℝ),
      (∀ c, G.IsIndepSet (J c : Set V)) ∧
      (∀ c, a ∈ J c → ∀ i, b i ∈ J c ↔ u i = true) ∧
      (∀ c, 0 ≤ x c) ∧ (∀ v, ∑ c ∈ univ.filter (fun c => v ∈ J c), x c = 1) ∧
      ∑ c, x c = rate G a b u := by
  obtain ⟨d,n,hd,⟨Ω,j,k,f,rfl,hf⟩,he,-⟩ := tight_block h u
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨Ω,j,f.cls,fun _ => 1 / (d : ℝ),f.indep,?_,fun _ => by positivity,?_,?_⟩
  · intro o ho i
    rw [Fold.mem_cls] at ho ⊢
    cases hi : u i
    · have hh : Disjoint (f.colors a) (f.colors (b i)) :=
        f.joint_zero.mp (by simpa [counts,hi] using hf i)
      exact iff_of_false (Finset.disjoint_left.mp hh ho) (by decide)
    · have hh : f.colors a = f.colors (b i) :=
        f.joint_full.mp (by simpa [counts,hi] using hf i)
      rw [← hh]; exact iff_of_true ho rfl
  · intro v
    simp [f.size,hd'.ne']
  · simp only [sum_const,card_univ,nsmul_eq_mul,mul_one_div]
    exact (div_eq_iff hd'.ne').mpr he

theorem word_upper (h : FreeMarks G a b) (w : Fin s → I → Bool) :
    ∃ n, WordOccurs G a b w n ∧ (n : ℝ) ≤
      ∑ j, rate G a b (w j) + ((Fintype.card V - 1 : ℕ) : ℝ) := by
  choose C ft J x hi hb hn hv he using fun j => letter h (w j)
  let D := Σ j, C j
  let F : D → Finset V := fun k => J k.1 k.2
  let y : D → ℝ := fun k => x k.1 k.2
  have hc : LetterCover G a b w F Sigma.fst y := by
    refine ⟨fun k => hi _ _,fun k => hb _ _,fun k => hn _ _,fun v _ => ?_,fun j => ?_⟩
    · unfold F y D
      rw [sum_filter,Fintype.sum_sigma]
      simp_rw [← sum_filter,hv]
      simp
    · unfold F y D
      rw [sum_filter,Fintype.sum_sigma,Finset.sum_eq_single j]
      · simpa only [and_true,sum_filter] using hv j a
      · intro i _ hij; simp [hij]
      · simp
  have ht : ∑ k, y k = ∑ j, rate G a b (w j) := by
    unfold y D
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => he i
  rw [← ht]
  exact hc.round

variable [Fintype I] [DecidableEq I]

noncomputable def peak (G : SimpleGraph V) (a : V) (b : I → V) : ℝ :=
  univ.sup' univ_nonempty (rate G a b)

lemma le_peak (G : SimpleGraph V) (a : V) (b : I → V) (u) :
    rate G a b u ≤ peak G a b := le_sup' _ (mem_univ _)

lemma exists_peak (G : SimpleGraph V) (a : V) (b : I → V) :
    ∃ u, rate G a b u = peak G a b := by
  obtain ⟨u,-,hu⟩ := exists_mem_eq_sup' univ_nonempty (rate G a b)
  exact ⟨u,hu.symm⟩

theorem upper (h : FreeMarks G a b) (w : Fin s → I → Bool) :
    ∃ n, WordOccurs G a b w n ∧ (n : ℝ) ≤
      s * peak G a b + ((Fintype.card V - 1 : ℕ) : ℝ) := by
  obtain ⟨n,ho,hn⟩ := word_upper h w
  refine ⟨n,ho,hn.trans (add_le_add_left ?_ _)⟩
  simpa using sum_le_sum (s := univ) (fun i _ => le_peak G a b (w i))

theorem counts_upper (h : FreeMarks G a b) {z : I → ℕ} (hz : ∀ i, z i ≤ s) :
    ∃ n, Occurs G a b s n z ∧ (n : ℝ) ≤
      s * peak G a b + ((Fintype.card V - 1 : ℕ) : ℝ) := by
  obtain ⟨w,rfl⟩ := word_of_counts z hz
  obtain ⟨n,ho,hn⟩ := upper h w
  exact ⟨n,ho.occurs,hn⟩

end Corner
end FracDenom
