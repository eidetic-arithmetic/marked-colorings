/-
The fractional criterion for permanent freedom. A second, shorter
finite test suffices to see all directions, with bounded positive
multiples for each prescribed integral table.
-/
import FracDenom.CompletionHull

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings LPBasis

variable {M V J : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] {G : SimpleGraph V} {a : M → V}
    {p k L : ℕ} {z : Record M} {y : Word M → ℝ} {D : Family J M}

def margins (p k : ℕ) (M : Type) [Fintype M] [DecidableEq M] : Set (Word M → ℝ) :=
  {y | (∀ b, 0 ≤ y b) ∧ (∑ b, y b) = (p:ℝ)/k ∧
    ∀ i, ∑ b ∈ univ.filter (fun b : Word M => b i), y b = 1}

theorem exact_margins : exactSet G a p k ⊆ margins p k M := by
  rintro y ⟨f,hf,ht,rfl⟩
  exact ⟨fun _ => sum_nonneg fun I _ => f.nonneg I,(mass _ _).trans hf,
    fun i => (marginal a _ i).trans (ht _)⟩

theorem margins_exact (p k : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    margins p k M = exactSet (⊥ : SimpleGraph M) id p k := by
  refine Set.Subset.antisymm ?_ exact_margins
  rintro y ⟨hp,hw,hc⟩
  let A (b : Word M) := univ.filter fun i => b i
  have hm (b) : bits id (A b) = b := by funext i; simp [bits,A]
  have ht (i) : ∑ b ∈ univ.filter (fun b => i ∈ A b), y b = 1 := by
    simpa [A] using hc i
  obtain ⟨f,hf,he⟩ := frac_of_family (G := ⊥) A y hp (fun _ _ _ _ _ _ _ h => h.elim)
    (fun i => (ht i).ge)
  have hx : observe id f.w = y := by
    funext b
    rw [observed,he (fun I => if bits id I = b then 1 else 0)]
    simp [hm]
  refine ⟨f,hf.trans hw,fun i => ?_,hx⟩
  change load f.w (id i) = 1
  rw [← marginal id,hx,hc]

omit [Fintype M] [DecidableEq M] in
theorem norm_mul (k : ℕ) (z : Record M) {d : ℕ} (hd : 0 < d) :
    normalized k (d • z) = normalized k z := by
  funext b
  simp only [normalized,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Prod.smul_fst,Nat.cast_mul]
  rw [mul_left_comm (k:ℝ),mul_div_mul_left _ _ (show (d:ℝ) ≠ 0 by positivity)]

theorem recover (hk : 0 < k) (hz : Valid p k z) (ht : 0 < z.1)
    (he : normalized k z ∈ exactSet G a p k) :
    ∃ q : ℕ, 0 < q ∧ q ≤ limit a ∧ q • z ∈ spectrum p k G a := by
  obtain ⟨f,hf,hv,ho⟩ := he
  let s := k*z.1
  have hs : 0 < s := Nat.mul_pos hk ht
  let w (I) := (s:ℝ)*f.w I
  have hw : SplitPlan G a (fun _ => s) z.2 := by
    refine ⟨w,fun I => mul_nonneg (Nat.cast_nonneg _) (f.nonneg I),
      fun I h => by simp [w,f.indep I h],?_,?_⟩
    · intro v
      have h : load f.w v = 1 := hv v
      unfold load at *
      rw [show (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I) =
        (s:ℝ)*∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), f.w I from (mul_sum ..).symm,h,mul_one]
    · intro b
      change (∑ I ∈ univ.filter (fun I => bits a I = b), (s:ℝ)*f.w I) = _
      rw [← mul_sum]
      change (s:ℝ)*observe a f.w b = _
      rw [ho]
      exact mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)
  obtain ⟨q,hq,hb,hq'⟩ := hw.integral
  exact ⟨q,hq,hb,(plan_line (p := p) (k := k) (t := z.1) hz.total).mp hq'⟩

theorem full_iff (hk : 0 < k) :
    exactSet G a p k = margins p k M ↔ Directions p k (spectrum p k G a) := by
  constructor
  · intro he z hz
    rcases (Nat.zero_le z.1).eq_or_lt with ht|ht
    · exact ⟨1,by decide,by simp [hz.zero ht.symm]⟩
    obtain ⟨q,hq,_,hv⟩ := recover hk hz ht (G := G) (a := a) (by
      rw [he,margins_exact]
      exact normalize_seen hk ((unrestricted z).mpr hz) ht)
    exact ⟨q,hq,hv⟩
  · intro e
    refine Set.Subset.antisymm exact_margins ?_
    rw [margins_exact]
    apply convex_test hk exact_convex
    intro z hz ht _
    obtain ⟨q,hq,he⟩ := e z ((unrestricted z).mp hz)
    rw [← norm_mul k z hq]
    exact normalize_seen hk he (Nat.mul_pos hq ht)

theorem short_test (h : Ratio p k) (e : Free G a p k L)
    (hl : (limit a+1)*height (Fintype.card M) ≤ L) : exactSet G a p k = margins p k M := by
  refine Set.Subset.antisymm exact_margins ?_
  rw [margins_exact]
  apply convex_test h.den exact_convex
  intro z hz ht hb
  obtain ⟨q,hq,_,he⟩ := line_rescue h e ((unrestricted z).mp hz)
    ((Nat.mul_le_mul_left _ hb).trans hl)
  rw [← norm_mul k z hq]
  exact normalize_seen h.den he (Nat.mul_pos hq ht)

theorem permanent_real (h : Ratio p k) (hd : Regular p k D) (g : ℕ) :
    (∃ (I : Type) (_ : Fintype I) (A : ListOf p k D I) (V : Type) (_ : Fintype V)
      (_ : DecidableEq V) (G : SimpleGraph V) (e : J → V × V) (a : M → V),
      ∀ L, Machine A g L G e a) ↔ convexHull ℝ (directions k (D univ)) = margins p k M := by
  obtain ⟨I,i,A,V,r,l,G,e,a,B⟩ := hd.realize h g 1 (by decide)
  have hx : D univ = spectrum p k (Diagram.select G e univ) a := by
    ext z
    rw [spectrum_iff,(B.run univ).exact]
  rw [permanent h hd,hx,← exact_hull h.den,full_iff h.den]

end FracDenom.Tables
