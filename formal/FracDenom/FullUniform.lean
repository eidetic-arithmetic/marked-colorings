/-
Only finitely many directions have to be tested. They depend
solely on the base and the interface. This makes both the test
for a common dilation and the additive loss uniform.
-/
import FracDenom.FullClash

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

variable {M V J : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] {G : SimpleGraph V} {a : M → V} {p k L : ℕ}
    {H : AddSubmonoid (Record M)}

theorem unrestricted (z : Record M) :
    z ∈ spectrum p k (⊥ : SimpleGraph M) id ↔ Valid p k z := by
  rw [spectrum_iff]
  constructor
  · rintro ⟨Ω,i,j,f,hn,he⟩
    exact (show (z.1,observe id f.mult) = z from Prod.ext rfl he) ▸ valid_fold id f hn
  · intro e
    let x := Sample.pack (k*z.1) 0 z.2
    have hw : Sample.width x = p*z.1 := e.total
    have hx : Sample.Good p k (fun _ => True) x :=
      ⟨by rw [hw]; change p*(k*z.1)+0 = _; ring,e.count,fun _ _ => trivial⟩
    obtain ⟨X,hX,hu⟩ := Sample.lists hx
    let f : Fold (⊥ : SimpleGraph M) (Fin (Sample.width x)) (k*z.1) :=
      ⟨X,hX,fun _ _ h => h.elim⟩
    exact ⟨_,inferInstance,inferInstance,f,(Fintype.card_fin _).trans hw,
      (data_of_fold f).trans hu⟩

theorem checklist (p k : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    ∃ F : Finset (Record M), (∀ z ∈ F, Valid p k z) ∧
      ∀ z, Valid p k z → z ∈ AddSubmonoid.closure (F : Set (Record M)) := by
  obtain ⟨E,hE,hf⟩ := (AddSubmonoid.fg_iff _).mp (finite (p := p) (k := k)
    (⊥ : SimpleGraph M) id)
  refine ⟨hf.toFinset,fun z hz => ?_,fun z hz => ?_⟩
  · rw [← unrestricted,← hE]
    exact AddSubmonoid.subset_closure (hf.mem_toFinset.mp hz)
  · rw [Set.Finite.coe_toFinset,hE,unrestricted]
    exact hz

theorem common {F : Finset (Record M)}
    (h : ∀ z, Valid p k z → z ∈ AddSubmonoid.closure (F : Set (Record M)))
    (e : ∀ z ∈ F, ∃ d : ℕ, 0 < d ∧ d • z ∈ H) :
    ∃ d : ℕ, 0 < d ∧ ∀ z, Valid p k z → d • z ∈ H := by
  classical
  have ha (z : Record M) : ∃ d : ℕ, 0 < d ∧ (z ∈ F → d • z ∈ H) := by
    by_cases hz : z ∈ F
    · obtain ⟨d,hd,he⟩ := e _ hz
      exact ⟨d,hd,fun _ => he⟩
    · exact ⟨1,by decide,fun hx => (hz hx).elim⟩
  choose d hd he using ha
  let q := ∏ z ∈ F, d z
  refine ⟨q,Finset.prod_pos (fun z _ => hd z),fun z hz => ?_⟩
  have hh : ∀ x ∈ AddSubmonoid.closure (F : Set (Record M)), q • x ∈ H := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact H.add_mem hx hy
    | mem x hx =>
      obtain ⟨m,hm⟩ : d x ∣ q := Finset.dvd_prod_of_mem d hx
      rw [hm,mul_comm,mul_smul]
      exact H.nsmul_mem (he x hx) _
  exact hh _ (h z hz)

theorem dilation : Directions p k H ↔ ∃ d : ℕ, 0 < d ∧ ∀ z, Valid p k z → d • z ∈ H := by
  obtain ⟨F,hF,h⟩ := checklist p k M
  exact ⟨fun e => common h (fun z hz => e _ (hF z hz)),
    fun ⟨d,hd,he⟩ z hz => ⟨d,hd,he _ hz⟩⟩

def Penalty (p k : ℕ) (z : Record M) (C : ℕ) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (a : M → V) (L : ℕ), Function.Injective a → Free G a p k L →
    (∀ d : ℕ, 0 < d → d • z ∉ spectrum p k G a) →
    L^2 ≤ (Fintype.card V+C)^(Fintype.card V+C)

theorem one_penalty (h : Ratio p k) (z : Record M) :
    ∃ C, Valid p k z → Penalty p k z C := by
  by_cases e : Valid p k z
  · rcases (Nat.zero_le z.1).eq_or_lt with hz|hz
    · refine ⟨0,fun _ V i j G a L _ _ hd => ?_⟩
      exact (hd 1 (by decide) (by simp [e.zero hz.symm])).elim
    · obtain ⟨C,hC⟩ := missed h e hz
      exact ⟨C,fun _ => hC⟩
  · exact ⟨0,fun hv => (e hv).elim⟩

theorem uniform (h : Ratio p k) (M : Type) [Fintype M] [DecidableEq M] :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (a : M → V) (L : ℕ), Function.Injective a → Free G a p k L →
      ¬Directions p k (spectrum p k G a) →
      L^2 ≤ (Fintype.card V+C)^(Fintype.card V+C) ∧
        (0 < L → Base3.forcingSize L ≤ 4 * ((Fintype.card V:ℝ)+C)) := by
  classical
  obtain ⟨F,hF,hs⟩ := checklist p k M
  choose c hc using fun z : Record M => one_penalty h z
  let C := F.sup c + 2
  have hC : 2 ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro V i j G a L ha hg hd
  have hx : ¬∀ z ∈ F, ∃ d : ℕ, 0 < d ∧ d • z ∈ spectrum p k G a :=
    fun he => hd (dilation.mpr (common hs he))
  push Not at hx
  obtain ⟨z,hz,he⟩ := hx
  have hp := hc z (hF z hz) V G a L ha hg he
  have hm : Fintype.card V + c z ≤ Fintype.card V + C :=
    Nat.add_le_add_left ((Finset.le_sup (f := c) hz).trans (Nat.le_add_right _ _)) _
  have hN : 2 ≤ Fintype.card V + C := by omega
  have hu := hp.trans ((Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hm))
  exact ⟨hu,fun hl => by simpa using Base3.forcingSize_lower hN hl hu⟩

theorem Free.necessary (h : Ratio p k) (ha : Function.Injective a) (hg : ∀ L, Free G a p k L) :
    Directions p k (spectrum p k G a) := by
  by_contra hd
  obtain ⟨C,_,hc⟩ := uniform h M
  let n := (Fintype.card V+C)^(Fintype.card V+C)
  have he : (n+1)^2 ≤ n := (hc V G a _ ha (hg (n+1)) hd).1
  nlinarith

theorem permanent (h : Ratio p k) {D : Family J M} (hd : Regular p k D) (g : ℕ) :
    (∃ (I : Type) (_ : Fintype I) (A : ListOf p k D I) (V : Type) (_ : Fintype V)
      (_ : DecidableEq V) (G : SimpleGraph V) (e : J → V × V) (a : M → V),
      ∀ L, Machine A g L G e a) ↔ Directions p k (D univ) := by
  refine ⟨?_,hd.forever h g⟩
  rintro ⟨I,i,A,V,r,l,G,e,a,B⟩
  have he : D univ = spectrum p k (Diagram.select G e univ) a := by
    ext z
    rw [spectrum_iff,((B 1).run univ).exact]
  rw [he]
  exact Free.necessary h (B 1).marks (fun L => ((B L).run univ).spare)

end FracDenom.Tables
