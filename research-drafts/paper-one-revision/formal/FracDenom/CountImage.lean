/-
An interface for relations on scaled, bounded natural counts. Relations
compose by identifying frequencies of private trial wires. Only the
wires and the triples enter the degree-four realization cost.
-/
import FracDenom.VetoRange

open Finset
namespace FracDenom.Direct
open Base3 Sectors
variable {V W C E W' C' E' I : Type} {s : ℕ}

def Reads (Y : Sys W C E) (v : V → W) (s : ℕ) (x : V → ℕ) :=
  ∃ σ : Fin s → W → Bool, Batch Y σ ∧ ∀ i, freq σ (v i) = x i

def Compiles (P : ℕ → (V → ℕ) → Prop) (size : ℝ) : Prop :=
  ∃ (W C E : Type) (_ : Fintype W) (_ : Fintype C) (_ : Fintype E)
    (Y : Sys W C E) (v : V → W), Function.Injective v ∧
    (Fintype.card W : ℝ) + Fintype.card C ≤ size ∧
    ∀ s, 0 < s → ∀ x, Reads Y v s x ↔ P s x

lemma Reads.bounded {Y : Sys W C E} {v : V → W} {x : V → ℕ}
    (h : Reads Y v s x) (i : V) : x i ≤ s := by
  obtain ⟨τ,-,hτ⟩ := h
  rw [← hτ]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma split_batch {Y : Sys W C E} {Z : Sys W' C' E'} {link : I → W × W'}
    {σ : Fin s → W ⊕ W' → Bool} (h : Batch (combine Y Z link) σ) :
    Batch Y (fun k => σ k ∘ Sum.inl) ∧ Batch Z (fun k => σ k ∘ Sum.inr) ∧
      ∀ i, freq (fun k => σ k ∘ Sum.inl) (link i).1 =
           freq (fun k => σ k ∘ Sum.inr) (link i).2 :=
  ⟨⟨fun i => ((combine_ok _ _ _ _).mp (h.1 i)).1,fun e => h.2 (.inl e)⟩,
   ⟨fun i => ((combine_ok _ _ _ _).mp (h.1 i)).2,fun e => h.2 (.inr (.inl e))⟩,
    fun i => h.2 (.inr (.inr i))⟩

lemma merge_batch {Y : Sys W C E} {Z : Sys W' C' E'} (link : I → W × W')
    {σ : Fin s → W → Bool} {τ : Fin s → W' → Bool}
    (hσ : Batch Y σ) (hτ : Batch Z τ) (hl : ∀ i, freq σ (link i).1 = freq τ (link i).2) :
    Batch (combine Y Z link) (fun k => Sum.elim (σ k) (τ k)) := by
  refine ⟨fun i => (combine_ok _ _ _ _).mpr ⟨hσ.1 i,hτ.1 i⟩,?_⟩
  rintro (e|e|i)
  · exact hσ.2 e
  · exact hτ.2 e
  · exact hl i

namespace Compiles
variable {P Q : ℕ → (V → ℕ) → Prop} {a b : ℝ}

theorem weaken (h : Compiles P a) (hab : a ≤ b)
    (he : ∀ s, 0 < s → ∀ x, P s x ↔ Q s x) : Compiles Q b := by
  obtain ⟨W,C,E,i,j,k,Y,v,hv,hb',ht⟩ := h
  exact ⟨W,C,E,i,j,k,Y,v,hv,hb'.trans hab,fun s hs x => (ht s hs x).trans (he s hs x)⟩

theorem restrict (h : Compiles P a) (v : I → V) (hv : Function.Injective v) :
    Compiles (fun s z => ∃ x, P s x ∧ ∀ i, x (v i) = z i) a := by
  obtain ⟨W,C,E,i,j,k,Y,u,hu,hb,ht⟩ := h
  refine ⟨W,C,E,i,j,k,Y,u ∘ v,hu.comp hv,hb,fun s hs z => ⟨?_,?_⟩⟩
  · rintro ⟨σ,hσ,he⟩
    exact ⟨freq σ ∘ u,(ht s hs _).mp ⟨σ,hσ,fun _ => rfl⟩,he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨σ,hσ,hf⟩ := (ht s hs _).mpr hx
    exact ⟨σ,hσ,fun i => (hf _).trans (he i)⟩

theorem attach {Q : ℕ → (I → ℕ) → Prop} (h : Compiles P a)
    (g : Compiles Q b) (v : I → V) :
    Compiles (fun s x => P s x ∧ Q s (x ∘ v)) (a+b) := by
  obtain ⟨W,C,E,i,j,k,Y,u,hu,hb,ht⟩ := h
  obtain ⟨A,B,D,e,f,l,Z,w,hw,hb',ht'⟩ := g
  let link : I → W × A := fun i => (u (v i),w i)
  let : Fintype I := Fintype.ofInjective w hw
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,combine Y Z link,Sum.inl ∘ u,
    Sum.inl_injective.comp hu,?_,fun s hs x => ⟨?_,?_⟩⟩
  · simp only [Fintype.card_sum,Nat.cast_add]
    linarith
  · rintro ⟨σ,hσ,hf⟩
    obtain ⟨h1,h2,h3⟩ := split_batch hσ
    exact ⟨(ht s hs _).mp ⟨_,h1,hf⟩,
      (ht' s hs _).mp ⟨_,h2,fun i => (h3 i).symm.trans (hf (v i))⟩⟩
  · rintro ⟨hx,hx'⟩
    obtain ⟨σ,hσ,hf⟩ := (ht s hs _).mpr hx
    obtain ⟨τ,hτ,hg⟩ := (ht' s hs _).mpr hx'
    exact ⟨_,merge_batch link hσ hτ (fun i => (hf (v i)).trans (hg i).symm),hf⟩

end Compiles

lemma reads_program (P : Count.Prog V) (hs : 0 < s) (x : V → ℕ) :
    Reads (SectorProg.sys P) SectorProg.wv s x ↔ P.Sol s x := by
  constructor
  · intro h
    have hb := h.bounded
    obtain ⟨σ,hσ,hf⟩ := h
    have he : P.Sol (1 : ℝ) (fun v => mass (fun _ : Fin s => 1 / (s : ℝ)) σ (SectorProg.wv v)) :=
      SectorProg.sound _ (batch_uniform hσ hs)
    simp_rw [uniform_mass,hf] at he
    obtain ⟨⟨h1,h2,h3,h4⟩,-⟩ := he
    have hp : (s : ℝ) ≠ 0 := by positivity
    refine ⟨⟨fun e h => ?_,fun e h => ?_,fun v h => ?_,fun v h => ?_⟩,fun v => ⟨Nat.zero_le _,hb v⟩⟩
    · exact_mod_cast (div_left_inj₀ hp).mp (h1 e h)
    · have hw := h2 e h
      rw [← add_div] at hw
      exact_mod_cast (div_left_inj₀ hp).mp hw
    · exact_mod_cast (div_eq_one_iff_eq hp).mp (h3 v h)
    · exact_mod_cast (div_eq_zero_iff.mp (h4 v h)).resolve_right hp
  · intro h
    obtain ⟨h1,h2,h3⟩ := SectorProg.complete P h
    exact ⟨_,⟨h1,h2⟩,h3⟩

theorem Compiles.program [Fintype V] (P : Count.Prog V) :
    Compiles (fun s x => P.Sol s x) (cost P) := by
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,SectorProg.sys P,SectorProg.wv,
    Sum.inl_injective,?_,fun _ => reads_program P⟩
  norm_cast
  simp only [SectorProg.PW,SectorProg.PC,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_unit,cost]
  omega

end FracDenom.Direct
