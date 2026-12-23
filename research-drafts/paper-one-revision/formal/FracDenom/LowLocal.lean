/-
A binary test that accepts every nearby pair away from its
active price. Copies are joined only at well separated sites.
-/
import FracDenom.LowSeed

open SimpleGraph Finset
namespace FracDenom.Low
open Interpolation Swing Paste

abbrev Binary (f : ℕ → ℕ) (t : ℕ) := Palette (f t) t → Palette (f t) t → Prop

def Local (f : ℕ → ℕ) (t g d m : ℕ) (R : Binary f t) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : Bool → V),
    Frame G a g d ∧ Fintype.card V ≤ m ∧
    (∀ X, Supports G a X ↔ binary R X) ∧
    (∀ ⦃s n⦄, f s ≤ n → (s ≠ t ∨ f s < n) → ∀ X : Bool → Palette n s,
      near (X false) (X true) → Supports G a X)

def FreeAt (f : ℕ → ℕ) (I : Type) (g d m : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ m ∧ Floor G f ∧
    ∀ s n, f s ≤ n → ∀ X : I → Palette n s, Supports G a X

def System (f : ℕ → ℕ) (t g d m : ℕ) (R : Binary f t) {I : Type} (S : I → I → Prop) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ m ∧ Floor G f ∧
    (∀ X, Supports G a X ↔ ∀ i j, S i j → R (X i) (X j)) ∧
    (∀ ⦃s n⦄, f s ≤ n → (s ≠ t ∨ f s < n) → ∀ X : I → Palette n s,
      (∀ i j, S i j → near (X i) (X j)) → Supports G a X)

variable {I : Type} {f : ℕ → ℕ} {t g d e m n : ℕ} {R : Binary f t}

theorem local_pairs (h : FreeAt f I g d m) (k : Local f t (g+1) e n R)
    (T : Finset (I × I)) (hi : ∀ i, (i,i) ∉ T) :
    System f t g (d+T.card*e) (m+T.card*n) R (fun i j => (i,j) ∈ T) := by
  classical
  induction T using Finset.induction with
  | empty =>
    obtain ⟨V,i,G,a,hg,hv,hf,hu⟩ := h
    simp only [card_empty,zero_mul,add_zero]
    exact ⟨V,i,G,a,hg,hv,hf,fun X => ⟨by simp,fun _ => hu _ _ le_rfl X⟩,
      fun _ _ hn _ X _ => hu _ _ hn X⟩
  | insert x T hx ih =>
    obtain ⟨V,i,G,a,hg,hv,hf,hu,hw⟩ := ih (fun i he => hi i (mem_insert_of_mem he))
    obtain ⟨W,j,H,b,hh,hl,he,hk⟩ := k
    have hd : x.1 ≠ x.2 := by
      intro ha
      exact hi x.1 (mem_insert.mpr (Or.inl (Prod.ext rfl ha)))
    let σ := marks x.1 x.2
    have hs : Function.Injective σ := marks_inj hd
    rw [card_insert_of_notMem hx,Nat.succ_mul _ e,Nat.succ_mul _ n,← add_assoc,← add_assoc]
    refine ⟨_,inferInstance,_,_,hg.attach hh hs,
      (Paste.order (V := V) (b := b)).trans (Nat.add_le_add hv hl),hf.attach H _ b,?_,?_⟩
    · intro X
      rw [attached (σ := σ) _ hh.inject,hu,he]
      constructor
      · rintro ⟨hu',hx'⟩ i j h
        rcases mem_insert.mp h with e|e
        · change R (X x.1) (X x.2) at hx'
          rw [← e] at hx'
          exact hx'
        exact hu' _ _ e
      exact fun q => ⟨fun _ _ r => q _ _ (mem_insert_of_mem r),q _ _ (mem_insert_self ..)⟩
    intro s l hn ht X hy
    exact (attached (σ := σ) _ hh.inject _).mpr
      ⟨hw hn ht X (fun _ _ r => hy _ _ (mem_insert_of_mem r)),
       hk hn ht _ (hy _ _ (mem_insert_self ..))⟩

theorem system [Fintype I] (h : FreeAt f I g d m) (k : Local f t (g+1) e n R)
    (S : I → I → Prop) (hi : ∀ i, ¬S i i) :
    System f t g (d+Fintype.card (I × I)*e) (m+Fintype.card (I × I)*n) R S := by
  classical
  let T := univ.filter (fun z : I × I => S z.1 z.2)
  have he : (fun i j => (i,j) ∈ T) = S := by funext i j; simp [T]
  have hu := local_pairs h k T (fun i => by simp [T,hi])
  rw [he] at hu
  obtain ⟨V,i,G,a,hg,hv,hf,ht⟩ := hu
  have hd : Frame G a g (d+Fintype.card (I × I)*e) :=
    {hg with degree := fun x =>
      (hg.degree x).trans (Nat.add_le_add_left (Nat.mul_le_mul_right e (card_le_univ T)) d)}
  exact ⟨V,i,G,a,hd,hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n (card_le_univ T)) m),hf,ht⟩

end FracDenom.Low
