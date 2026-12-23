/-
Identify two pairs of blocks in two different alphabets.
-/
import FracDenom.WholePair

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger
variable (p : Color I t κ m L) (q : Packing κ m g v)
include p q
open TwoBlock
variable (h : g x = g y) (d : x ≠ y) (u : g a = g b) (e : a ≠ b)
include h d u e

noncomputable def together (κ : X → K) (k : K) (v : U → I → X) (f : Frame U I)
    (x y a b : U) (i : I) (s : Finset (PairIndex I)) :=
  splice κ k (pairInput v f x y i s) (pairInput v f a b i s)

theorem paired (k : K) (f : Frame U I) : EdgeGrid.Array t
    (fun i s => L (together κ k v f x y a b i s)) := by
  have ok (i : I) (s : Finset (PairIndex I)) (n : s.card = 2) :=
    splice_panel (legal q h d f i n) (legal q u e f i n) k
  exact ⟨p.size,pair_card I,p.names,fun i s n => p.lists (ok i s n),
    fun i j s s' l r n w => p.apart (ok i s l) (ok j s' r)
      (splice_apart (pair_apart q h d f n w) (pair_apart q u e f n w) κ k)⟩

theorem merged_gap (n : g a ≠ g x) (f : Frame U I) :
    face (cube L v) f {y,b} ≤ face (cube L v) f {x,a}+1 := by
  have z := TwoBlock.interval (paired p q h d u e (g x) f) (Panels.split I).symm
  have l : ∀ i j, together κ (g x) v f x y a b j {left I i,right I j} =
      input v (Witness.mix f {x,a} i j) := by
    intro i j
    rw [together,select_left q h d,select_left q u e,q.splice_mix rfl n]
  have r : ∀ i j, together κ (g x) v f x y a b j {right I i,left I j} =
      input v (Witness.mix f {y,b} i j) := by
    intro i j
    rw [together,select_right q h d,select_right q u e,q.splice_mix h.symm (u ▸ n : g b ≠ g x)]
  unfold TwoBlock.value TwoBlock.square at z
  simp only [face,cube,← l,← r]
  simpa [together,pairInput,Panels.place] using z

end FracDenom.Whole
