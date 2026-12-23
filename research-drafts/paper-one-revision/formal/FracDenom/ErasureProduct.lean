/-
Projection realizes the surviving budgets. Every other witness
maps to the same product. No compatibility is needed between the
colorings being recorded at different folds.
-/
import FracDenom.ErasureBlock

open Finset SimpleGraph
namespace FracDenom.Erasure
open Swing Palettes

variable {p a b s : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
    (h : Step f p) (e : Before p E) (hl : ∀ s, a*s ≤ b*f s)

theorem fits (s : ℕ) (hs : s ∉ E) : foldPrice (product h e hl) s ≤ f s := by
  apply h.extend e _ _ s hs
  intro t ht hu he
  let i : Slot p E := ⟨t,mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨ht,hu⟩,he⟩)⟩
  exact HasFold.bound ⟨Fin (f t),inferInstance,Fintype.card_fin _,⟨Palettes.read _ i⟩⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem maps (hu : ∀ t ∉ E, foldPrice G t ≤ f t) :
    Nonempty (G →g product h e hl) := by
  have he (i : Slot p E) : Nonempty (Fold G (Fin (f i.val)) i.val) := by
    obtain ⟨A,j,hc,⟨q⟩⟩ := foldPrice.le.mp (hu i.val (entry h e i).2.2)
    exact ⟨q.relabel (Fintype.equivFinOfCardEq hc)⟩
  let w (i) := (he i).some
  exact ⟨⟨fun v i => ⟨(w i).colors v,(w i).size v⟩,fun r i => (w i).separate r⟩⟩

theorem largest (hu : ∀ t ∉ E, foldPrice G t ≤ f t) (s : ℕ) :
    foldPrice G s ≤ foldPrice (product h e hl) s := by
  obtain ⟨q⟩ := maps h e hl hu
  obtain ⟨A,j,hc,⟨u⟩⟩ := foldPrice.has (product h e hl) s
  exact HasFold.bound ⟨_,j,hc,⟨u.pull q (fun _ _ r => q.map_adj r)⟩⟩

theorem original (hf : Price f) (s : ℕ) : f s ≤ foldPrice (product h e hl) s := by
  obtain ⟨V,i,G,hg⟩ := hf
  exact (hg s).ge.trans (largest h e hl (G := G) (fun _ _ => (hg _).le) s)

theorem complete (hf : Price f) (hs : s ∉ E) : foldPrice (product h e hl) s = f s :=
  le_antisymm (fits h e hl _ hs) (original h e hl hf s)

theorem none (p : ℕ) : Before p ∅ := fun _ he => (notMem_empty _ he).elim

theorem recognizes : Price f ↔ ∀ s, foldPrice (product h (none p) hl) s = f s :=
  ⟨fun hf _ => complete h _ hl hf (notMem_empty _),
    fun he => ⟨_,inferInstance,_,he⟩⟩

theorem inhabited (hu : ∀ t, t ≤ f t) : Nonempty (Point (layer h e hl)) := by
  have hh (i : Slot p E) : i.val ≤ (univ : Finset (Fin (f i.val))).card := by
    rw [card_univ,Fintype.card_fin]
    exact hu _
  choose v _ hv using fun i => exists_subset_card_eq (hh i)
  exact ⟨fun i => ⟨v i,hv i⟩⟩

end FracDenom.Erasure
