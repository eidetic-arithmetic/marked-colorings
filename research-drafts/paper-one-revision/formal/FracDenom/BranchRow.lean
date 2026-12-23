/-
Compile a row of conjunctions. A position contributes once per
satisfied term, with no restriction on repetitions.
-/
import FracDenom.BranchBits

open Finset SimpleGraph
namespace FracDenom.Branch
noncomputable section
open Classical

variable {W Ω : Type} {s d : ℕ}

abbrev Term (W : Type) := Finset (W × Bool)
abbrev Test (W : Type) := (W → Bool) → Prop

def hit (T : Term W) : Test W := fun a => ∀ x ∈ T, a x.1 = x.2
def tally (σ : Fin s → W → Bool) (p : Test W) := (univ.filter fun i => p (σ i)).card

structure Row (W : Type) where
  n : ℕ
  body : Fin n → Term W

namespace Row

variable (L : Row W)

def Good (σ : Fin s → W → Bool) := s ≤ ∑ i, tally σ (hit (L.body i))

def Small (d : ℕ) := ∀ i, (L.body i).card ≤ d

def opposite (x : W × Bool) := flag x.1 (!x.2)

variable [DecidableEq W]

def leaf : Contacts (Bank W) L.n :=
  ⟨first W,second W,none,turn (first W) none L.n,fun i => (L.body i).image opposite⟩


def wood := L.leaf.tree

theorem bounded (h : L.Small d) : L.wood.Bounded (d+3) :=
  L.leaf.bounded fun i => card_image_le.trans (h i)

theorem count : Fintype.card L.wood.X = 3*L.n+1 := L.leaf.count

variable [Fintype Ω] [DecidableEq Ω] {f : Fold (bank W) Ω s} {σ : Fin s → W → Bool}

theorem permitted (hn : Fintype.card Ω = 3*s)
    {e : Fin s ↪ Ω} (he : univ.map e = f.colors (first W))
    (hb : ∀ i w b, e i ∈ f.colors (flag w b) ↔ σ i w = b)
    (i : Fin L.n) (o : Ω) :
    (o ∉ f.colors (second W) ∧ ∀ b ∈ L.leaf.row i, o ∉ f.colors b) ↔
      o ∈ f.colors none ∨ o ∈ (univ.filter fun j => hit (L.body i) (σ j)).map e := by
  have h := sectors hn f none
  have hl (j) : e j ∈ f.colors (first W) := by rw [← he]; exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
  have hm (j) : (∀ b ∈ L.leaf.row i, e j ∉ f.colors b) ↔ hit (L.body i) (σ j) := by
    simp only [leaf,mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
      opposite,hb,hit]
    grind [cases Bool]
  constructor
  · rintro ⟨hq,hr⟩
    rcases h.all o with hp|hp|hp
    · right
      obtain ⟨j,hj,rfl⟩ := mem_map.mp (he.symm ▸ (show o ∈ f.colors (first W) from hp))
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨hj,(hm j).mp hr⟩,rfl⟩
    · exact (hq hp).elim
    · exact Or.inl hp
  · rintro (h₀|h₀)
    · refine ⟨Finset.disjoint_left.mp h.qr.symm h₀,fun b h' => ?_⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp h'
      exact Finset.disjoint_left.mp
        (f.separate (show (bank W).Adj none (opposite x) from trivial)) h₀
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp h₀
      exact ⟨Finset.disjoint_left.mp h.pq (hl _),(hm j).mpr (mem_filter.mp hj).2⟩

theorem check (hn : Fintype.card Ω = 3*s) (h : Sample f σ) :
    L.wood.Accepts f.colors s ↔ L.Good σ := by
  obtain ⟨e,he,hb⟩ := h
  let T := fun i => (univ.filter fun j => hit (L.body i) (σ j)).map e
  have ht : L.leaf.Reads f.colors s T := by
    refine ⟨sectors hn f none,?_,L.permitted hn he hb⟩
    intro i o ho
    obtain ⟨x,_,rfl⟩ := mem_map.mp ho
    exact (show e x ∈ f.colors (first W) by rw [← he]; exact mem_map.mpr ⟨x,mem_univ _,rfl⟩)
  simpa only [wood,Good,T,card_map,tally] using ht.check (by rfl)

end Row
end
end FracDenom.Branch
