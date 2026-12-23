/-
A single duplicated position. At the fractional bound the twin agrees
with the original, but at the smallest strictly larger palette it allows
one exchange, even when the fold is smaller than the denominator.
-/
import FracDenom.CircleSlack
import FracDenom.SeriesFold
import FracDenom.Twins

open Finset SimpleGraph
namespace FracDenom.Rings

def Covered {V : Type} (p k : ℕ) [NeZero p] (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ (f : circle p k →g G) (i : ZMod p), f i = x

theorem covered_graph {V : Type} (p k : ℕ) [NeZero p] (F : SimpleGraph V) :
    Covered p k (graph p k F) := by
  rintro ⟨x,j,i⟩
  exact ⟨copy p k F x j,i,rfl⟩

namespace Duplicate

variable {p k s t : ℕ} [NeZero p]

abbrev Vert (p : ℕ) := ZMod p ⊕ Fin 1
def start (p : ℕ) : Vert p := Sum.inl 0
def stop (p : ℕ) : Vert p := Sum.inr 0

def net (p k : ℕ) [NeZero p] := Twins.graph (circle p k) 0 1

theorem covered_many (p k m : ℕ) [NeZero p] :
    Covered p k (Twins.graph (circle p k) 0 m) := by
  rintro (x|i)
  · exact ⟨Twins.ins _ _ _,x,rfl⟩
  · let f (z : ZMod p) : ZMod p ⊕ Fin m := if z = 0 then Sum.inr i else Sum.inl z
    have he (z) : Twins.collapse 0 m (f z) = z := by
      unfold f
      split <;> simp_all [Twins.collapse]
    refine ⟨⟨f,?_⟩,0,by change f 0 = _; simp [f]⟩
    intro x y a
    change (circle p k).Adj (Twins.collapse 0 m (f x)) (Twins.collapse 0 m (f y))
    rwa [he,he]

theorem covered (p k : ℕ) [NeZero p] : Covered p k (net p k) := covered_many p k 1

omit [NeZero p] in
theorem swap_one {Ω : Type} [DecidableEq Ω] {A U : Finset Ω}
    (hs : 0 < s) (ha : A.card = s) (hx : A ⊆ U) (hu : s < U.card)
    (r : ℕ) (hr : r ≤ 1) :
    ∃ B ⊆ U, B.card = s ∧ (A ∩ B).card + r = s := by
  by_cases he : r = 0
  · exact ⟨A,hx,ha,by simp [ha,he]⟩
  obtain ⟨o,ho⟩ := card_pos.mp (hs.trans_eq ha.symm)
  obtain ⟨x,hx',hne⟩ := exists_mem_notMem_of_card_lt_card (ha.trans_lt hu)
  have eq : A ∩ insert x (A.erase o) = A.erase o := by
    ext y
    by_cases e : y = x
    · simp [e,hne]
    · simp [e]
  refine ⟨insert x (A.erase o),insert_subset hx' ((erase_subset ..).trans hx),?_,?_⟩
  · rw [card_insert_of_notMem (fun h => hne (mem_of_mem_erase h)),card_erase_of_mem ho,ha]
    omega
  · rw [eq,card_erase_of_mem ho,ha]
    omega

variable (h : Ratio p k)
include h

theorem equal {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (f : Fold (net p k) Ω (k*t)) (hn : Fintype.card Ω = p*t) :
    f.colors (start p) = f.colors (stop p) := by
  let g : Fold (circle p k) Ω (k*t) := f.pull Sum.inl (fun _ _ a => a)
  obtain ⟨c,hc⟩ := decode h g hn
  exact (hc.copy h 0 (f.size (stop p)) (fun _ a => f.separate a)).symm

theorem move (hs : 0 < s) :
    Moves (net p k) (start p) (stop p) s (extra p k s) 1 := by
  obtain ⟨m,r⟩ := extra_balanced h s
  obtain ⟨U,hu,hd,he⟩ := raw_circle h r
  choose A ha hc using fun i => exists_subset_card_eq (hu i)
  apply Moves.of_distances
  intro b hb
  obtain ⟨B,hB,hb',he'⟩ := swap_one hs (hc 0) (ha 0) (he (extra_strict h s)) b hb
  let C : Vert p → Finset (Fin (extra p k s)) := Sum.elim A (fun _ => B)
  have hC (x) : (C x).card = s := by cases x with
    | inl i => exact hc i
    | inr _ => exact hb'
  have hU (x) : C x ⊆ U (Twins.collapse 0 1 x) := by cases x with
    | inl i => exact ha i
    | inr _ => exact hB
  have hh : ∀ ⦃x y⦄, (net p k).Adj x y → Disjoint (C x) (C y) :=
    fun x y e => (hd e).mono (hU x) (hU y)
  exact ⟨_,he',_,inferInstance,inferInstance,⟨C,hC,hh⟩,Fintype.card_fin _,fun _ => rfl⟩

end Duplicate
end FracDenom.Rings
