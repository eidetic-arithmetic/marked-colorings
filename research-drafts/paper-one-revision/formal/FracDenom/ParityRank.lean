/-
A relative version of the forest argument. Above a cutoff the
old graph remains. A new cycle meeting a lower rank would have
two different edges ascending from its least vertex.
-/
import FracDenom.ParityDegree

open SimpleGraph Finset
namespace FracDenom.Parity
open Diagram

variable {V U : Type} {j g M : ℕ} {G H : SimpleGraph V}

theorem wide_sub (h : g ≤ G.egirth) (f : U ↪ V) : g ≤ (G.comap f).egirth := by
  let e : G.comap f →g G := ⟨f,fun a => a⟩
  apply le_egirth.mpr
  intro x w hw
  simpa using le_egirth.mp h (f x) (w.map e) (hw.map f.injective)

theorem ranked (h : g ≤ G.egirth) (r : V → ℕ)
    (hi : ∀ a b, r a < M → r a = r b → a = b)
    (he : ∀ ⦃a b⦄, H.Adj a b → (G.Adj a b ∧ r a = M ∧ r b = M) ∨
      (r a+1 = r b ∧ r b < M) ∨ (r b+1 = r a ∧ r a < M)) :
    g ≤ H.egirth := by
  classical
  apply le_egirth.mpr
  intro v w hw
  obtain ⟨x,hx,hm⟩ := exists_min_image w.support.toFinset r
    ⟨v,List.mem_toFinset.mpr w.start_mem_support⟩
  by_cases hlow : r x < M
  · let t := w.rotate x (List.mem_toFinset.mp hx)
    have ht : t.IsCycle := hw.rotate _
    have hl (i) : r x ≤ r (t.getVert i) :=
      hm _ (List.mem_toFinset.mpr ((w.mem_support_rotate_iff x _).mp (t.getVert_mem_support i)))
    have hu (y) (hy : H.Adj x y) (hb : r x ≤ r y) : r x+1 = r y ∧ r y < M := by
      rcases he hy with ⟨_,ha,_⟩|e|e
      · omega
      · exact e
      · omega
    have ha := hu _ (t.adj_snd ht.not_nil) (hl _)
    have hb := hu _ (t.adj_penultimate ht.not_nil).symm (hl _)
    exact (ht.snd_ne_penultimate (hi _ _ ha.2 (ha.1.symm.trans hb.1))).elim
  have hh : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro ha
      have hb := hm _ (List.mem_toFinset.mpr (w.fst_mem_support_of_mem_edges ha))
      rcases he (w.adj_of_mem_edges ha) with ⟨hu,_⟩|e|e
      · exact hu
      all_goals omega
  simpa using le_egirth.mp h v _ (hw.transfer hh)

def rank : Vertex V j → ℕ
  | some (.inr (i,u)) => 2*i.val+u.toNat
  | _ => 2*j

theorem unique_rank (a b : Vertex V j) (ha : rank a < 2*j) (hb : rank a = rank b) : a = b := by
  rcases a with _|_|⟨i,_|_⟩ <;> rcases b with _|_|⟨k,_|_⟩ <;>
    simp [rank,Fin.ext_iff] at ha hb ⊢ <;> omega

def major (x y : V) (j : ℕ) [DecidableEq V] : Finset (Vertex V j) :=
  {none,old j x,old j y}

variable [DecidableEq V] {x y : V} {a b : Vertex V j}

lemma even_rank {k : Fin (j+1)} (h : evenAt x k ∉ major x y j) :
    rank (evenAt x k) + 1 = 2*k.val := by
  cases k using Fin.cases
  · simp [major] at h
  · simp [right,rank]; omega

lemma odd_rank {k : Fin (j+1)} (h : oddAt y k ∉ major x y j) :
    rank (oddAt y k) = 2*k.val ∧ rank (oddAt y k) < 2*j := by
  cases k using Fin.lastCases
  · simp [major] at h
  · simp [left,rank]

theorem edge_rank (ha : a ∉ major x y j) (hb : b ∉ major x y j)
    (e : (allOn G x y j).Adj a b) :
    ((G.map (old j)).Adj a b ∧ rank a = 2*j ∧ rank b = 2*j) ∨
      (rank a+1 = rank b ∧ rank b < 2*j) ∨ (rank b+1 = rank a ∧ rank a < 2*j) := by
  rcases e with ((e|⟨k,_,e⟩)|⟨k,_,e⟩)|⟨i,_,e⟩
  · obtain ⟨v,w,_,rfl,rfl⟩ := (map_adj ..).mp e
    exact Or.inl ⟨e,rfl,rfl⟩
  · rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨(even_rank ha).trans (odd_rank hb).1.symm,(odd_rank hb).2⟩)
    · exact Or.inr (Or.inr ⟨(even_rank hb).trans (odd_rank ha).1.symm,(odd_rank ha).2⟩)
  · rcases ((edge_adj ..).mp e).1 with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact (ha (mem_insert_self ..)).elim
    · exact (hb (mem_insert_self ..)).elim
  · rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      right <;> simp [pairs,rank,left,right] <;> omega

theorem base {D : ℕ} [Fintype V] (h : g ≤ G.egirth) (hd : DegLE G D)
    (ha : x ≠ y) (j : ℕ) : Canopy.Base (allOn G x y j) (major x y j) (D+3) g := by
  refine ⟨fun v hv => limited hd ha _ (fun e => hv (by simp [major,e])),?_⟩
  let φ := Function.Embedding.subtype (fun v : Vertex V j => v ∉ major x y j)
  apply ranked (M := 2*j) (wide_sub (Canopy.wide_map h (old j)) φ) (fun a => rank a.val)
  · exact fun a b hu he => Subtype.ext (unique_rank _ _ hu he)
  · exact fun a b e => edge_rank a.property b.property e

end FracDenom.Parity
