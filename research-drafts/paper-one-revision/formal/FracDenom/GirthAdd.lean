/-
A cycle containing a specified edge contains a detour avoiding that
edge. This allows a construction by successive choices of far targets.
-/
import FracDenom.Split

open SimpleGraph Finset
namespace FracDenom.Girth

variable {V : Type} {G H : SimpleGraph V} {x y z : V} {g D : ℕ}

def Far (G : SimpleGraph V) (g : ℕ) (x y : V) := ∀ w : G.Walk x y, g ≤ w.length

theorem Far.symm (h : Far G g x y) : Far G g y x :=
  fun w => by simpa using h w.reverse

theorem Far.ne (h : Far G g x y) (hg : 0 < g) : x ≠ y := by
  rintro rfl
  exact hg.not_ge (h .nil)

theorem detour {w : G.Walk z z} (hw : w.IsCycle) (he : s(x,y) ∈ w.edges) :
    ∃ q : G.Walk x y, s(x,y) ∉ q.edges ∧ q.length ≤ w.length := by
  classical
  let hx := w.fst_mem_support_of_mem_edges he
  let c := w.rotate x hx
  have hy : y ∈ c.support := (w.mem_support_rotate_iff x hx).mpr
    (w.snd_mem_support_of_mem_edges he)
  have ht : c.IsTrail := hw.isTrail.rotate hx
  have hl : c.length = w.length := w.length_rotate _ _
  by_cases h : s(x,y) ∈ (c.takeUntil y hy).edges
  · refine ⟨(c.dropUntil y hy).reverse,?_,?_⟩
    · rw [Walk.edges_reverse, List.mem_reverse]
      exact ht.disjoint_edges_takeUntil_dropUntil hy h
    · rw [Walk.length_reverse, ← hl]
      have hp := congrArg Walk.length (c.take_spec hy)
      rw [Walk.length_append] at hp
      omega
  · exact ⟨_,h,(c.length_takeUntil_le_length hy).trans_eq hl⟩

theorem protect (base : g ≤ G.egirth)
    (extra : ∀ {x y}, H.Adj x y → ¬ G.Adj x y →
      ∀ w : H.Walk x y, s(x,y) ∉ w.edges → g ≤ w.length) : g ≤ H.egirth := by
  rw [le_egirth]
  intro z w hw
  by_cases h : ∀ e ∈ w.edges, e ∈ G.edgeSet
  · simpa using le_egirth.mp base z _ (hw.transfer h)
  push Not at h
  obtain ⟨e,he,hg⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨q,hq,hl⟩ := detour hw he
    exact_mod_cast (extra (w.adj_of_mem_edges he) hg q hq).trans hl

theorem Far.add (h : Far G g x y) (base : g ≤ G.egirth) :
    g ≤ (G ⊔ edge x y).egirth := by
  apply protect base
  intro a b e hne w hw
  have ha : (edge x y).Adj a b := e.resolve_left hne
  have he : s(a,b) = s(x,y) := by
    have hh : s(a,b) ∈ (edge x y).edgeSet := ha
    rw [edgeSet_edge] at hh
    exact hh.1
  have hb : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    intro e hi
    have ht := w.edges_subset_edgeSet hi
    rw [edgeSet_sup,edgeSet_edge] at ht
    exact ht.resolve_right fun h' => hw ((show e = s(a,b) from
      (show e = s(x,y) from h'.1).trans he.symm) ▸ hi)
  have hf : Far G g a b := by
    rcases ((edge_adj ..).mp ha).1 with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact h1.symm ▸ h2.symm ▸ h
    · exact h1.symm ▸ h2.symm ▸ h.symm
  simpa using hf (w.transfer G hb)

variable [Fintype V]

open Classical in
noncomputable def nbr (G : SimpleGraph V) (x : V) :=
  univ.filter (fun y => G.Adj x y)

@[simp] theorem mem_nbr : y ∈ nbr G x ↔ G.Adj x y := by classical simp [nbr]

theorem card_nbr (G : SimpleGraph V) (x : V) :
    (nbr G x).card = (G.neighborSet x).ncard := by
  have h : G.neighborSet x = ↑(nbr G x) := by ext; simp
  rw [h, Set.ncard_coe_finset]

theorem small_ball (hd : DegLE G D) (g : ℕ) (x : V) :
    ∃ B : Finset V, B.card ≤ (D+1)^g ∧ ∀ y ∉ B, Far G (g+1) x y := by
  classical
  induction g generalizing x with
  | zero =>
    refine ⟨{x},by simp,?_⟩
    intro y hy w
    cases w with
    | nil => simp at hy
    | cons => simp
  | succ g ih =>
    choose B hb hf using ih
    let S := insert x (nbr G x)
    refine ⟨S.biUnion B,?_,?_⟩
    · have hs : S.card ≤ D+1 := (card_insert_le ..).trans
        (Nat.succ_le_succ ((card_nbr G x).trans_le (hd x)))
      calc
        _ ≤ ∑ z ∈ S, (B z).card := card_biUnion_le
        _ ≤ ∑ _ ∈ S, (D+1)^g := sum_le_sum (fun z _ => hb z)
        _ = S.card * (D+1)^g := by simp
        _ ≤ (D+1)^(g+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hs
    · intro y hy w
      cases w with
      | nil =>
        have hn : x ∉ B x := fun h => hy (mem_biUnion.mpr ⟨x,mem_insert_self ..,h⟩)
        have := hf x x hn .nil
        simp at this
      | @cons _ u _ e w =>
        have hn : y ∉ B u :=
          fun h => hy (mem_biUnion.mpr ⟨u,mem_insert_of_mem (mem_nbr.mpr e),h⟩)
        simpa using Nat.succ_le_succ (hf u y hn w)

end FracDenom.Girth
