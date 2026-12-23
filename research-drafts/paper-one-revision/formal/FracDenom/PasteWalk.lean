/-
Adding a second graph at mutually distant sites. In a short walk
with endpoints on that graph, excursions into the first graph
must return where they started.
-/
import FracDenom.GirthWedge
import FracDenom.GirthAdd
import FracDenom.FullPaste

open SimpleGraph
namespace FracDenom.Paste
open Girth

variable {V W U : Type} {G : SimpleGraph U} {H : SimpleGraph W}
    {f : W ↪ U} {g : ℕ} {x y : U} {a b : W}

theorem shorten (hf : ∀ i j, i ≠ j → Far G g (f i) (f j))
    (w : (G ⊔ H.map f).Walk x y) (q : G.Walk (f a) x) (hy : y = f b)
    (hl : q.length + w.length < g) :
    ∃ u : H.Walk a b, u.length ≤ w.length ∧
      ∀ i j, s(i,j) ∈ u.edges → s(f i,f j) ∈ w.edges := by
  induction w generalizing a with
  | nil =>
    subst_vars
    have h : a = b := by
      by_contra h
      exact hl.not_ge (by simpa using hf _ _ h q)
    subst b
    exact ⟨.nil,le_rfl,by simp⟩
  | @cons x z y e w ih =>
    rw [Walk.length_cons] at hl
    rcases e with e|e
    · obtain ⟨u,hu,he⟩ := ih (q.concat e) hy (by rw [Walk.length_concat]; omega)
      exact ⟨u,hu.trans (by simp),fun i j h => List.mem_cons_of_mem _ (he i j h)⟩
    obtain ⟨i,j,he,rfl,rfl⟩ := (map_adj f _ _ _).mp e
    have hi : a = i := by
      by_contra h
      have := hf _ _ h q
      omega
    subst a
    obtain ⟨u,hu,hh⟩ := ih (a := j) .nil hy (by rw [Walk.length_nil]; omega)
    refine ⟨u.cons he,by simpa using Nat.succ_le_succ hu,?_⟩
    intro v t ht
    rw [Walk.edges_cons,List.mem_cons] at ht ⊢
    rcases ht with ht|ht
    · exact Or.inl (congrArg (Sym2.map (⇑f)) ht)
    · exact Or.inr (hh _ _ ht)

theorem wide_sup (hg : g ≤ G.egirth) (hh : (g+1:ℕ) ≤ H.egirth)
    (hf : ∀ i j, i ≠ j → Far G g (f i) (f j)) : g ≤ (G ⊔ H.map f).egirth := by
  classical
  apply protect hg
  intro x y e en w hw
  obtain ⟨i,j,he,rfl,rfl⟩ := (map_adj f _ _ _).mp (e.resolve_left en)
  by_contra! hl
  obtain ⟨u,hu,h⟩ := shorten (a := i) hf w .nil rfl (by simpa)
  have hd : (u.bypass.cons he.symm).IsCircuit := by
    refine ⟨u.bypass_isPath.isTrail.cons he.symm ?_,by simp⟩
    intro hm
    rw [Sym2.eq_swap] at hm
    exact hw (h _ _ (u.edges_bypass_subset_edges hm))
  have h₁ : g+1 ≤ (u.bypass.cons he.symm).length := by
    exact_mod_cast hh.trans hd.egirth_le_length
  rw [Walk.length_cons] at h₁
  have := u.length_bypass_le_length
  omega

theorem wide_map (hg : g ≤ G.egirth) (r : U ↪ V) [Nonempty U] :
    g ≤ (G.map r).egirth := by
  let b := Function.invFun r
  have hb := Function.leftInverse_invFun r.injective
  have hs : Side G (G.map r) r b := by
    constructor
    intro x y he
    obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
    right; simp only [b,hb _,h,and_self]
  apply le_egirth.mpr
  intro x w hw
  cases w with
  | nil => exact (hw.ne_nil rfl).elim
  | cons e w =>
    apply hs.long hg _ hw.isTrail
    obtain ⟨u,v,h,hx,hy⟩ := (map_adj _ _ _ _).mp e
    unfold b
    rw [← hx,← hy,hb u,hb v]
    exact h.ne

end FracDenom.Paste
