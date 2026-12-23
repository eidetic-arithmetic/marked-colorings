/-
Saturated cliques and a one-way implication of equal-mass events give
synchronization across the distributed links.
-/
import FracDenom.SquareDegree

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem cov_one_of_tight_clique (f : FracColoring G) {K : Finset V}
    (hK : G.IsClique (K : Set V)) (hf : f.weight = K.card) {v : V} (hv : v ∈ K) :
    cov f.w v = 1 := by
  have hsum : ∑ u ∈ K, cov f.w u = K.card := by
    rw [sum_cov]
    have he (I) : f.w I * ((I ∩ K).card : ℝ) = f.w I := by
      by_cases h : f.w I = 0
      · simp [h]
      rw [card_inter_clique_eq_one f hK hf h]; simp
    simp_rw [he]; exact hf
  have hn : ∀ u ∈ K, 0 ≤ cov f.w u - 1 := fun u _ => sub_nonneg.2 (f.cover u)
  have hz : ∑ u ∈ K, (cov f.w u - 1) = 0 := by
    rw [Finset.sum_sub_distrib,hsum]; simp
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz v hv)

theorem agree_of_implication (f : FracColoring G) {v w : V} (he : cov f.w v = cov f.w w)
    (h : ∀ J, f.w J ≠ 0 → v ∈ J → w ∈ J)
    {I : Finset V} (hI : f.w I ≠ 0) : v ∈ I ↔ w ∈ I := by
  refine ⟨h I hI,fun hw => ?_⟩
  by_contra hv
  rw [cov_eq,cov_eq] at he
  apply ne_of_lt _ he
  refine Finset.sum_lt_sum (fun J _ => ?_) ⟨I,mem_univ I,?_⟩
  · by_cases hz : f.w J = 0
    · simp [hz]
    by_cases hx : v ∈ J
    · simp [hx,h J hz hx]
    · simp only [ite_eq_right hx]; split <;> first | exact le_rfl | exact f.nonneg J
  · rw [ite_eq_right hv,ite_eq_left hw]
    exact lt_of_le_of_ne (f.nonneg I) (Ne.symm hI)

namespace Square
noncomputable section
variable (G) {k t : ℕ} (L : Layout k t)

def clique (k : ℕ) (i : Block G) (a : Fin t) : Finset (Vertex G k t) :=
  insert (tip G i a) (hubs G k t i)

lemma isClique (i : Block G) (a : Fin t) :
    (graph G L).IsClique (clique G k i a : Set (Vertex G k t)) := by
  intro x hx y hy h
  simp only [mem_coe,clique,mem_insert,hubs,mem_image,mem_univ,true_and] at hx hy
  rcases hx with rfl|⟨c,rfl⟩ <;> rcases hy with rfl|⟨d,rfl⟩
  · exact (h rfl).elim
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact ⟨rfl,fun he => h (congrArg (hub G i) he)⟩

lemma card_clique (i : Block G) (a : Fin t) : (clique G k i a).card = k+1 := by
  rw [clique,card_insert_of_notMem (tip_not_hubs G _ _ _),card_hubs]

theorem covered (x : Vertex G k t) :
    ∃ K : Finset (Vertex G k t), x ∈ K ∧ K.card = k+1 ∧ (graph G L).IsClique (K : Set _) := by
  obtain ⟨i,c|a⟩ := x
  · refine ⟨_,?_,card_clique G i (key L),isClique G L i (key L)⟩
    exact mem_insert.mpr (.inr ((mem_hubs G).mpr rfl))
  · exact ⟨_,mem_insert_self _ _,card_clique G i a,isClique G L i a⟩

theorem chi_ge (v : V) : ((k+1 : ℕ) : ℝ) ≤ fracChromaticNumber (graph G L) := by
  have h := card_le_fracChromaticNumber_of_isClique (isClique G L (last G v) (key L))
  rwa [card_clique] at h

variable {G L} (f : FracColoring (graph G L)) (hf : f.weight = (↑(k+1 : ℕ) : ℝ))
include hf

lemma local_sync {I : Finset (Vertex G k t)} (hI : f.w I ≠ 0) (i : Block G) (a b : Fin t) :
    tip G i a ∈ I ↔ tip G i b ∈ I := by
  exact mem_iff_of_shared_clique f (tip_not_hubs G _ _ _) (tip_not_hubs G _ _ _)
    (isClique G L i a) (isClique G L i b) (by rw [hf,card_hubs]; push_cast; rfl) hI

lemma forward {i j : Block G} (e : Step G i j) (I : Finset (Vertex G k t))
    (hI : f.w I ≠ 0) (h : tip G i (key L) ∈ I) : tip G j (key L) ∈ I := by
  have hhit := card_inter_clique_eq_one f (isClique G L j (key L))
    (by rw [card_clique]; exact hf) hI
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (I ∩ clique G k j (key L)).card by omega)
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  rcases mem_insert.mp hx' with rfl | hhub
  · exact hx
  obtain ⟨c,_,rfl⟩ := mem_image.mp hhub
  have ha := (local_sync f hf hI i (key L) (L (.inl c)).1).mp h
  have he : (graph G L).Adj (tip G i (L (.inl c)).1) (hub G j c) :=
    Or.inr ⟨e,rfl⟩
  exact (hI (f.indep I (fun hind => hind ha hx he.ne he))).elim

lemma step_sync {i j : Block G} (e : Step G i j)
    {I : Finset (Vertex G k t)} (hI : f.w I ≠ 0) :
    tip G i (key L) ∈ I ↔ tip G j (key L) ∈ I := by
  have hc (l : Block G) : cov f.w (tip G l (key L)) = 1 :=
    cov_one_of_tight_clique f (isClique G L l _) (by rw [card_clique]; exact hf)
      (mem_insert_self _ _)
  exact agree_of_implication f ((hc i).trans (hc j).symm) (forward f hf e) hI

theorem sync {I : Finset (Vertex G k t)} (hI : f.w I ≠ 0) (i : Block G) (a : Fin t) :
    tip G i a ∈ I ↔ mark G L i.1 ∈ I := by
  have hc (v : V) (l : Fin (PortChain.slots G v + 1)) :
      tip G ⟨v,l⟩ (key L) ∈ I ↔ tip G ⟨v,0⟩ (key L) ∈ I := by
    induction l using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have he : Step G ⟨v,j.castSucc⟩ ⟨v,j.succ⟩ := ⟨rfl,rfl⟩
      exact (step_sync f hf he hI).symm.trans ih
  exact (local_sync f hf hI i a _).trans ((hc i.1 i.2).trans (hc i.1 (Fin.last _)).symm)

theorem independent (I : Finset (Vertex G k t)) (hI : f.w I ≠ 0) :
    G.IsIndepSet (ColoringTransport.preSet (mark G L) I : Set V) := by
  intro v hv w hw _ e
  have hI' : (graph G L).IsIndepSet (I : Set _) := by
    by_contra hne; exact hI (f.indep _ hne)
  exact hI' ((sync f hf hI (incident G e) (key L)).mpr (ColoringTransport.mem_preSet _ _ v |>.mp hv))
    ((sync f hf hI (incident G e.symm) (key L)).mpr (ColoringTransport.mem_preSet _ _ w |>.mp hw))
    (edge G L e).ne (edge G L e)

end
end Square
end FracDenom
