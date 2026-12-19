/-
Joining a clique of size l adds precisely l singleton classes to
colorings at a saturated integer base. The argument handles fractional
weights and natural multiplicities by the same finite sums.
-/
import FracDenom.SquareTransport

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.Cone
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : ℕ)
variable {b s : ℕ}

def graph : SimpleGraph (V ⊕ Fin l) where
  Adj
    | .inl v,.inl w => G.Adj v w
    | .inr i,.inr j => i ≠ j
    | _,_ => True
  symm := by
    constructor
    rintro (v|i) (w|j) h
    · exact h.symm
    · exact trivial
    · exact trivial
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (v|i) h
    · exact G.loopless.irrefl _ h
    · exact h rfl

lemma covered [Nonempty V] (h : Covered G b) : Covered (graph G l) (b+l) := by
  have hK (v : V) := h v
  choose K hv hc ht using hK
  let C (v) := (K v).disjSum (univ : Finset (Fin l))
  have size (v) : (C v).card = b+l := by simp [C,hc]
  have clique (v) : (graph G l).IsClique (C v : Set _) := by
    rintro (x|i) hx (y|j) hy e
    · exact ht v (by simpa [C] using hx) (by simpa [C] using hy) (fun he => e (he ▸ rfl))
    · exact trivial
    · exact trivial
    · exact fun he => e (congrArg Sum.inr he)
  rintro (v|i)
  · exact ⟨C v,by simp [C,hv],size v,clique v⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨C v,by simp [C],size v,clique v⟩

lemma connected (hg : G.Connected) : (graph G l).Connected := by
  obtain ⟨v⟩ := hg.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl v,?_⟩
  rintro (w|i)
  · obtain ⟨p⟩ := hg v w
    have reach {x y : V} (p : G.Walk x y) : (graph G l).Reachable (.inl x) (.inl y) := by
      induction p with
      | nil => exact .rfl
      | @cons a b _ e _ ih =>
        have h : (graph G l).Adj (.inl a) (.inl b) := e
        exact h.reachable.trans ih
    exact reach p
  · exact (show (graph G l).Adj (.inl v) (.inr i) from trivial).reachable

def old (I : Finset V) : Finset (V ⊕ Fin l) := I.map Function.Embedding.inl
def unit (V : Type) (i : Fin l) : Finset (V ⊕ Fin l) := {.inr i}

@[simp] lemma mem_old (I : Finset V) (v : V) : Sum.inl v ∈ old l I ↔ v ∈ I := by
  simp [old]

@[simp] lemma notMem_old (I : Finset V) (i : Fin l) : Sum.inr i ∉ old l I := by
  simp [old]

lemma old_indep (I : Finset V) :
    (graph G l).IsIndepSet (old l I : Set _) ↔ G.IsIndepSet (I : Set _) := by
  constructor
  · intro h v hv w hw e
    exact h ((mem_old l _ _).mpr hv) ((mem_old l _ _).mpr hw) (fun he => e (Sum.inl.inj he))
  · rintro h (v|i) hv (w|j) hw e
    · exact h ((mem_old l _ _).mp hv) ((mem_old l _ _).mp hw) (fun he => e (congrArg Sum.inl he))
    · exact (notMem_old l _ _ hw).elim
    · exact (notMem_old l _ _ hv).elim
    · exact (notMem_old l _ _ hv).elim

def cls : Finset V ⊕ Fin l → Finset (V ⊕ Fin l)
  | .inl I => old l I
  | .inr i => unit l V i

lemma cls_injective : Function.Injective (cls (V := V) l) := by
  rintro (I|i) (J|j) e
  · congr 1; ext v; simpa [cls] using Finset.ext_iff.mp e (.inl v)
  · exfalso; simpa [cls,unit] using Finset.ext_iff.mp e (.inr j)
  · exfalso; simpa [cls,unit] using Finset.ext_iff.mp e (.inr i)
  · simpa [cls,unit] using e

lemma classes {J : Finset (V ⊕ Fin l)} (h : (graph G l).IsIndepSet (J : Set _)) :
    ∃ x, cls l x = J := by
  by_cases he : ∃ i, Sum.inr i ∈ J
  · obtain ⟨i,hi⟩ := he
    refine ⟨.inr i,?_⟩
    ext (v|j)
    · simp only [cls,unit,mem_singleton,reduceCtorEq,false_iff]
      exact fun hv => h hv hi (by simp) trivial
    · simp only [cls,unit,mem_singleton,Sum.inr.injEq]
      exact ⟨fun e => e ▸ hi,fun hj => by
        by_contra e
        exact h hj hi (fun he => e (Sum.inr.inj he)) e⟩
  · refine ⟨.inl (ColoringTransport.preSet Sum.inl J),?_⟩
    ext (v|i)
    · simp [cls]
    · simp [cls,not_exists.mp he i]

variable {R : Type} [AddCommMonoid R]

def up (w : Finset V → R) (a : R) : Finset (V ⊕ Fin l) → R :=
  Function.extend (cls l) (Sum.elim w (fun _ => a)) (fun _ => 0)

def down (w : Finset (V ⊕ Fin l) → R) : Finset V → R := fun I => w (old l I)

lemma up_cls (w : Finset V → R) (a : R) (x) : up l w a (cls l x) = Sum.elim w (fun _ => a) x :=
  (cls_injective l).extend_apply _ _ _

lemma up_indep {w : Finset V → R} (hw : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set _))
    (a : R) (J) (hJ : up l w a J ≠ 0) : (graph G l).IsIndepSet (J : Set _) := by
  by_cases he : ∃ x, cls l x = J
  · obtain ⟨I|i,rfl⟩ := he
    · rw [up_cls] at hJ; exact (old_indep G l I).mpr (hw _ hJ)
    · simp [cls,unit]
  exact (hJ (Function.extend_apply' _ _ _ he)).elim

lemma up_sum (w : Finset V → R) (a : R) (P : Finset (V ⊕ Fin l) → Prop) [DecidablePred P] :
    ∑ J ∈ univ.filter P, up l w a J =
      (∑ I ∈ univ.filter (fun I => P (old l I)), w I) +
      ∑ _i ∈ univ.filter (fun i => P (unit l V i)), a := by
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_subset (Finset.subset_univ (univ.image (cls (V := V) l))) ?_]
  · rw [Finset.sum_image (cls_injective l).injOn]
    simp only [up_cls]
    rw [Fintype.sum_sum_type]; rfl
  · intro J _ hJ
    have hn : ¬ ∃ x, cls l x = J := by simpa using hJ
    have he : up l w a J = 0 := Function.extend_apply' _ _ _ hn
    simp [he]

lemma up_total (w : Finset V → R) (a : R) :
    ∑ J, up l w a J = (∑ I, w I) + l • a := by
  simpa using up_sum l w a (fun _ => True)

lemma up_left (w : Finset V → R) (a : R) (v : V) :
    ∑ J ∈ univ.filter (fun J : Finset (V ⊕ Fin l) => .inl v ∈ J), up l w a J =
      ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I := by
  rw [up_sum]; simp [unit]

lemma up_right (w : Finset V → R) (a : R) (i : Fin l) :
    ∑ J ∈ univ.filter (fun J : Finset (V ⊕ Fin l) => .inr i ∈ J), up l w a J = a := by
  have he : (univ.filter fun j => i = j) = {i} := by ext j; simp [eq_comm]
  rw [up_sum]; simp [unit,he]

lemma up_pair (w : Finset V → R) (a : R) (v x : V) :
    ∑ J ∈ univ.filter (MeetsBoth {Sum.inl v} {Sum.inl x}), up l w a J =
      ∑ I ∈ univ.filter (MeetsBoth {v} {x}), w I := by
  rw [up_sum]; simp [MeetsBoth,Finset.Nonempty,unit,Finset.sum_filter]

lemma up_down (w : Finset (V ⊕ Fin l) → R)
    (hw : ∀ J, w J ≠ 0 → (graph G l).IsIndepSet (J : Set _))
    (a : R) (hc : ∀ i, ∑ J ∈ univ.filter (fun J : Finset (V ⊕ Fin l) => .inr i ∈ J), w J = a) :
    up l (down l w) a = w := by
  have unit_weight (i : Fin l) : a = w (unit l V i) := by
    rw [← hc i]
    refine Finset.sum_eq_single_of_mem _ (by simp [unit]) ?_
    intro J hJ hn
    by_contra hz
    have hi := (mem_filter.mp hJ).2
    obtain ⟨I|j,rfl⟩ := classes G l (hw J hz)
    · exact notMem_old l _ i hi
    · have he : i = j := by simpa [cls,unit] using hi
      exact hn (he ▸ rfl)
  funext J
  by_cases hJ : ∃ x, cls l x = J
  · obtain ⟨I|i,rfl⟩ := hJ <;> rw [up_cls]
    · rfl
    · exact unit_weight i
  · have hz : w J = 0 := by
      by_contra hn
      exact hJ (classes G l (hw _ hn))
    rw [hz]
    exact Function.extend_apply' _ _ _ hJ

def lift (f : FracColoring G) : FracColoring (graph G l) where
  w := up l f.w 1
  nonneg J := by
    by_cases hJ : ∃ x, cls l x = J
    · obtain ⟨I|i,rfl⟩ := hJ <;> rw [up_cls]
      · exact f.nonneg _
      · exact zero_le_one
    · apply le_of_eq; symm; exact Function.extend_apply' _ _ _ hJ
  indep J hJ := by
    by_contra he
    exact hJ (up_indep G l (w := f.w) (fun I hn => by
      by_contra h; exact hn (f.indep _ h)) _ J he)
  cover
    | .inl v => by rw [up_left]; exact f.cover v
    | .inr i => by rw [up_right]

def liftInt (f : IntColoring G b s) : IntColoring (graph G l) (b+l) s where
  w := up l f.w s
  indep := up_indep G l f.indep s
  total := by rw [up_total,f.total,add_mul]; simp
  cover
    | .inl v => by rw [up_left]; exact f.cover v
    | .inr i => by rw [up_right]

lemma coverage [Nonempty V] (h : Covered G b) (g : FracColoring (graph G l))
    (hg : g.weight = ↑(b+l : ℕ)) (i : Fin l) : cov g.w (.inr i) = 1 := by
  obtain ⟨K,hv,hc,ht⟩ := covered G l h (.inr i)
  exact cov_one_of_tight_clique g ht (hg.trans (congrArg Nat.cast hc.symm)) hv

lemma revert_real [Nonempty V] (h : Covered G b) (g : FracColoring (graph G l))
    (hg : g.weight = ↑(b+l : ℕ)) : up l (down l g.w) 1 = g.w :=
  up_down G l g.w (fun J hn => by by_contra he; exact hn (g.indep _ he)) 1 (coverage G l h g hg)

lemma revert_int [Nonempty V] (h : Covered G b) (hs : 1 ≤ s) (g : IntColoring (graph G l) (b+l) s) :
    up l (down l g.w) s = g.w := by
  apply up_down G l g.w g.indep s
  intro i
  have he := coverage G l h _ (IntColoring.toFrac_weight hs g) i
  have hpos : (0 : ℝ) < s := by exact_mod_cast hs
  unfold cov IntColoring.toFrac at he
  rw [← Finset.sum_div, div_eq_iff hpos.ne',one_mul] at he
  exact_mod_cast he

variable [Nonempty V] (h : Covered G b)

def project (h : Covered G b) (g : FracColoring (graph G l)) (hg : g.weight = ↑(b+l : ℕ)) :
    FracColoring G where
  w := down l g.w
  nonneg I := g.nonneg _
  indep I hI := g.indep _ (fun he => hI ((old_indep G l _).mp he))
  cover v := by
    rw [← up_left l _ 1,revert_real G l h g hg]
    exact g.cover _

def projectInt (h : Covered G b) (hs : 1 ≤ s) (g : IntColoring (graph G l) (b+l) s) :
    IntColoring G b s where
  w := down l g.w
  indep I he := (old_indep G l I).mp (g.indep _ he)
  total := by
    have he := up_total l (down l g.w) s
    rw [revert_int G l h hs g,g.total,add_mul,smul_eq_mul] at he
    omega
  cover v := by
    rw [← up_left l _ s,revert_int G l h hs g]
    exact g.cover _

include h in
theorem transfers : Transfers G b (graph G l) (b+l) Sum.inl where
  realUp f hf := by
    refine ⟨lift G l f,?_,fun v w => up_pair l f.w _ v w⟩
    change (∑ J, up l f.w 1 J) = _
    rw [up_total,← FracColoring.weight,hf]; simp
  realDown g hg := by
    refine ⟨project G l h g hg,?_,fun v w => ?_⟩
    · have he := up_total l (down l g.w) 1
      rw [revert_real G l h g hg,← FracColoring.weight,hg] at he
      simp at he
      change (∑ I, down l g.w I) = _
      exact he.symm
    · exact (up_pair l (down l g.w) 1 v w).symm.trans
        (by rw [revert_real G l h g hg]; rfl)
  intUp s _ f := ⟨liftInt G l f,fun v w => up_pair l f.w _ v w⟩
  intDown s hs g :=
    ⟨projectInt G l h hs g,fun v w => (up_pair l (down l g.w) s v w).symm.trans
      (by rw [revert_int G l h hs g]; rfl)⟩

end
end FracDenom.Cone
