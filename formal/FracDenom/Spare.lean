/-
A one-sided perturbation of the trial counts. Every possible shortfall lies in
one independent set, even if all equality classes need correction at once.
-/
import FracDenom.Pattern
import FracDenom.DirectDegree

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E) {s : ℕ}

def loss (a : Bool) : Fin 3 := if a then 2 else 1
def gain (a : Bool) := loss (!a)
lemma gain_ne (a : Bool) : gain a ≠ loss a := by cases a <;> decide

/-- The only two entries of a wire that can need an extra symbol. -/
def deficit (δ : W → ℕ) : V W C → ℕ
  | (.inr (.inl (.inl w, a)), i) => if i = loss a then δ w else 0
  | _ => 0

lemma deficit_form {δ : W → ℕ} {v : V W C} (h : 0 < deficit δ v) :
    ∃ w a, v = (row (Sum.inl w) a, loss a) := by
  rcases v with ⟨_ | ⟨w | e, a⟩ | c,i⟩
  · exact (Nat.lt_irrefl _ h).elim
  · by_cases hi : i = loss a
    · exact ⟨w,a,by rw [hi]⟩
    · simp [deficit,hi] at h
  · exact e.elim
  · exact (Nat.lt_irrefl _ h).elim

lemma no_conflict (x y : W) (a b : Bool) :
    ¬ (system Y).conflict (row (Sum.inl x) a,loss a) (row (Sum.inl y) b,loss b) := by
  intro hc
  rcases hc with (⟨z,c,q,h,-⟩ | ⟨z,r,h,h'⟩ | ⟨c,i,j,_,h,-⟩ | ⟨c,i,h,-⟩ | ⟨e,_⟩ | ⟨e,_⟩)
    | ⟨w,d,h,h'⟩
  · cases h
  · simp only [row, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h h'
    obtain ⟨⟨_,rfl⟩,rfl⟩ := h
    obtain ⟨⟨_,rfl⟩,h⟩ := h'
    exact (by decide : loss true ≠ loss false) h
  · exact (by decide : ∀ a, loss a ≠ 0) a (congrArg Prod.snd h)
  · cases h
  · exact e.elim
  · exact e.elim
  · cases a <;> cases b <;> cases d <;> simp [row,loss] at h h'

/-- All deficient entries together form one independent set. -/
lemma deficit_indep (δ : W → ℕ) : (graph Y).IsIndepSet {v | 0 < deficit δ v} := by
  intro u hu v hv hne h
  obtain ⟨x,a,rfl⟩ := deficit_form hu
  obtain ⟨y,b,rfl⟩ := deficit_form hv
  have ht : (row (.inl x) a : T W C) ≠ row (.inl y) b := by
    intro he
    simp only [row,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact hne rfl
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨_,(h|h)|(h|h)⟩
  · exact ht h
  · exact no_conflict Y x y a b h
  · exact ht h.symm
  · exact no_conflict Y y x b a h

def middleAt (q : W → ℕ) (k : Fin s) (w : W) := decide (k.val < q w)

noncomputable def symbol (σ : Fin s → W → Bool) (q : W → ℕ) (k : Fin s × Fin 3) :=
  orient Y (σ k.1) (middleAt q k.1) k.2

noncomputable def old (σ : Fin s → W → Bool) (q : W → ℕ) (v : V W C) :=
  univ.filter fun k => symbol Y σ q k v.1 = v.2

/-- Each change of the middle bit moves one copy from loss to gain. -/
private lemma one_row : ∀ (x y a : Bool) (i : Fin 3),
    (if Sectors.val 0 x a = i then 1 else 0 : ℕ) + (if Sectors.val 1 y a = i then 1 else 0)
      + (if Sectors.val 2 x a = i then 1 else 0)
      + (if i = gain a then 1 else 0) * (if x = true then 1 else 0)
      + (if i = loss a then 1 else 0) * (if y = true then 1 else 0)
    = 1 + (if i = gain a then 1 else 0) * (if y = true then 1 else 0)
      + (if i = loss a then 1 else 0) * (if x = true then 1 else 0) := by decide

variable (σ : Fin s → W → Bool) (q : W → ℕ)

lemma old_row (hq : ∀ w, q (rep Y w) = q w) (hb : ∀ w, q w ≤ s)
    (w : W) (a : Bool) (i : Fin 3) :
    (old Y σ q (row (Sum.inl w) a,i)).card
      + (if i = gain a then 1 else 0) * freq σ w + (if i = loss a then 1 else 0) * q w
    = s + (if i = gain a then 1 else 0) * q w + (if i = loss a then 1 else 0) * freq σ w := by
  have h := Finset.sum_congr (rfl : (univ : Finset (Fin s)) = univ)
    (fun k _ => one_row (σ k w) (middleAt q k (rep Y w)) a i)
  have he : ∑ k : Fin s, (if middleAt q k (rep Y w) = true then 1 else 0 : ℕ) = q w := by
    simpa [middleAt,hq] using SectorProg.card_initial (hb w)
  have hx : ∑ k, (if σ k w = true then 1 else 0 : ℕ) = freq σ w := by simp [freq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  simp only [← Finset.mul_sum,he,hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at h
  unfold old
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,Finset.sum_add_distrib]
  exact h

lemma old_anchor (i : Fin 3) : (old Y σ q (anchor,i)).card = s := by
  unfold old
  rw [Finset.card_filter, Fintype.sum_prod_type]
  fin_cases i <;> simp [Fin.sum_univ_three,symbol,orient]

lemma old_sel (c : C) (i : Fin 3) : (old Y σ q (sel c,i)).card = s := by
  unfold old
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hr : ∀ x : Fin 3, ∑ j : Fin 3, (if x + j = i then 1 else 0 : ℕ) = 1 := by
    intro x; fin_cases x <;> fin_cases i <;> decide
  exact (Finset.sum_congr (rfl : (univ : Finset (Fin s)) = univ)
    (fun k _ => hr (idx Y (σ k) c))).trans (by simp)

noncomputable def augmented (d : ℕ) (v : V W C) :=
  (old Y σ q v).disjSum (univ.filter fun j : Fin d =>
    j.val < deficit (fun w => q w - freq σ w) v)

lemma augmented_sep (d : ℕ) (hok : ∀ k, Y.Ok (σ k)) {u v : V W C}
    (h : (graph Y).Adj u v) :
    Disjoint (augmented Y σ q d u) (augmented Y σ q d v) := by
  rw [Finset.disjoint_left]
  rintro (k | j) hu hv
  · simp only [augmented,Finset.inl_mem_disjSum,old,Finset.mem_filter,
      Finset.mem_univ,true_and] at hu hv
    have hi := (system Y).selSet_indep
      (orient_consistent Y (hok k.1) (middleAt q k.1) k.2)
    exact hi (TableSystem.mem_selSet.mpr hu) (TableSystem.mem_selSet.mpr hv) h.ne h
  · simp only [augmented,Finset.inr_mem_disjSum,Finset.mem_filter,
      Finset.mem_univ,true_and] at hu hv
    exact deficit_indep Y (fun w => q w - freq σ w)
      (Nat.zero_lt_of_lt hu) (Nat.zero_lt_of_lt hv) h.ne h

lemma augmented_card (d : ℕ) (hgap : ∀ w, q w ≤ freq σ w + d) (v : V W C) :
    (augmented Y σ q d v).card = (old Y σ q v).card + deficit (fun w => q w - freq σ w) v := by
  rw [augmented,Finset.card_disjSum]
  congr 1
  apply SectorProg.card_initial
  rcases v with ⟨_ | ⟨w | e,a⟩ | c,i⟩
  · exact Nat.zero_le _
  · simp only [deficit]
    have := hgap w
    split <;> omega
  · exact e.elim
  · exact Nat.zero_le _

lemma augmented_row (w : W) (a : Bool) (i : Fin 3) (d : ℕ)
    (hrep : ∀ w, q (rep Y w) = q w) (hb : ∀ w, q w ≤ s)
    (hlo : ∀ w, freq σ w ≤ q w) (hhi : ∀ w, q w ≤ freq σ w + d) :
    (augmented Y σ q d (row (Sum.inl w) a,i)).card =
      s + if i = gain a then q w - freq σ w else 0 := by
  rw [augmented_card Y σ q d hhi]
  have hr := old_row Y σ q hrep hb w a i
  have hl := hlo w
  by_cases hg : i = gain a
  · simp only [deficit,hg,gain_ne,↓reduceIte,zero_mul,one_mul] at hr ⊢
    omega
  · by_cases h : i = loss a <;>
      simp only [deficit,hg,h,(gain_ne a).symm,↓reduceIte,zero_mul,one_mul] at hr ⊢ <;> omega

lemma augmented_joint (w : W) (d : ℕ) :
    (augmented Y σ q d alpha ∩ augmented Y σ q d (beta w)).card = freq σ w := by
  let A := univ.filter fun k : Fin s × Fin 3 => k.2 = 0 ∧ σ k.1 w = true
  have he : augmented Y σ q d alpha ∩ augmented Y σ q d (beta w) =
      A.disjSum (∅ : Finset (Fin d)) := by
    ext k
    rcases k with ⟨k,r⟩ | j
    · simp only [Finset.mem_inter,augmented,Finset.inl_mem_disjSum,old,
        Finset.mem_filter,Finset.mem_univ,true_and,A]
      change (r = 0 ∧ Sectors.val r (readBit Y (σ k) (middleAt q k) r w) false = 1) ↔ _
      by_cases hr : r = 0
      · subst r; cases h : σ k w <;> simp [readBit,Sectors.val,h]
      · simp [hr]
    · simp [augmented,alpha,deficit]
  rw [he,Finset.card_disjSum,Finset.card_empty,add_zero]
  unfold A freq
  rw [Finset.card_filter,Fintype.sum_prod_type,Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases h : σ k w <;> simp [h]

/-- Simultaneous repair with d spare symbols. Only the pointwise triples
are required of the given trials. Each equality class has a common target
count lying between every observed count and that count plus d. -/
theorem repair_word_core (d : ℕ) (hok : ∀ k, Y.Ok (σ k))
    (he : ∀ e, q (Y.eqn e).1 = q (Y.eqn e).2)
    (hb : ∀ w, q w ≤ s) (hlo : ∀ w, freq σ w ≤ q w) (hhi : ∀ w, q w ≤ freq σ w + d) :
    WordOccurs (graph Y) alpha beta σ (3*s+d) := by
  have hrep := rep_value Y q he
  have hrow := fun w a i => augmented_row Y σ q w a i d hrep hb hlo hhi
  have hA (i : Fin 3) : (augmented Y σ q d (anchor,i)).card = s := by
    rw [augmented_card Y σ q d hhi,old_anchor]; rfl
  have hcov (v : V W C) : s ≤ (augmented Y σ q d v).card := by
    rcases v with ⟨_ | ⟨w | e,a⟩ | c,i⟩
    · exact (hA i).ge
    · rw [hrow w a i]; exact Nat.le_add_right _ _
    · exact e.elim
    · rw [augmented_card Y σ q d hhi,old_sel Y σ q c i]; exact le_rfl
  obtain ⟨f,hf⟩ := Fold.trim _ hcov (fun _ _ h => augmented_sep Y σ q d hok h)
  refine ⟨_,inferInstance,inferInstance,f,by simp [mul_comm],
    fun j => Sum.inl (j,0),fun i j h => congrArg Prod.fst (Sum.inl.inj h),?_,?_⟩
  · intro j
    rw [hf _ (hA 0)]
    exact Finset.inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  · intro j w
    rw [hf _ (show (augmented Y σ q d (beta w)).card = s by
      rw [beta,hrow]; simp [gain,loss])]
    simp only [augmented,Finset.inl_mem_disjSum,old,mem_filter,mem_univ,true_and]
    change Sectors.val 0 (σ j w) false = 1 ↔ σ j w = true
    cases σ j w <;> decide

theorem repair_word (d : ℕ) (hok : ∀ k, Y.Ok (σ k))
    (he : ∀ e, q (Y.eqn e).1 = q (Y.eqn e).2)
    (hb : ∀ w, q w ≤ s) (hlo : ∀ w, freq σ w ≤ q w) (hhi : ∀ w, q w ≤ freq σ w + d) :
    WordOccurs (graph4 Y) (a4 Y) (b4 Y) σ (3*s+d) :=
  WordOccurs.pull (PortChain.read (graph Y) Sectors.tri)
    (fun _ _ h => PortChain.read_adj _ Sectors.tri Sectors.tri_zero (tri_adj Y) h)
    (a4 Y) (b4 Y) (repair_word_core Y σ q d hok he hb hlo hhi)

theorem repair_core (d : ℕ) (hok : ∀ k, Y.Ok (σ k))
    (he : ∀ e, q (Y.eqn e).1 = q (Y.eqn e).2)
    (hb : ∀ w, q w ≤ s) (hlo : ∀ w, freq σ w ≤ q w) (hhi : ∀ w, q w ≤ freq σ w + d) :
    Occurs (graph Y) alpha beta s (3*s+d) (freq σ) :=
  (repair_word_core Y σ q d hok he hb hlo hhi).occurs

theorem repair (d : ℕ) (hok : ∀ k, Y.Ok (σ k))
    (he : ∀ e, q (Y.eqn e).1 = q (Y.eqn e).2)
    (hb : ∀ w, q w ≤ s) (hlo : ∀ w, freq σ w ≤ q w) (hhi : ∀ w, q w ≤ freq σ w + d) :
    Occurs (graph4 Y) (a4 Y) (b4 Y) s (3*s+d) (freq σ) :=
  (repair_word Y σ q d hok he hb hlo hhi).occurs

end FracDenom.Direct
