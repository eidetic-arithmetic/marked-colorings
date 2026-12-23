/-
One formula for every fold and every pair of named lists.
Both graphs have the same positive tight orders, even for
exception sets for which a loss of tight orders is impossible.
-/
import FracDenom.SwingRepeat

open SimpleGraph Finset
namespace FracDenom.Swing

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p b s : ℕ} {E : Set ℕ} {x y : V}

theorem value (G : SimpleGraph V) (hp : 0 < p)
    (hl : ∀ s, b*s ≤ foldPrice G s) (he : foldPrice G p = b*p) :
    fracChromaticNumber G = b := by
  apply le_antisymm
  · have h := foldPrice.lower G p
    rw [he,Nat.cast_mul] at h
    exact le_of_mul_le_mul_right h (by positivity : (0:ℝ) < p)
  obtain ⟨t,ht,hu,_⟩ := small_tight_fold G
  have hj : (b : ℝ)*t ≤ foldPrice G t := by exact_mod_cast hl t
  rw [foldPrice.tight_iff.mp hu] at hj
  exact le_of_mul_le_mul_right hj (by positivity : (0:ℝ) < t)

structure Model (p : ℕ) (E : Set ℕ) (G : SimpleGraph V) (x y : V) : Prop where
  pattern : Pattern p E
  connected : G.Connected
  distinct : x ≠ y
  costs : Law G x y (bill p E)

def Single (E : Set ℕ) :=
  ∃ p, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), Model p E G x y

omit [Fintype V] [DecidableEq V] in
theorem Model.missing (h : Model p E G x y) : ¬ G.Adj x y := h.costs.missing

omit [Fintype V] [DecidableEq V] in
theorem Model.named (h : Model p E G x y) [Fintype Ω] [DecidableEq Ω]
    {A B : Finset Ω} (ha : A.card = s) (hb : B.card = s) :
    PairSets G x y s A B ↔ base p s ≤ Fintype.card Ω ∧
        (Fintype.card Ω = base p s → Disjoint A B → s ∉ E) := by
  rw [h.costs.named ha hb]
  rw [disjoint_iff_inter_eq_empty,← Finset.card_eq_zero]
  unfold bill
  split <;> grind

omit [DecidableEq V] in
theorem Model.price (h : Model p E G x y) (s : ℕ) :
    foldPrice G s = base p s := by
  have ht : bill p E s s = base p s := by
    have hz : ¬(s = 0 ∧ s ∈ E) := fun h' => h.pattern.skip (by rw [h'.1]; exact dvd_zero _) h'.2
    simp [bill,hz]
  exact (h.costs.minimum s (fun z _ => by rw [ht]; unfold bill; omega)).trans ht

omit [DecidableEq V] in
theorem Model.edit (h : Model p E G x y) (s : ℕ) [Decidable (s ∈ E)] :
    foldPrice (G ⊔ edge x y) s = base p s + if s ∈ E then 1 else 0 := by
  rw [h.costs.edge h.distinct]
  simp [bill]

omit [DecidableEq V] in
theorem Model.charge_iff (h : Model p E G x y) (s : ℕ) :
    s ∈ E ↔ foldPrice G s < foldPrice (G ⊔ edge x y) s := by
  classical
  rw [h.price,h.edit]
  split <;> simp_all

theorem Model.values (h : Model p E G x y) :
    fracChromaticNumber G = ((8*p+6 : ℕ) : ℝ) ∧
    fracChromaticNumber (G ⊔ edge x y) = ((8*p+6 : ℕ) : ℝ) := by
  classical
  refine ⟨value G h.pattern.pos (fun s => by rw [h.price]; exact base_le ..)
    (by rw [h.price,base_eq _ _ (dvd_refl _)]),value _ h.pattern.pos ?_ ?_⟩
  · intro s
    rw [h.edit]
    exact (base_le ..).trans (Nat.le_add_right ..)
  rw [h.edit,base_eq _ _ (dvd_refl _),ite_eq_right (h.pattern.skip (dvd_refl p)),add_zero]

theorem Model.tight (h : Model p E G x y) (s : ℕ) :
    (TightFold G s ↔ p ∣ s) ∧ (TightFold (G ⊔ edge x y) s ↔ p ∣ s) := by
  classical
  rw [foldPrice.tight_iff,foldPrice.tight_iff,h.price,h.edit,h.values.1,h.values.2,
    ← Nat.cast_mul,Nat.cast_inj,Nat.cast_inj]
  by_cases hd : p ∣ s
  · simp [hd,base_eq p s hd,h.pattern.skip hd]
  have := base_strict p s hd h.pattern.pos
  omega

theorem Pattern.model (h : Pattern p E) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), Model p E G x y := by
  obtain ⟨V,i,G,x,y,hc,hd,hl⟩ := h.cost
  exact ⟨_,i,_,_,_,h,hc,hd,hl⟩

theorem Regular.single (h : Regular E) : Single E := by
  obtain ⟨p,hp⟩ := h.pattern
  exact ⟨p,hp.model⟩

end FracDenom.Swing
