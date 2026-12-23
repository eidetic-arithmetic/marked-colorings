/-
An s-fold coloring assigns exactly s symbols to each vertex. The palette may
contain unused symbols. A triangular mark has no excess coverage at 3s symbols,
so trimming the multiset representation preserves all such marked counts.
-/
import FracDenom.TrialLists

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V Ω I : Type} {G : SimpleGraph V} {s n : ℕ}

/-- The vertex representation of a uniform fold. -/
structure Fold (G : SimpleGraph V) (Ω : Type) (s : ℕ) where
  colors : V → Finset Ω
  size : ∀ v, (colors v).card = s
  separate : ∀ ⦃v w⦄, G.Adj v w → Disjoint (colors v) (colors w)

def TriangleAt (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u w, G.Adj v u ∧ G.Adj v w ∧ G.Adj u w

namespace Fold

def pull {W : Type} {H : SimpleGraph W} (f : Fold G Ω s) (r : W → V)
    (hr : ∀ ⦃u v⦄, H.Adj u v → G.Adj (r u) (r v)) : Fold H Ω s where
  colors v := f.colors (r v)
  size _ := f.size _
  separate _ _ h := f.separate (hr h)

variable [Fintype Ω] [DecidableEq Ω]

def joint (f : Fold G Ω s) (a b : V) := (f.colors a ∩ f.colors b).card

lemma joint_le (f : Fold G Ω s) (a b : V) : f.joint a b ≤ s :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (f.size _)

/-- Trimming preserves every vertex already at the requested coverage. -/
theorem trim (C : V → Finset Ω) (h : ∀ v, s ≤ (C v).card)
    (hd : ∀ ⦃v w⦄, G.Adj v w → Disjoint (C v) (C w)) :
    ∃ f : Fold G Ω s, ∀ v, (C v).card = s → f.colors v = C v := by
  choose D hD hc using fun v => Finset.exists_subset_card_eq (h v)
  refine ⟨⟨D,hc,fun v w e => (hd e).mono (hD v) (hD w)⟩,fun v hv => ?_⟩
  exact Finset.eq_of_subset_of_card_le (hD v) (le_of_eq (hv.trans (hc v).symm))

theorem triangle_le {v : V} (ht : TriangleAt G v) (C : V → Finset Ω)
    (hd : ∀ ⦃v w⦄, G.Adj v w → Disjoint (C v) (C w))
    (h : ∀ w, s ≤ (C w).card) :
    (C v).card + 2 * s ≤ Fintype.card Ω := by
  obtain ⟨u,w,h1,h2,h3⟩ := ht
  have hr := Finset.card_le_univ ((C v ∪ C u) ∪ C w)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd h2,hd h3⟩),
    Finset.card_union_of_disjoint (hd h1)] at hr
  have := h u
  have := h w
  omega

theorem lower (f : Fold G Ω s) {v : V} (ht : TriangleAt G v) :
    3 * s ≤ Fintype.card Ω := by
  have hl := triangle_le ht f.colors f.separate (fun w => (f.size w).ge)
  rw [f.size] at hl
  omega

variable [Fintype V] [DecidableEq V]

def cls (f : Fold G Ω s) (o : Ω) : Finset V := univ.filter fun v => o ∈ f.colors v

@[simp] lemma mem_cls (f : Fold G Ω s) (o : Ω) (v : V) :
    v ∈ f.cls o ↔ o ∈ f.colors v := by simp [cls]

lemma indep (f : Fold G Ω s) (o : Ω) : G.IsIndepSet (f.cls o : Set V) := by
  intro v hv w hw _ e
  exact Finset.disjoint_left.1 (f.separate e) ((mem_cls f o v).mp hv) ((mem_cls f o w).mp hw)

def mult (f : Fold G Ω s) (J : Finset V) := (univ.filter fun o => f.cls o = J).card

lemma sum_mult (f : Fold G Ω s) (P : Finset V → Prop) [DecidablePred P] :
    ∑ J ∈ univ.filter P, f.mult J = (univ.filter fun o => P (f.cls o)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f.cls) (t := univ.filter P)]
  · refine Finset.sum_congr rfl fun J hJ => ?_
    unfold mult
    congr 1; ext o
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hJ ⊢
    constructor
    · rintro rfl; exact ⟨hJ,rfl⟩
    · exact fun h => h.2
  · intro o ho; simpa using ho

def toInt (f : Fold G Ω s) {b : ℕ} (hn : Fintype.card Ω = b * s) :
    IntColoring G b s where
  w := f.mult
  indep J h := by
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    rw [← (Finset.mem_filter.1 ho).2]
    exact f.indep o
  total := by
    have h := f.sum_mult (fun _ => True)
    simpa only [Finset.filter_true,Finset.card_univ,hn] using h
  cover v := by
    rw [f.sum_mult (fun J => v ∈ J)]
    simpa using (f.size v).ge

lemma toInt_event (f : Fold G Ω s) {b : ℕ} (hn : Fintype.card Ω = b * s) (x y : V) :
    intEvent (f.toInt hn).w {x} {y} = f.joint x y := by
  unfold intEvent toInt
  rw [f.sum_mult (MeetsBoth {x} {y})]
  unfold joint
  congr 1; ext o
  simp [MeetsBoth, Finset.Nonempty]

end Fold

/-- A palette of size n realizes the entire vector z at fold s. -/
def Occurs (G : SimpleGraph V) (a : V) (b : I → V) (s n : ℕ) (z : I → ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (f : Fold G Ω s),
    Fintype.card Ω = n ∧ ∀ i, f.joint a (b i) = z i

namespace Occurs
variable {a : V} {b : I → V} {z : I → ℕ}

lemma lower (h : Occurs G a b s n z) (ht : TriangleAt G a) : 3 * s ≤ n := by
  obtain ⟨Ω,_,_,f,rfl,-⟩ := h
  exact f.lower ht

lemma pull {W : Type} {H : SimpleGraph W} (r : W → V)
    (hr : ∀ ⦃u v⦄, H.Adj u v → G.Adj (r u) (r v)) (a' : W) (b' : I → W)
    (h : Occurs G (r a') (fun i => r (b' i)) s n z) : Occurs H a' b' s n z := by
  obtain ⟨Ω,j,k,f,hn,hf⟩ := h
  exact ⟨Ω,j,k,f.pull r hr,hn,hf⟩

variable [Fintype V] [DecidableEq V]

theorem toInt (h : Occurs G a b s (3*s) z) :
    ∃ l : IntColoring G 3 s, ∀ i, intEvent l.w {a} {b i} = z i := by
  obtain ⟨Ω,_,_,f,hn,hf⟩ := h
  exact ⟨f.toInt hn,fun i => (f.toInt_event hn _ _).trans (hf i)⟩

theorem ofInt (ha : TriangleAt G a) (hb : ∀ i, TriangleAt G (b i))
    (l : IntColoring G 3 s) (hl : ∀ i, intEvent l.w {a} {b i} = z i) :
    Occurs G a b s (3*s) z := by
  obtain ⟨g,hg,hP⟩ := list_of_counts l.w l.total
  let C : V → Finset (Fin (3*s)) := fun v => univ.filter fun k => v ∈ g k
  have hd : ∀ ⦃v w⦄, G.Adj v w → Disjoint (C v) (C w) := by
    intro v w e; rw [Finset.disjoint_left]
    intro k hv hw
    exact l.indep _ (hg k) (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2 e.ne e
  have hcov (v : V) : s ≤ (C v).card := by
    unfold C; rw [hP (fun J => v ∈ J)]
    exact l.cover v
  obtain ⟨f,hf⟩ := Fold.trim C hcov hd
  have he (v) (ht : TriangleAt G v) : f.colors v = C v := by
    have hu := Fold.triangle_le ht C hd hcov
    rw [Fintype.card_fin] at hu
    exact hf v (by have := hcov v; omega)
  refine ⟨Fin (3*s),inferInstance,inferInstance,f,Fintype.card_fin _,fun i => ?_⟩
  rw [Fold.joint, he _ ha, he _ (hb i), ← hl, intEvent, ← hP]
  congr 1; ext k
  simp [C,MeetsBoth,Finset.Nonempty]

end Occurs
end FracDenom
