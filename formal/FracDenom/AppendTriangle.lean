/-
Enlarge a connected trial graph by any number of vertices other than
one. An end of degree two supports either a triangle or a diamond. Both
graphs retract to an old triangle, preserving every fold on the old vertices.
-/
import FracDenom.FoldBound

open SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V W Y : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Y}

structure Retracts (G : SimpleGraph V) (H : SimpleGraph W) : Prop where
  maps : ∃ (i : G →g H) (r : H →g G), Function.LeftInverse r i

lemma Retracts.refl (G : SimpleGraph V) : Retracts G G :=
  ⟨Hom.id,Hom.id,fun _ => rfl⟩

lemma Retracts.trans (h : Retracts G H) (h' : Retracts H K) : Retracts G K := by
  obtain ⟨i,r,he⟩ := h.maps
  obtain ⟨j,s,hf⟩ := h'.maps
  exact ⟨j.comp i,r.comp s,fun v => (congrArg r (hf (i v))).trans (he v)⟩

lemma hasFold_pull (i : G →g H) {s n : ℕ} (h : HasFold H s n) : HasFold G s n := by
  obtain ⟨Ω,j,hΩ,⟨f⟩⟩ := h
  exact ⟨Ω,j,hΩ,⟨f.pull i (fun _ _ e => i.map_adj e)⟩⟩

lemma Retracts.fold (h : Retracts G H) (s n : ℕ) : HasFold H s n ↔ HasFold G s n := by
  obtain ⟨i,r,-⟩ := h.maps
  exact ⟨hasFold_pull i,hasFold_pull r⟩

lemma chi_hom [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (i : G →g H) :
    fracChromaticNumber G ≤ fracChromaticNumber H := by
  obtain ⟨q,hq,⟨n,hn,he⟩,-⟩ := small_tight_fold H
  exact ((hasFold_pull i hn).ratio hq).trans_eq ((div_eq_iff (by positivity)).mpr he)

lemma Retracts.chi [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (h : Retracts G H) : fracChromaticNumber H = fracChromaticNumber G := by
  obtain ⟨i,r,-⟩ := h.maps
  exact le_antisymm (chi_hom r) (chi_hom i)

namespace Append
variable (G) (a : V) (m : ℕ)

abbrev Side (V : Type) (m : ℕ) := V ⊕ Fin m
abbrev Vert (V : Type) (m : ℕ) := Side V m ⊕ Bool

def contact : Side V m → Prop
  | .inl v => v = a
  | .inr _ => True

def old : Side V m → Side V m → Prop
  | .inl u, .inl v => G.Adj u v
  | _, _ => False

def graph : SimpleGraph (Vert V m) where
  Adj x y := match x, y with
    | .inl u, .inl v => old G m u v
    | .inl u, .inr _ => contact a m u
    | .inr _, .inl v => contact a m v
    | .inr p, .inr q => p ≠ q
  symm := ⟨by
    rintro ((u|i)|p) ((v|j)|q) h
    · exact (show G.Adj u v from h).symm
    all_goals first | exact h | exact Ne.symm h⟩
  loopless := ⟨by
    rintro ((v|i)|p) h
    · exact G.loopless.irrefl v h
    · exact h
    · exact h rfl⟩

def ins : G →g graph G a m where
  toFun v := .inl (.inl v)
  map_rel' := fun h => h

def back (v w : V) : Vert V m → V
  | .inl (.inl u) => u
  | .inl (.inr _) => a
  | .inr false => v
  | .inr true => w

lemma retracts (ht : TriangleAt G a) : Retracts G (graph G a m) := by
  obtain ⟨v,w,hv,hw,e⟩ := ht
  refine ⟨ins G a m,⟨back a m v w,?_⟩,fun _ => rfl⟩
  rintro ((x|i)|(_|_)) ((y|j)|(_|_)) h
  all_goals simp only [graph,old,contact,back] at h ⊢
  all_goals subst_vars
  all_goals first | contradiction | assumption | exact hv.symm | exact hw.symm | exact e.symm

lemma triangles (ht : ∀ v, TriangleAt G v) : ∀ x, TriangleAt (graph G a m) x := by
  let x : Vert V m := .inr false
  let y : Vert V m := .inr true
  have hxy : (graph G a m).Adj x y := Bool.false_ne_true
  have hax : (graph G a m).Adj (ins G a m a) x := rfl
  have hay : (graph G a m).Adj (ins G a m a) y := rfl
  rintro ((v|i)|(_|_))
  · obtain ⟨u,w,h₁,h₂,h₃⟩ := ht v
    exact ⟨ins G a m u,ins G a m w,h₁,h₂,h₃⟩
  · exact ⟨x,y,trivial,trivial,hxy⟩
  · exact ⟨_,_,hax.symm,hxy,hay⟩
  · exact ⟨_,_,hay.symm,hxy.symm,hax⟩

lemma connected (hc : G.Connected) : (graph G a m).Connected := by
  rw [connected_iff_exists_forall_reachable]
  have ha (p : Bool) : (graph G a m).Adj (ins G a m a) (.inr p) := rfl
  refine ⟨ins G a m a,?_⟩
  rintro ((v|i)|p)
  · exact (hc a v).map (ins G a m)
  · exact (ha false).reachable.trans (Adj.reachable (show (graph G a m).Adj
      (.inr false) (.inl (.inr i)) from trivial))
  · exact (ha p).reachable

open Finset
variable [Fintype V] [DecidableEq V]

lemma deg_old (hd : DegLE G 4) (ha : (G.neighborSet a).ncard ≤ 2) (x : V) :
    ((graph G a m).neighborSet (ins G a m x)).ncard ≤ 4 := by
  let S := ins G a m '' (G.neighborSet x)
  have hs : S.ncard ≤ (G.neighborSet x).ncard := Set.ncard_image_le (Set.toFinite _)
  by_cases h : x = a
  · have hsub : (graph G a m).neighborSet (ins G a m x) ⊆
        insert (.inr true) (insert (.inr false) S) := by
      rintro ((v|i)|(_|_)) hv
      · exact Or.inr (Or.inr ⟨v,hv,rfl⟩)
      · exact False.elim hv
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    apply (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    have h1 := Set.ncard_insert_le (Sum.inr false) S
    have h2 := Set.ncard_insert_le (Sum.inr true) (insert (Sum.inr false) S)
    rw [← h] at ha
    omega
  · have hsub : (graph G a m).neighborSet (ins G a m x) ⊆ S := by
      rintro ((v|i)|p) hv
      · exact ⟨v,hv,rfl⟩
      · exact False.elim hv
      · exact False.elim (h hv)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hs.trans (hd _))

lemma deg_tip (i : Fin m) :
    ((graph G a m).neighborSet (.inl (.inr i))).ncard ≤ 2 := by
  apply (ncard_le_finset (S := {.inr false,.inr true}) ?_).trans (by simp)
  rintro ((x|j)|(_|_)) h
  all_goals first | exact False.elim h | simp

lemma degree (hm : m ≤ 1) (hd : DegLE G 4) (ha : (G.neighborSet a).ncard ≤ 2) :
    DegLE (graph G a m) 4 := by
  rintro ((x|i)|p)
  · exact deg_old G a m hd ha x
  · exact (deg_tip G a m i).trans (by decide)
  let b : Fin m → Vert V m := fun i => .inl (.inr i)
  let T := univ.image b
  have ht : T.card ≤ m := card_image_le.trans (by simp)
  let S := insert (ins G a m a) (insert (.inr false) (insert (.inr true) T))
  have hs : S.card ≤ 4 := by
    have h₁ := card_insert_le (Sum.inr true) T
    have h₂ := card_insert_le (Sum.inr false) (insert (Sum.inr true) T)
    have h₃ := card_insert_le (ins G a m a) (insert (.inr false) (insert (.inr true) T))
    unfold S; omega
  refine (ncard_le_finset ?_).trans hs
  rintro ((x|j)|(_|_)) h
  · change x = a at h
    subst x; exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem b (mem_univ j))))
  · exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))

lemma tip : ∃ v, ((graph G a m).neighborSet v).ncard ≤ 2 := by
  cases m with
  | succ m => exact ⟨_,deg_tip G a _ ⟨0,Nat.succ_pos m⟩⟩
  | zero =>
    refine ⟨.inr false,(ncard_le_finset (S := {ins G a 0 a,.inr true}) ?_).trans ?_⟩
    · rintro ((x|i)|(_|_)) hx
      · change x = a at hx
        subst x; exact mem_insert_self _ _
      · exact Fin.elim0 i
      · exact False.elim (hx rfl)
      · exact mem_insert_of_mem (mem_singleton_self _)
    · exact (card_insert_le _ _).trans (by simp)

end Append

structure Extensible (G : SimpleGraph V) : Prop where
  connected : G.Connected
  triangles : ∀ v, TriangleAt G v
  degree : DegLE G 4
  tip : ∃ v, (G.neighborSet v).ncard ≤ 2

variable [Fintype V] [DecidableEq V]

lemma Extensible.append (h : Extensible G) (m : ℕ) (hm : m ≤ 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      Fintype.card U = Fintype.card V + m + 2 ∧ Extensible H ∧ Retracts G H := by
  obtain ⟨a,ha⟩ := h.tip
  exact ⟨_,inferInstance,inferInstance,Append.graph G a m,
    by simp [Append.Vert,Append.Side],
    ⟨Append.connected G a m h.connected,Append.triangles G a m h.triangles,
      Append.degree G a m hm h.degree ha,Append.tip G a m⟩,
    Append.retracts G a m (h.triangles a)⟩

theorem Extensible.pad (h : Extensible G) (k : ℕ) (hk : k ≠ 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      Fintype.card U = Fintype.card V + k ∧ Extensible H ∧ Retracts G H := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hz : k = 0
    · exact ⟨V,inferInstance,inferInstance,G,by omega,h,Retracts.refl _⟩
    by_cases ht : k = 3
    · obtain ⟨U,j,l,H,hc,he,hr⟩ := h.append 1 le_rfl
      exact ⟨U,j,l,H,by omega,he,hr⟩
    obtain ⟨U,j,l,H,hc,he,hr⟩ := ih (k-2) (by omega) (by omega)
    obtain ⟨W,y,z,K,hk,he',hr'⟩ := he.append 0 (by decide)
    exact ⟨W,y,z,K,by omega,he',hr.trans hr'⟩

end FracDenom
