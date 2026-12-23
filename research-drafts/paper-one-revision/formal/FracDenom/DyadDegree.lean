/-
Each of the two terminals gains at most five neighbors.
A vertex created internally belongs to at most two such ends.
-/
import FracDenom.SeamDegree

open SimpleGraph
namespace FracDenom.Dyad
open Seam

variable {V W U : Type} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} {T : SimpleGraph (Face n)} {f : V ↪ W} {g : W ↪ U}
    {u v : V}

noncomputable abbrev deg (G : SimpleGraph V) (a : V) := (G.neighborSet a).ncard

structure Thin (T : SimpleGraph (Face n)) : Prop where
  missing : ¬ T.Adj 0 1
  degree : DegLE T 5

structure Budget (G : SimpleGraph V) (u v : V) (H : SimpleGraph W) (f : V ↪ W) : Prop where
  reflect : ∀ ⦃i j⦄, H.Adj (f i) (f j) → G.Adj i j
  all : ∀ x, deg H (f x) ≤ deg G x + 5
  other : ∀ x, u ≠ x → v ≠ x → deg H (f x) ≤ deg G x
  new : ∀ w, (∀ x, f x ≠ w) → deg H w ≤ 10

theorem Thin.reflect (t : Thin T) (e : u ≠ v) {i j}
    (h : (graph G e T).Adj (Sum.inl i) (Sum.inl j)) : G.Adj i j := by
  rcases choices h with ⟨a,b,k,h₁,h₂⟩|⟨a,b,k,h₁,h₂⟩
  · rwa [← Sum.inl.inj h₁,← Sum.inl.inj h₂]
  rcases overlap h₁ with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases overlap h₂ with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact (k.ne rfl).elim
  · exact (t.missing k).elim
  · exact (t.missing k.symm).elim
  · exact (k.ne rfl).elim

theorem old_degree [Finite V] (e : u ≠ v) (x) (ha : u ≠ x) (hb : v ≠ x) :
    deg (graph G e T) (Sum.inl x) ≤ deg G x := by
  have hx : (graph G e T).neighborSet (.inl x) ⊆ old V n '' G.neighborSet x := by
    intro y hy
    rcases choices hy with ⟨p,q,hg,hp,rfl⟩|⟨p,_,_,hp,_⟩
    · obtain rfl := Sum.inl.inj hp
      exact ⟨q,hg,rfl⟩
    exact ((overlap hp).elim (fun t => ha t.2) (fun t => hb t.2)).elim
  exact (Set.ncard_le_ncard hx).trans (Set.ncard_image_le (Set.toFinite _))

theorem new_degree (G : SimpleGraph V) (e : u ≠ v) {d : ℕ} (h : DegLE T d) (i : Fin n) :
    deg (graph G e T) (Sum.inr i) ≤ d := by
  have he : index i ≠ 1 := by
    change i.succ.succ ≠ (0 : Fin (n+1)).succ
    exact fun hh => i.succ_ne_zero (Fin.succ_injective _ hh)
  exact (fresh_degree G e T (i := index i) (by simp [index]) he).trans (h _)

theorem Thin.budget [Finite V] (t : Thin T) (e : u ≠ v) :
    Budget G u v (graph G e T) (old V n) := by
  refine ⟨fun _ _ => t.reflect e,?_,fun x => old_degree e x,?_⟩
  · intro x
    by_cases hu : u = x
    · subst x
      exact (common_degree G e T (zero (e := e))).trans (Nat.add_le_add_left (t.degree 0) _)
    by_cases hv : v = x
    · subst x
      exact (common_degree G e T (one (e := e))).trans (Nat.add_le_add_left (t.degree 1) _)
    exact (old_degree e x hu hv).trans (Nat.le_add_right ..)
  · rintro (x|i) hx
    · exact (hx x rfl).elim
    exact (new_degree G e t.degree i).trans (by decide)

theorem Thin.next [Finite V] (t : Thin T) (e : u ≠ v)
    {i j : Face n} (hi : i ≠ 0 ∧ i ≠ 1) (hj : j ≠ 0 ∧ j ≠ 1)
    {k : Plus V n ↪ W} (h : Budget (graph G e T) (link e n i) (link e n j) H k) :
    Budget G u v H ((old V n).trans k) := by
  have h₀ := t.budget (G := G) e
  have old' (x : V) : deg H (k (.inl x)) ≤ deg (graph G e T) (.inl x) :=
    h.other _ (fun he => (overlap he).elim (fun p => hi.1 p.1) (fun p => hi.2 p.1))
      (fun he => (overlap he).elim (fun p => hj.1 p.1) (fun p => hj.2 p.1))
  refine ⟨fun _ _ a => h₀.reflect (h.reflect a),fun x => (old' x).trans (h₀.all x),
    fun x hu hv => (old' x).trans (h₀.other x hu hv),?_⟩
  intro w hw
  by_cases b : ∃ x, k x = w
  · obtain ⟨(x|i),rfl⟩ := b
    · exact (hw x rfl).elim
    exact (h.all _).trans (Nat.add_le_add_right (new_degree G e t.degree _) _)
  exact h.new w (not_exists.mp b)


theorem empty_bound (U : Type) : DegLE (⊥ : SimpleGraph U) 0 := by
  intro x
  simp

theorem empty_old [Finite V] (G : SimpleGraph V) (e : u ≠ v) (x) :
    deg (graph G e (⊥ : SimpleGraph (Face n))) (.inl x) ≤ deg G x := by
  have h := empty_bound (Face n)
  by_cases hu : u = x
  · subst x
    exact (common_degree G e ⊥ (zero (e := e))).trans (Nat.add_le_add_left (h 0) _)
  by_cases hv : v = x
  · subst x
    exact (common_degree G e ⊥ (one (e := e))).trans (Nat.add_le_add_left (h 1) _)
  exact old_degree e x hu hv

theorem split_budget [Finite V] (e : u ≠ v) {k : Plus V 1 ↪ W}
    (h : Budget (graph G e (⊥ : SimpleGraph (Face 1))) (.inl u) (.inr 0) H k)
    (b : Budget H (k (.inr 0)) (k (.inl v)) K g) :
    Budget G u v K (((old V 1).trans k).trans g) := by
  have t : Thin (⊥ : SimpleGraph (Face 1)) :=
    ⟨by simp,fun i => (empty_bound _ i).trans (by decide)⟩
  have hv (x : V) (hx : v ≠ x) :
      deg K (g (k (.inl x))) ≤ deg H (k (.inl x)) :=
    b.other _ (k.injective.ne (by simp)) (k.injective.ne (Sum.inl_injective.ne hx))
  have hu (x : V) (hx : u ≠ x) : deg H (k (.inl x)) ≤ deg G x :=
    (h.other _ (Sum.inl_injective.ne hx) (by simp)).trans (empty_old G e x)
  refine ⟨fun _ _ a => t.reflect e (h.reflect (b.reflect a)),?_,
    fun x j l => (hv x l).trans (hu x j),?_⟩
  · intro x
    by_cases hx : v = x
    · subst x
      exact (b.all _).trans (Nat.add_le_add_right (hu v e) _)
    exact (hv x hx).trans ((h.all _).trans (Nat.add_le_add_right (empty_old G e _) _))
  intro w hw
  by_cases c : ∃ y, g y = w
  · obtain ⟨y,rfl⟩ := c
    by_cases d : ∃ x, k x = y
    · obtain ⟨(x|i),rfl⟩ := d
      · exact (hw x rfl).elim
      have r := new_degree G e (empty_bound (Face 1)) i
      exact (b.all _).trans (Nat.add_le_add_right
        ((h.all _).trans (Nat.add_le_add_right r _)) _)
    exact (b.other _ (not_exists.mp d _) (not_exists.mp d _)).trans (h.new _ (not_exists.mp d))
  exact b.new _ (not_exists.mp c)

end FracDenom.Dyad
