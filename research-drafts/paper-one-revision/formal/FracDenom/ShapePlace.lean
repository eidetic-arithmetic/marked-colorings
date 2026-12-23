/-
An ordered elimination tree uses each of the following places
at most once: root, first child of a vertex, next sibling of a
vertex. The order is needed only to encode the tree.
-/
import FracDenom.TableProgram

open Finset SimpleGraph
namespace FracDenom.Shape

abbrev Place (V : Type) := Option (Bool × V)

variable {V : Type} {rk : V → ℕ} {par : V → V} {u v z : V}

def earlier (rk : V → ℕ) (par : V → V) (v u : V) :=
  rk u ≠ 0 ∧ par u = par v ∧ rk u < rk v

def atPlace (rk : V → ℕ) (par : V → V) (v : V) : Place V → Prop
  | none => rk v = 0
  | some (false,p) => rk v ≠ 0 ∧ par v = p ∧ ∀ u, ¬ earlier rk par v u
  | some (true,u) => rk v ≠ 0 ∧ earlier rk par v u ∧
      ∀ z, earlier rk par v z → rk z ≤ rk u

theorem atPlace.exists [Fintype V] (rk : V → ℕ) (par : V → V) (v : V) :
    ∃ a, atPlace rk par v a := by
  classical
  by_cases h : rk v = 0
  · exact ⟨none,h⟩
  let S := univ.filter (earlier rk par v)
  by_cases e : S.Nonempty
  · obtain ⟨u,g,f⟩ := S.exists_max_image rk e
    exact ⟨some (true,u),h,(mem_filter.mp g).2,fun i x => f i (mem_filter.mpr ⟨mem_univ _,x⟩)⟩
  exact ⟨some (false,par v),h,rfl,fun i x => e ⟨i,mem_filter.mpr ⟨mem_univ _,x⟩⟩⟩

theorem atPlace.le {a : Place V} (h : atPlace rk par v a)
    (g : atPlace rk par z a) : rk v ≤ rk z := by
  by_contra! e
  match a with
  | none => exact (Nat.not_lt_zero _) ((show rk v = 0 from h) ▸ e)
  | some (false,p) => exact h.2.2 z ⟨g.1,g.2.1.trans h.2.1.symm,e⟩
  | some (true,u) =>
    have p : par z = par v := g.2.1.2.1.symm.trans h.2.1.2.1
    exact (h.2.2 z ⟨g.1,p,e⟩).not_gt g.2.1.2.2

structure Links (rk : V → ℕ) (par : V → V) (f : V ↪ Place V) : Prop where
  lower : ∀ v, rk v ≠ 0 → rk (par v) < rk v
  place : ∀ v, atPlace rk par v (f v)

theorem links [Fintype V] (e : Function.Injective rk)
    (q : ∀ v, rk v ≠ 0 → rk (par v) < rk v) :
    ∃ f, Links rk par f := by
  choose f g using atPlace.exists rk par
  have i : Function.Injective f := by
    intro a b h
    have c : atPlace rk par a (f b) := h ▸ g a
    exact e (le_antisymm (c.le (g b)) ((g b).le c))
  exact ⟨⟨f,i⟩,q,g⟩

abbrev change (e : Equiv.Perm V) : Place V ≃ Place V :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _) e)

variable {f g : V ↪ Place V} {r : V → ℕ} {p : V → V} {e : Equiv.Perm V}

theorem Links.rigid (l : Links rk par f) (h : ∀ v, f (e v) = change e (f v)) :
    e = Equiv.refl _ := by
  ext v
  induction v using WellFounded.induction (InvImage.wf rk Nat.lt_wfRel.wf) with
  | h v ih =>
    apply f.injective
    rw [h,Equiv.refl_apply]
    have a := l.place v
    cases w : f v with
    | none => rfl
    | some b =>
      rw [w] at a
      obtain ⟨b,u⟩ := b
      have s : rk u < rk v := by
        cases b
        · exact a.2.1 ▸ l.lower v a.1
        exact a.2.1.2.2
      change some (b,e u) = some (b,u)
      rw [show e u = u from ih u s]

theorem Links.recover (l : Links rk par f) (l' : Links r p g)
    (h : ∀ v, g (e v) = change e (f v)) (v : V) :
    (rk v = 0 ↔ r (e v) = 0) ∧ (rk v ≠ 0 → p (e v) = e (par v)) := by
  induction v using WellFounded.induction (InvImage.wf rk Nat.lt_wfRel.wf) with
  | h v ih =>
    have a := l.place v
    have b := l'.place (e v)
    rw [h] at b
    match w : f v with
    | none =>
      rw [w] at a b
      exact ⟨iff_of_true a b,fun t => (t a).elim⟩
    | some (false,u) =>
      rw [w] at a b
      change atPlace r p (e v) (some (false,e u)) at b
      exact ⟨iff_of_false a.1 b.1,fun _ => b.2.1.trans (congrArg e a.2.1.symm)⟩
    | some (true,u) =>
      rw [w] at a b
      change atPlace r p (e v) (some (true,e u)) at b
      have i := (ih u a.2.1.2.2).2 a.2.1.1
      exact ⟨iff_of_false a.1 b.1,fun _ =>
        b.2.1.2.1.symm.trans (i.trans (congrArg e a.2.1.2.1))⟩

end FracDenom.Shape
