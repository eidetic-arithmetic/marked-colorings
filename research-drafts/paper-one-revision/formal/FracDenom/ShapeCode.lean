/-
Each vertex records an overwritten slot and the set of slots
adjacent to it. This data and the places recover all edges.
-/
import FracDenom.ShapeBag

open Finset SimpleGraph
namespace FracDenom.Shape
open FracDenom.Tree

abbrev Label (w : ℕ) := Index w × Finset (Index w)
abbrev Code (V : Type) (w : ℕ) := (V ↪ Place V) × (V → Label w)

def sees {V : Type} {w : ℕ} (a : Code V w) (s : V → Row V w) (v u : V) :=
  ∃ j ∈ (a.2 v).2, s v j = u

structure Reads {V : Type} {w : ℕ} (G : SimpleGraph V) (a : Code V w)
    (rk : V → ℕ) (par : V → V) (s : V → Row V w) : Prop where
  links : Links rk par a.1
  slots : ∀ v, s v = load v (rk v) (a.2 v).1 (s (par v))
  edges : ∀ v u, G.Adj v u ↔ sees a s v u ∨ sees a s u v

def Encodes {V : Type} {w : ℕ} (G : SimpleGraph V) (a : Code V w) :=
  ∃ rk par s, Reads G a rk par s

variable {V : Type} {w : ℕ} {G H : SimpleGraph V} {a b : Code V w}
    {rk r : V → ℕ} {par p : V → V} {s t : V → Row V w}

theorem encode [Fintype V] [Nonempty V] (h : TreewidthLE G w) :
    ∃ a : Code V w, Encodes G a := by
  classical
  obtain ⟨B,rk,par,r,p⟩ := plan h
  have i : Function.Injective rk := fun u v => p.elim.inj u (mem_univ _) v (mem_univ _)
  obtain ⟨f,l⟩ := links i (par := par) fun v e => (p.next v e).1
  obtain ⟨s,j,g⟩ := all_rows p
  let a : Code V w := ⟨f,fun v => (j v,univ.filter fun k => G.Adj v (s v k))⟩
  have e (v u) (x : G.Adj v u) (q : rk u < rk v) : sees a s v u := by
    obtain ⟨k,b⟩ := (g v).1 u (p.elim.adj u (mem_univ _) v (mem_univ _) x.symm q)
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,by rwa [b]⟩,b⟩
  have d (v u) (x : sees a s v u) : G.Adj v u := by
    obtain ⟨k,c,rfl⟩ := x
    exact (mem_filter.mp c).2
  refine ⟨a,rk,par,s,l,fun v => (g v).2,fun v u => ⟨fun x => ?_,?_⟩⟩
  · rcases lt_or_gt_of_ne (i.ne x.ne.symm) with q|q
    · exact Or.inl (e _ _ x q)
    exact Or.inr (e _ _ x.symm q)
  exact fun z => z.elim (d v u) (fun x => (d u v x).symm)

def Matches (a b : Code V w) (e : Equiv.Perm V) : Prop :=
  (∀ v, b.1 (e v) = change e (a.1 v)) ∧ (∀ v, b.2 (e v) = a.2 v)

variable {e : Equiv.Perm V}

theorem Reads.equal (l : Reads G a rk par s) (l' : Reads H b r p t)
    (m : Matches a b e) (v : V) (j : Index w) : t (e v) j = e (s v j) := by
  induction v using WellFounded.induction (InvImage.wf rk Nat.lt_wfRel.wf) with
  | h v ih =>
    have f := l.links.recover l'.links m.1 v
    rw [l'.slots (e v),l.slots v,m.2 v]
    simp only [load,← f.1]
    split
    · rfl
    rename_i g
    have z := (not_or.mp g).1
    rw [f.2 z]
    exact ih _ (l.links.lower v z)

theorem Reads.observes (l : Reads G a rk par s) (l' : Reads H b r p t)
    (m : Matches a b e) (v u : V) :
    sees b t (e v) (e u) ↔ sees a s v u := by
  simp only [sees,m.2 v,l.equal l' m,e.injective.eq_iff]

theorem Encodes.recover (l : Encodes G a) (l' : Encodes H b) (m : Matches a b e) (v u : V) :
    H.Adj (e v) (e u) ↔ G.Adj v u := by
  obtain ⟨_,_,_,l⟩ := l
  obtain ⟨_,_,_,l'⟩ := l'
  rw [l.edges,l'.edges,l.observes l' m,l.observes l' m]

theorem Encodes.rigid (l : Encodes G a) (m : Matches a a e) : e = Equiv.refl _ := by
  obtain ⟨_,_,_,l⟩ := l
  exact l.links.rigid m.1

end FracDenom.Shape
