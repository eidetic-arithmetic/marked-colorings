/-
A single gain identifies the entire independent class. Every
positive class of a tight fold is a star in a tight factor.
-/
import FracDenom.ProductGain

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I Ω : Type} {p k t : ℕ} {P : I → Layer p k} {i : I} {a b : Letter (P i)}
    {u v w : Point P} {S T : Set (Point P)}

def cylinder (i : I) (b : Letter (P i)) : Set (Point P) := {v | b ∈ (v i).val}

theorem Move.unique (e : Move i a b u v) (f : Move i a b u w) : v = w := by
  funext j
  by_cases hj : j = i
  · subst j; exact Subtype.ext (e.here.unique f.here)
  exact (e.away _ hj).symm.trans (f.away _ hj)

variable [Nonempty I] [NeZero p] (h : Ratio p k)
include h

theorem chart (P : I → Layer p k) : Nonempty (Chart P) := by
  classical
  have he (i) : (P i).s ≤ (univ : Finset (Letter (P i))).card := by
    rw [card_univ,Fintype.card_fin]
    have := (P i).room h
    omega
  choose f _ hf using fun i => exists_subset_card_eq (he i)
  obtain ⟨r,_⟩ := through h (P := P) (fun i => ⟨f i,hf i⟩)
  exact ⟨r⟩

theorem Level.eq (l : Level S) (m : Level T) (e : S ⊆ T) : S = T := by
  apply Set.Subset.antisymm e
  intro v hv
  obtain ⟨r,hr⟩ := through h v
  have ht : trace S r = trace T r :=
    eq_of_subset_of_card_le (fun _ hu => mem_trace.mpr (e (mem_trace.mp hu)))
      ((m r).trans (l r).symm).le
  rw [← hr,← mem_trace,ht,mem_trace,hr]
  exact hv

theorem cylinder_level (e : Exact (P i)) (b : Letter (P i)) :
    Level (cylinder (P := P) i b) := by
  intro r
  obtain ⟨m,hm,hn⟩ := Distant.grid_eq h (show p*(P i).s = k*(P i).n from e)
  have hv (s : ℕ) (f : Fold (circle p k) (Letter (P i)) s) (hs : s = k*m) :
      (f.cls b).card = k := by
    subst s
    exact full f (by rw [Fintype.card_fin,hn]) h b
  have ht : trace (cylinder i b) r = (r i).cls b := by
    ext z
    rw [mem_trace,Fold.mem_cls]; rfl
  rw [ht]
  exact hv _ _ hm

variable [Fintype I]

theorem Gain.contains (l : Level S) (g : Gain S i a b u) (e : Ready i b a v) : v ∈ S := by
  obtain ⟨w,d⟩ := Move.exists e.1 e.2
  obtain ⟨_,z,hz,hz'⟩ := g.all h l d.flip.ready
  exact (hz.unique d.flip) ▸ hz'

theorem Gain.classify (l : Level S) (g : Gain S i a b u)
    (hi : (graph P).IsIndepSet S) : S = cylinder i b := by
  apply l.eq h (cylinder_level h (g.exact h l) b)
  intro v hv
  by_contra hn
  obtain ⟨w,hw,e⟩ := avoid h (i := i) (a := a) (b := b) v (fun he => (g.ready.2 (he ▸ g.ready.1))) hn
  have hd : (graph P).Adj v w := e
  exact hi hv (g.contains h l hw) hd.ne hd

theorem Level.star (l : Level S) (hi : (graph P).IsIndepSet S) :
    ∃ i, Exact (P i) ∧ ∃ b, S = cylinder i b := by
  obtain ⟨r⟩ := chart h P
  obtain ⟨i,a,b,u,g⟩ := l.gain h r
  exact ⟨i,g.exact h l,b,g.classify h l hi⟩

variable [Fintype Ω] [DecidableEq Ω]

omit [Fintype I] in
theorem symbol_level (f : Fold (graph P) Ω (k*t)) (hn : Fintype.card Ω = p*t) (o : Ω) :
    Level {v | o ∈ f.colors v} := by
  intro r
  let d := f.pull (diagonal r) (fun _ _ e => (diagonal r).map_adj e)
  have he : trace {v | o ∈ f.colors v} r = d.cls o := by
    ext z
    rw [mem_trace,Fold.mem_cls]; rfl
  rw [he]
  exact full d hn h o

theorem star (f : Fold (graph P) Ω (k*t)) (hn : Fintype.card Ω = p*t) (o : Ω) :
    ∃ i, Exact (P i) ∧ ∃ b : Letter (P i), ∀ v, o ∈ f.colors v ↔ b ∈ (v i).val := by
  obtain ⟨i,hi,b,hb⟩ := (symbol_level h f hn o).star h
    (fun _ hx _ hy _ e => Finset.disjoint_left.mp (f.separate e) hx hy)
  exact ⟨i,hi,b,fun v => Set.ext_iff.mp hb v⟩

end FracDenom.Palettes
