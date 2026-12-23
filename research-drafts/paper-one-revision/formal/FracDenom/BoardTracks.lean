/-
Signals on the occupied lines. Each site has a row label and a column
label. The same label may be copied onto several lines if connected
by equalities. The operations enforce precisely the input edges.
-/
import FracDenom.BoardLayout

namespace FracDenom.Board
open Tile

namespace Layout
variable {S Ω : Type} (A : Layout S) {o : S → Op} {s : ℕ}

def atSite (f : Fold (A.graph o) Ω s) (w : S) : Fold (Tile.graph (o w)) Ω s :=
  f.pull (Prod.mk w) fun _ _ h => A.local_adj o w h

variable [Fintype Ω] [DecidableEq Ω] (n : Fintype.card Ω = 3*s)
include n

theorem constant (f : Fold (A.graph o) Ω s) (d : Bool) (u v : S)
    (h : A.key (!d) u = A.key (!d) v) :
    f.colors (u,send d) = f.colors (v,send d) := by
  refine line (fun w => f.colors (w,send d)) ?_ h
  intro x y hxy
  exact link n (A.atSite f x) (A.atSite f y) d (fun i => f.separate (A.link_adj _ hxy i))

theorem synchronized (f : Fold (A.graph o) Ω s) (u : S) (d : Bool) (i : Fin 2) :
    f.colors (u,pin d true i) = f.colors (u,send d) :=
  outgoing (A.atSite f u) n d i

theorem read (f : Fold (A.graph o) Ω s) (u : S) :
    Fits (o u) (f.colors (u,H)) (f.colors (u,V)) := fits (A.atSite f u) n

theorem write (C : Bool → S → Finset Ω) (sz : ∀ d u, (C d u).card = s)
    (hp : ∀ d u v, A.key (!d) u = A.key (!d) v → C d u = C d v)
    (hc : ∀ w, Fits (o w) (C false w) (C true w)) :
    ∃ f : Fold (A.graph o) Ω s, ∀ d w, f.colors (w,send d) = C d w := by
  choose F hF hG using fun w => Tile.extend n (sz false w) (sz true w) (hc w)
  have he (d : Bool) (w : S) : (F w).colors (send d) = C d w := by
    cases d
    · exact hF w
    · exact hG w
  let f (x : S × Pin) := (F x.1).colors x.2
  have aux {x y : S × Pin} (h : A.Out x y) : Disjoint (f x) (f y) := by
    obtain ⟨d,i,k,hx,hy⟩ := h
    unfold f
    rw [hx,hy]
    apply link_of_eq n
    rw [he,he,hp d _ _ k.same]
  have hd : ∀ ⦃x y⦄, (A.graph o).Adj x y → Disjoint (f x) (f y) := by
    rintro x y (h | h | h)
    · unfold f
      rw [← h.1]
      exact (F _).separate h.2
    · exact aux h
    · exact (aux h).symm
  exact ⟨⟨f,fun x => (F _).size _,hd⟩,he⟩

end Layout

variable {S U : Type}

structure Tracks (A : Layout S) (U : Type) where
  label : Bool → S → U
  same : ∀ d u v, A.key (!d) u = A.key (!d) v → label d u = label d v
  axis : U → Bool
  site : U → S
  id_at : ∀ x, label (axis x) (site x) = x
  connected : ∀ {T : Type} (f : Bool → S → T),
    (∀ d u v, A.key (!d) u = A.key (!d) v → f d u = f d v) →
    (∀ w, label false w = label true w → f false w = f true w) →
    ∀ d w, f d w = f (axis (label d w)) (site (label d w))

namespace Tracks
variable {A : Layout S} (L : Tracks A U) (G : SimpleGraph U)

def Covers : Prop :=
  ∀ x y, G.Adj x y → ∃ w, (L.label false w = x ∧ L.label true w = y) ∨
    (L.label false w = y ∧ L.label true w = x)

noncomputable def mode (w : S) : Op := by
  classical
  exact if L.label false w = L.label true w then .tie
    else if G.Adj (L.label false w) (L.label true w) then .conflict else .free

lemma mode_tie {w : S} : L.mode G w = .tie ↔ L.label false w = L.label true w := by
  unfold mode; split_ifs <;> simp_all

lemma mode_conflict {w : S} :
    L.mode G w = .conflict ↔ G.Adj (L.label false w) (L.label true w) := by
  unfold mode; split_ifs <;> simp_all

noncomputable def network := A.graph (L.mode G)

/-- The internal representative on a triangle. -/
def mark (x : U) := (L.site x,send (L.axis x))

/-- A second representative, on the boundary of the same square. -/
def tip (x : U) := (L.site x,pin (L.axis x) true 0)

lemma tip_injective : Function.Injective L.tip := by
  intro x y h
  have hs : L.site x = L.site y := congrArg Prod.fst h
  have hd : L.axis x = L.axis y := (pin_inj (congrArg Prod.snd h)).1
  exact (L.id_at x).symm.trans (by rw [hs,hd,L.id_at])

lemma mark_injective : Function.Injective L.mark := by
  intro x y h
  have hs : L.site x = L.site y := congrArg Prod.fst h
  have ha : send (L.axis x) = send (L.axis y) := congrArg Prod.snd h
  have hd : L.axis x = L.axis y :=
    (show Function.Injective send from by intro a b; revert a b; decide) ha
  exact (L.id_at x).symm.trans (by rw [hs,hd,L.id_at])

theorem triangular (x : U) : TriangleAt (L.network G) (L.mark x) :=
  A.triangular _ _ _

theorem degree : DegLE (L.network G) 4 := A.degree _

theorem tip_degree (x : U) : ((L.network G).neighborSet (L.tip x)).ncard ≤ 3 :=
  A.port_degree _ _ _ _ _

lemma tip_ne_mark (x y : U) : L.tip x ≠ L.mark y := by
  have hp : ∀ d e : Bool, pin d true 0 ≠ send e := by decide
  exact fun h => hp _ _ (congrArg Prod.snd h)

variable {G} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ} (n : Fintype.card Ω = 3*s)
include n

lemma tip_eq (f : Fold (L.network G) Ω s) (x : U) :
    f.colors (L.tip x) = f.colors (L.mark x) := A.synchronized n f _ _ _

theorem at_label (f : Fold (L.network G) Ω s) (d : Bool) (w : S) :
    f.colors (w,send d) = f.colors (L.mark (L.label d w)) :=
  L.connected (fun b u => f.colors (u,send b)) (A.constant n f)
    (fun u hu => (A.read n f u).1 ((L.mode_tie G).mpr hu)) d w

theorem restrict (h : L.Covers G) (f : Fold (L.network G) Ω s) :
    ∃ g : Fold G Ω s, ∀ x, g.colors x = f.colors (L.mark x) := by
  have hd (w : S) (e : G.Adj (L.label false w) (L.label true w)) :
      Disjoint (f.colors (L.mark (L.label false w))) (f.colors (L.mark (L.label true w))) := by
    rw [← L.at_label n f false, ← L.at_label n f true]
    exact (A.read n f w).2 ((L.mode_conflict G).mpr e)
  have he : ∀ ⦃x y⦄, G.Adj x y → Disjoint (f.colors (L.mark x)) (f.colors (L.mark y)) := by
    intro x y e
    obtain ⟨w,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h _ _ e
    · exact hd w e
    · exact (hd w e.symm).symm
  exact ⟨⟨fun x => f.colors (L.mark x),fun _ => f.size _,he⟩,fun _ => rfl⟩

theorem extend (g : Fold G Ω s) :
    ∃ f : Fold (L.network G) Ω s, ∀ x, f.colors (L.mark x) = g.colors x := by
  have fit (w : S) : Fits (L.mode G w)
      (g.colors (L.label false w)) (g.colors (L.label true w)) :=
    ⟨fun h => congrArg g.colors ((L.mode_tie G).mp h),
     fun h => g.separate ((L.mode_conflict G).mp h)⟩
  obtain ⟨f,hf⟩ := A.write n (fun d w => g.colors (L.label d w)) (fun _ _ => g.size _)
    (fun d u v h => congrArg g.colors (L.same d u v h)) fit
  exact ⟨f,fun x => (hf _ _).trans (congrArg g.colors (L.id_at x))⟩

end Tracks
end FracDenom.Board
