/-
Exact symbol sets at a rational threshold, and one-sided transport
on every palette above it. No assumption on the input graph.
-/
import FracDenom.DistantSwitches
import FracDenom.MarkedImages
import FracDenom.GirthPrice

open SimpleGraph Finset
namespace FracDenom.Distant.Mount
open Rings Girth ColoringTransport

variable {V W U Ω : Type} [Fintype U] [DecidableEq U] {p k g d t s : ℕ}
    (B : Mount V W U p k g d) (F : SimpleGraph V)

def inclusion (v : V) : B.Q →g B.net F :=
  ⟨Prod.mk v,fun e => Or.inl ⟨rfl,e⟩⟩

theorem inside (v : V) (x y : U) : (B.net F).Reachable (v,x) (v,y) :=
  Reachable.map (B.inclusion F v) (B.connected x y)

theorem along {v w : V} (e : F.Reachable v w) :
    (B.net F).Reachable (B.tip v) (B.tip w) := by
  obtain ⟨path⟩ := e
  induction path with
  | nil => exact Reachable.refl _
  | cons e _ ih =>
    exact (B.inside F _ _ _).trans ((((B.read_test F _ _).mpr e).reachable).trans
      ((B.inside F _ _ _).trans ih))

theorem connected_net (hf : F.Connected) : (B.net F).Connected := by
  obtain ⟨x⟩ := hf.nonempty
  refine @Connected.mk _ _ ?_ ⟨B.tip x⟩
  intro a b
  exact (B.inside F _ _ _).trans ((B.along F (hf a.1 b.1)).trans (B.inside F _ _ _))

variable [Fintype Ω] [DecidableEq Ω]

theorem extend (h : p*s ≤ k*Fintype.card Ω) : LiftAt F id (B.net F) B.tip Ω s := by
  intro f
  choose u hu using fun i => B.fill h (f.colors i) (f.size i)
  refine ⟨⟨fun x => (u x.1).colors x.2,fun x => (u _).size _,?_⟩,
    fun i => (hu i none).symm⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ (he|he)
  · obtain ⟨a,b⟩ := he
    change x = y at a
    subst y
    exact (u x).separate b
  · obtain ⟨a,b,c⟩ := he
    change i = B.port (some (B.slot x y)) at b
    change j = B.port (some (B.slot y x)) at c
    simp only [b,c,hu]
    exact f.separate a

theorem back (hn : Fintype.card Ω = p*t) : LiftAt (B.net F) B.tip F id Ω (k*t) := by
  intro f
  have he (v w) : f.colors (B.tip v) = f.colors (B.pin v w) :=
    B.agree (f.pull (Prod.mk v) (fun _ _ e => Or.inl ⟨rfl,e⟩)) hn none (some (B.slot v w))
  refine ⟨⟨fun v => f.colors (B.tip v),fun v => f.size _,?_⟩,fun _ => rfl⟩
  intro v w e
  rw [he v w,he w v]
  exact f.separate ((B.read_test F _ _).mpr e)

theorem same (hn : Fintype.card Ω = p*t) :
    LiftAt F id (B.net F) B.tip Ω (k*t) ∧ LiftAt (B.net F) B.tip F id Ω (k*t) :=
  ⟨B.extend F (by rw [hn]; exact le_of_eq (by ring)),B.back F hn⟩

variable [Fintype V] [DecidableEq V]

theorem tight_net (f : FracColoring (B.net F)) (hf : f.weight = (p:ℝ)/k) (x : V × U) :
    f.TightAt x :=
  tight_map B.tight (B.inclusion F x.1) f hf x.2

theorem lower_net (v : V) : (p:ℝ)/k ≤ fracChromaticNumber (B.net F) := by
  apply le_fracChromaticNumber
  intro f
  let r := B.inclusion F v
  exact B.lower.trans ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
    (pullFrac_weight _ _ _))

omit [Fintype V] [DecidableEq V] in
theorem no_slack (E : Mount V W U 3 1 g d) (F : SimpleGraph V) (v : V) :
    NoSlack (E.net F) 3 (E.tip v) := by
  apply noSlack_of_copy (w := E.pin v v) (E.free _ _ _)
  intro s _ f
  have he := E.agree (t := s) (Ω := Fin (3*s))
  rw [one_mul] at he
  exact he (f.pull (Prod.mk v) (fun _ _ e => Or.inl ⟨rfl,e⟩)) (Fintype.card_fin ..)
    none (some (E.slot v v))

end FracDenom.Distant.Mount
