/-
The old graph spreads among the ports. Its cycles are confined to
the vertices kept as singletons. Every edge can be switched separately.
-/
import FracDenom.CanopySlot
import FracDenom.PasteWalk

open SimpleGraph Finset
namespace FracDenom.Canopy
open Girth

variable {V : Type} {p k b g D : ℕ} {S : Finset V} {R F : SimpleGraph V}

abbrev Hub (B : V → Slot V) := Σ v, (B v).X

def attach (B : V → Slot V) (v : V) : (B v).X ↪ Hub B :=
  ⟨fun x => (⟨v,x⟩ : Hub B),by intro x y he; cases he; rfl⟩

def home (B : V → Slot V) : V ↪ Hub B :=
  ⟨fun v => attach B v ((B v).atPort none),fun _ _ h => congrArg Sigma.fst h⟩

def pin (B : V → Slot V) (v w : V) := attach B v ((B v).atPort (some w))

def bridge (B : V → Slot V) (F : SimpleGraph V) : SimpleGraph (Hub B) where
  Adj x y := F.Adj x.1 y.1 ∧ x.2 = (B x.1).atPort (some y.1) ∧ y.2 = (B y.1).atPort (some x.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {B : V → Slot V}

theorem end_eq {x y : Hub B} (e : (bridge B F).Adj x y) : x = pin B x.1 y.1 := by
  cases x
  exact congrArg (attach B _) e.2.1

theorem cross (B : V → Slot V) {x y : V} (h : F.Adj x y) :
    (bridge B F).Adj (pin B x y) (pin B y x) := ⟨h,rfl,rfl⟩

theorem bridge_mono (B : V → Slot V) (h : F ≤ R) : bridge B F ≤ bridge B R :=
  fun _ _ e => ⟨h e.1,e.2⟩

theorem bridge_edge (B : V → Slot V) (F : SimpleGraph V) (v w : V) :
    bridge B (F ⊔ edge v w) = bridge B F ⊔ edge (pin B v w) (pin B w v) := by
  apply le_antisymm
  · intro x y e
    rcases e.1 with h|h
    · exact Or.inl ⟨h,e.2⟩
    refine Or.inr ((edge_adj ..).mpr ⟨?_,e.ne⟩)
    have hx := end_eq e
    have hy := end_eq e.symm
    rcases ((edge_adj ..).mp h).1 with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at hx hy
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
  · refine sup_le (bridge_mono _ le_sup_left) ((edge_le_iff _).mpr ?_)
    by_cases h : v = w
    · exact Or.inl (by rw [h])
    exact Or.inr (cross _ (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩)))

def degree (p b : ℕ) := max 1 b + limit p

structure Base (R : SimpleGraph V) (S : Finset V) (b g : ℕ) : Prop where
  degree : ∀ v ∉ S, (R.neighborSet v).ncard ≤ b
  wide : g ≤ (R.induce {v | v ∉ S}).egirth

variable [Fintype V]

structure Layout (R : SimpleGraph V) (S : Finset V) (p k g D : ℕ) (B : V → Slot V) : Prop where
  install : ∀ v, CanInstall p k g D (v ∈ S) (B v)
  plain : ∀ v ∉ S, Subsingleton (B v).X
  separate : ∀ v ∈ S, ∀ x, R.Adj v x → ∀ y, R.Adj v y →
    (B v).atPort (some x) = (B v).atPort (some y) → x = y

omit [Fintype V] in
theorem Layout.leaf (h : Layout R S p k g D B) {x y z : Hub B} (hx : x.1 ∈ S)
    (e : (bridge B R).Adj x y) (f : (bridge B R).Adj x z) : y = z := by
  have he := h.separate _ hx _ e.1 _ f.1 (e.2.1.symm.trans f.2.1)
  exact (end_eq e.symm).trans ((congrArg (fun v => pin B v x.1) he).trans (end_eq f.symm).symm)

theorem Layout.deg (h : Layout R S p k g D B) (hr : Base R S b g) :
    DegLE (bridge B R) (max 1 b) := by
  intro x
  by_cases hx : x.1 ∈ S
  · exact (Set.ncard_le_one_iff_subsingleton.mpr (fun _ e _ f => h.leaf hx e f)).trans (le_max_left ..)
  rw [← card_nbr]
  apply le_trans _ ((hr.degree _ hx).trans (le_max_right ..))
  rw [← card_nbr]
  refine card_le_card_of_injOn Sigma.fst (fun y e => mem_nbr.mpr (mem_nbr.mp e).1) ?_
  intro y e z f he
  exact (end_eq (mem_nbr.mp e).symm).trans
    ((congrArg (fun v => pin B v x.1) he).trans (end_eq (mem_nbr.mp f).symm).symm)

omit [Fintype V] in
theorem no_detour {H : SimpleGraph V} {x y : V} (h : H.Adj x y)
    (hu : ∀ z, H.Adj x z → y = z) (w : H.Walk x y) : s(x,y) ∈ w.edges := by
  cases w with
  | nil => exact (h.ne rfl).elim
  | cons e w => exact List.mem_cons.mpr (Or.inl (congrArg (s(x,·)) (hu _ e)))

omit [Fintype V] in
theorem wide_map {U : Type} {G : SimpleGraph U} (h : g ≤ G.egirth) (e : U ↪ V) :
    g ≤ (G.map e).egirth := by
  cases isEmpty_or_nonempty U with
  | inr hU => exact Paste.wide_map h e
  | inl hU =>
    apply le_egirth.mpr
    intro x w hw
    cases w with
    | nil => exact (hw.ne_nil rfl).elim
    | cons a w =>
      obtain ⟨u,-⟩ := (map_adj ..).mp a
      exact isEmptyElim u

omit [Fintype V] in
theorem Layout.girth (h : Layout R S p k g D B) (hr : Base R S b g) :
    g ≤ (bridge B R).egirth := by
  let e := (Function.Embedding.subtype (fun v => v ∉ S)).trans (home B)
  apply protect (wide_map hr.wide e)
  intro x y a na w hw
  by_cases hx : x.1 ∈ S
  · exact (hw (no_detour a (fun _ f => h.leaf hx a f) w)).elim
  by_cases hy : y.1 ∈ S
  · have hm := no_detour a.symm (fun _ f => h.leaf hy a.symm f) w.reverse
    rw [Walk.edges_reverse,List.mem_reverse,Sym2.eq_swap] at hm
    exact (hw hm).elim
  have ha (z : Hub B) (hz : z.1 ∉ S) (l : V) (he : z = pin B z.1 l) :
      home B z.1 = z := by
    exact (congrArg (attach B _) ((h.plain _ hz).allEq _ _)).trans he.symm
  exact (na ((map_adj ..).mpr ⟨⟨x.1,hx⟩,⟨y.1,hy⟩,a.1,ha x hx _ (end_eq a),
    ha y hy _ (end_eq a.symm)⟩)).elim

end FracDenom.Canopy
