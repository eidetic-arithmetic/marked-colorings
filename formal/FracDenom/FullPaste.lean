/-
Pasting at a whole interface intersects the spectra, at every
fold and palette size. Agreement of the complete records suffices.
-/
import FracDenom.FullNamed

open Finset SimpleGraph
namespace FracDenom.Paste
open Tables

variable {V W M Ω : Type} {s n : ℕ}

abbrev Vertex (V : Type) (b : M → W) := V ⊕ {w : W // w ∉ Set.range b}

def left (V : Type) (b : M → W) : V ↪ Vertex V b := ⟨Sum.inl,Sum.inl_injective⟩

variable (G : SimpleGraph V) (H : SimpleGraph W) {a : M → V} {b : M → W}
    (ha : Function.Injective a) (hb : Function.Injective b)

open Classical in
noncomputable def right (ha : Function.Injective a) (b : M → W) : W ↪ Vertex V b where
  toFun w := if h : w ∈ Set.range b then .inl (a h.choose) else .inr ⟨w,h⟩
  inj' := by
    intro u v h
    dsimp only at h
    split_ifs at h with hu hv hv
    · have he := ha (Sum.inl.inj h)
      exact hu.choose_spec.symm.trans ((congrArg b he).trans hv.choose_spec)
    · exact congrArg Subtype.val (Sum.inr.inj h)

open Classical in
theorem right_apply (w : W) : right ha b w = if h : w ∈ Set.range b then
    .inl (a h.choose) else .inr ⟨w,h⟩ := rfl

include hb in
@[simp] theorem meet (i : M) : right ha b (b i) = left V b (a i) := by
  have h : b i ∈ Set.range b := ⟨i,rfl⟩
  simp [right_apply,h,hb h.choose_spec,left]

theorem apart {x : V} {w : W} (h : w ∉ Set.range b) : left V b x ≠ right ha b w := by
  simp [left,right_apply,h]

noncomputable def graph (ha : Function.Injective a) (b : M → W) :=
  G.map (left V b) ⊔ H.map (right ha b)

noncomputable def one (ha : Function.Injective a) (b : M → W) : G →g graph G H ha b :=
  ⟨left V b,fun e => Or.inl (map_adj_apply.mpr e)⟩

noncomputable def two (ha : Function.Injective a) (b : M → W) : H →g graph G H ha b :=
  ⟨right ha b,fun e => Or.inr (map_adj_apply.mpr e)⟩

theorem cover (z : Vertex V b) :
    (∃ x, left V b x = z) ∨ (∃ y, right ha b y = z) := by
  cases z with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr y => exact Or.inr ⟨y,by simp [right_apply,y.property]⟩

variable {G H}

include hb in
theorem connected [Nonempty M] (hg : G.Connected) (hh : H.Connected) :
    (graph G H ha b).Connected := by
  obtain ⟨i⟩ := ‹Nonempty M›
  rw [connected_iff_exists_forall_reachable]
  refine ⟨left V b (a i),fun v => ?_⟩
  rcases cover ha v with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact Reachable.map (one G H ha b) (hg _ x)
  · rw [← meet ha hb]; exact Reachable.map (two G H ha b) (hh _ y)

theorem order [Fintype V] [Fintype W] [Fintype (Vertex V b)] :
    Fintype.card (Vertex V b) ≤ Fintype.card V + Fintype.card W := by
  rw [← Fintype.card_sum]
  exact Fintype.card_le_of_injective (Sum.map id (Subtype.val : {w // w ∉ Set.range b} → W))
    (Sum.map_injective.mpr ⟨Function.injective_id,Subtype.val_injective⟩)

include ha hb in
theorem combine (f : Fold G Ω s) (g : Fold H Ω s) (h : ∀ i, f.colors (a i) = g.colors (b i)) :
    ∃ u : Fold (graph G H ha b) Ω s,
      (∀ x, u.colors (left V b x) = f.colors x) ∧
      (∀ y, u.colors (right ha b y) = g.colors y) := by
  let C : Vertex V b → Finset Ω := Sum.elim f.colors fun y => g.colors y
  have hl (x) : C (left V b x) = f.colors x := rfl
  have hr (y) : C (right ha b y) = g.colors y := by
    by_cases e : y ∈ Set.range b
    · obtain ⟨i,rfl⟩ := e
      rw [meet ha hb,hl,h]
    · simp [right_apply,C,e]
  refine ⟨⟨C,?_,?_⟩,hl,hr⟩
  · intro v
    rcases cover ha v with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · rw [hl,f.size]
    · rw [hr,g.size]
  · intro x y e
    rcases e with l|r
    · obtain ⟨u,v,e,rfl,rfl⟩ := (map_adj (left V b) _ _ _).mp l
      rw [hl,hl]
      exact f.separate e
    · obtain ⟨u,v,e,rfl,rfl⟩ := (map_adj (right ha b) _ _ _).mp r
      rw [hr,hr]
      exact g.separate e

variable [Fintype M] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype (Vertex V b)] [DecidableEq (Vertex V b)]

include hb in
theorem intersect (z : Word M → ℕ) :
    Seen (graph G H ha b) (left V b ∘ a) s n z ↔ Seen G a s n z ∧ Seen H b s n z := by
  constructor
  · intro e
    constructor
    · exact e.lift fun _ _ _ _ f =>
        ⟨f.pull (left V b) (fun _ _ h => Or.inl (map_adj_apply.mpr h)),fun _ => rfl⟩
    · exact e.lift fun _ _ _ _ f =>
        ⟨f.pull (right ha b) (fun _ _ h => Or.inr (map_adj_apply.mpr h)),fun i => by
          simp [Fold.pull,meet ha hb]⟩
  · rintro ⟨⟨A,i,j,f,hf,rfl⟩,u⟩
    rw [← hf,data_of_fold] at u
    obtain ⟨g,hg⟩ := (seen_named _).mp u
    obtain ⟨r,hr,_⟩ := combine ha hb f g (fun i => (hg i).symm)
    exact ⟨_,i,j,r,hf,same (fun i => hr (a i))⟩

end FracDenom.Paste
