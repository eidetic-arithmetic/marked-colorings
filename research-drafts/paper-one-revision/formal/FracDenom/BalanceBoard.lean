/-
The vertices of a partial decomposition are the actual points.
A common bag permits a segment. This deals with the drawing and
width requirements in one induction.
-/
import FracDenom.BalanceTrace
import FracDenom.SeamBags

noncomputable section
open Finset
namespace FracDenom.Balance
open PlanarEmbed
open Seam (Bags)

def Clean (B : Bags Point 3) :=
  ∀ ⦃p q r s⦄, B.Holds p q → B.Holds r s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
    Disjoint (ClosedSeg p q) (ClosedSeg r s)

def Robust (B : Bags Point 3) :=
  ∀ (z : Point) (P : Point → Prop),
    (∀ x y, x ≠ z → y ≠ z → B.Holds x y → (P x ↔ P y)) →
    ∀ x y, x ≠ z → y ≠ z → B.Holds x x → B.Holds y y → (P x ↔ P y)

structure Board where
  D : Bags Point 3
  pts : Finset Point
  mem : ∀ p, p ∈ pts ↔ D.Holds p p
  flat : Clean D
  strong : Robust D

variable {x y z p q r s w : Point} {B C D : Board} {f : Face x y z}

def Board.touches (B : Board) (p : Point) :=
  ∃ x y, B.D.Holds x y ∧ p ∈ ClosedSeg x y

def Board.Inc (B C : Board) := ∀ i, ∃ j, C.D.bag j = B.D.bag i

theorem Board.Inc.refl (B : Board) : B.Inc B := fun i => ⟨i,rfl⟩

theorem Board.Inc.trans (h : B.Inc C) (g : C.Inc D) : B.Inc D := by
  intro i
  obtain ⟨j,hj⟩ := h i
  obtain ⟨l,hl⟩ := g j
  exact ⟨l,hl.trans hj⟩

theorem Board.Inc.keep (h : B.Inc C) : B.D.Keeps C.D := by
  rintro x y ⟨i,hx,hy⟩
  obtain ⟨j,hj⟩ := h i
  exact ⟨j,hj.symm ▸ hx,hj.symm ▸ hy⟩

theorem Board.Inc.subset (h : B.Inc C) : B.pts ⊆ C.pts := fun x hx =>
  (C.mem x).mpr (h.keep ((B.mem x).mp hx))

theorem Board.in_trace (h : p ∈ B.pts) : B.touches p :=
  ⟨p,p,(B.mem p).mp h,0,le_rfl,by norm_num,by simp [segPoint]⟩

structure Open (B : Board) (f : Face x y z) : Prop where
  bag : ∃ i, x ∈ B.D.bag i ∧ y ∈ B.D.bag i ∧ z ∈ B.D.bag i
  clear : ∀ ⦃w⦄, B.touches w → ¬ f.inner w

def Inside (f : Face x y z) (B C : Board) :=
  ∀ ⦃w⦄, C.touches w → B.touches w ∨ f.inner w

theorem Inside.trans (h : Inside f B C) (g : Inside f C D) : Inside f B D :=
  fun _ t => (g t).elim (fun u => h u) Or.inr

theorem Inside.other {a b c : Point} {g : Face a b c} (h : Inside f B C)
    (hi : B.Inc C) (ho : Open B g) (hd : ∀ ⦃p⦄, f.inner p → g.inner p → False) :
    Open C g := by
  obtain ⟨i,h₁,h₂,h₃⟩ := ho.bag
  obtain ⟨j,hj⟩ := hi i
  refine ⟨⟨j,by rw [hj]; exact ⟨h₁,h₂,h₃⟩⟩,fun p hp he => ?_⟩
  exact (h hp).elim (fun s => ho.clear s he) (fun u => hd u he)

namespace Open

theorem swap (h : Open B f) : Open B f.swap := by
  obtain ⟨i,hx,hy,hz⟩ := h.bag
  exact ⟨⟨i,hy,hx,hz⟩,fun _ g t => h.clear g (f.swap_inner.mp t)⟩

theorem turn (h : Open B f) : Open B f.turn := by
  obtain ⟨i,hx,hy,hz⟩ := h.bag
  exact ⟨⟨i,hx,hz,hy⟩,fun _ g t => h.clear g (f.turn_inner.mp t)⟩

theorem holds (h : Open B f) (hp : corner x y z p) (hq : corner x y z q) : B.D.Holds p q := by
  obtain ⟨i,hx,hy,hz⟩ := h.bag
  refine ⟨i,?_,?_⟩
  · rcases hp with rfl|rfl|rfl <;> assumption
  rcases hq with rfl|rfl|rfl <;> assumption

theorem corners (h : Open B f) (hp : corner x y z p) : p ∈ B.pts :=
  (B.mem p).mpr (h.holds hp hp)

theorem left (h : Open B f) : x ∈ B.pts := h.corners (.inl rfl)
theorem mid (h : Open B f) : y ∈ B.pts := h.corners (.inr (.inl rfl))
theorem right (h : Open B f) : z ∈ B.pts := h.corners (.inr (.inr rfl))

theorem fresh (h : Open B f) : center x y z ∉ B.pts :=
  fun hc => h.clear (Board.in_trace hc) f.center_in

end Open

theorem begin_at (f : Face x y z) :
    ∃ B : Board, Open B f ∧ B.pts = {x,y,z} ∧
    ∀ ⦃a b⦄, B.D.Holds a b → corner x y z a ∧ corner x y z b := by
  let S : Finset Point := {x,y,z}
  let D := Bags.single S (t := 3) (by
    have h := card_insert_le x ({y,z} : Finset Point)
    have k := card_insert_le y ({z} : Finset Point)
    change (insert x (insert y ({z} : Finset Point))).card ≤ _
    rw [card_singleton] at k; omega)
  have H (a b) : D.Holds a b ↔ a ∈ S ∧ b ∈ S :=
    ⟨fun ⟨_,g⟩ => g,fun h => ⟨(),h⟩⟩
  have he : ∀ ⦃a b⦄, D.Holds a b → corner x y z a ∧ corner x y z b := by
    intro a b h
    simpa [corner,S] using (H a b).mp h
  have hD : Clean D := fun _ _ _ _ h g =>
    f.separate (he h).1 (he h).2 (he g).1 (he g).2
  have hR : Robust D := fun _ _ step a b ha hb ea eb =>
    step _ _ ha hb ((H a b).mpr ⟨((H a a).mp ea).1,((H b b).mp eb).1⟩)
  let A : Board := ⟨D,S,fun p => by rw [H,and_self],hD,hR⟩
  refine ⟨A,⟨⟨(),?_⟩,?_⟩,rfl,he⟩
  · change x ∈ S ∧ y ∈ S ∧ z ∈ S
    simp [S]
  rintro p ⟨a,b,h,g⟩
  exact f.side (he h).1 (he h).2 g

end FracDenom.Balance
