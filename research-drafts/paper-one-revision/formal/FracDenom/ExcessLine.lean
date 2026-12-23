/-
The scalar test for a prescribed walk between two lists, with
no change of alphabet even for walks of length zero or one.
-/
import FracDenom.ExcessCore
import FracDenom.LadderRead

open SimpleGraph Finset
namespace FracDenom.Excess
open Ladder (Trip)

abbrev State (Ω : Type) (k : ℕ) := {A : Finset Ω // A.card = k}

variable {V Ω : Type} {k n d r : ℕ} [Fintype Ω] [DecidableEq Ω]
    {S : Finset V} {G : SimpleGraph V}

def apart (A B : State Ω k) := Disjoint A.val B.val

omit [Fintype Ω] [DecidableEq Ω] in
theorem sym (A B : State Ω k) (h : apart A B) : apart B A := Disjoint.symm h

theorem total (hn : Fintype.card Ω = 2*k+d) (A : State Ω k) : ∃ B, apart A B := by
  have h := card_sdiff_add_card_eq_card (subset_univ A.val)
  rw [card_univ,hn,A.property] at h
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show k ≤ (univ \ A.val).card by omega)
  exact ⟨⟨B,hc⟩,disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx)⟩

def charge (n : ℕ) (A B : Finset Ω) : ℕ :=
  if n%2 = 0 then (A \ B).card else (A ∩ B).card

omit [Fintype Ω] [DecidableEq Ω] in
theorem lift_trip (A B : State Ω k) (p : Trip (Ladder.Link k) n A.val B.val) :
    Trip apart n A B := by
  obtain ⟨f,hf,hg,hs,he⟩ := Ladder.line_data p A.property
  let F (i : ℕ) : State Ω k := ⟨f (min i n),hs _ (min_le_right ..)⟩
  refine ⟨F,Subtype.ext (by simp [F,hf]),Subtype.ext (by simp [F,hg]),?_⟩
  intro i hi
  simpa [apart,F,min_eq_left hi.le,min_eq_left (show i+1 ≤ n from hi)] using he i hi

theorem criterion (hn : Fintype.card Ω = 2*k+d) (A B : State Ω k) :
    Trip apart n A B ↔ charge n A.val B.val ≤ n/2*d := by
  have h := card_sdiff_add_card_inter A.val B.val
  rw [A.property] at h
  unfold charge
  constructor
  · rintro ⟨f,hf,hg,he⟩
    let H : SimpleGraph ℕ := {
      Adj i j := i ≠ j ∧ apart (f i) (f j)
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1,sym _ _ h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
    let F : Fold H Ω k := ⟨fun i => (f i).val,fun i => (f i).property,fun _ _ h => h.2⟩
    obtain ⟨p,hp⟩ := Ladder.along (m := n) (G := H) id (fun i hi => ⟨by simp,he i hi⟩)
    have hw := Two.necessary (G := H) (i := 0) (j := n) (s := k) (δ := d)
      (z := (A.val ∩ B.val).card) ⟨Ω,inferInstance,inferInstance,F,hn,fun _ => by simp [Fold.joint,F,hf,hg,Direct.single]⟩
    split
    · have := hw.2.2.1 p (r := n/2) (by omega)
      omega
    exact hw.2.2.2 p (by omega)
  · intro hj
    apply lift_trip
    split at hj
    · have he : n = 2*(n/2) := by omega
      rw [he]
      exact Ladder.even_line hn A.property B.property (by omega)
    have he : n = 2*(n/2)+1 := by omega
    rw [he]
    exact Ladder.odd_line hn A.property B.property hj

namespace Core

variable (C : Core G S r)

def src (i : C.links) : C.sites := ⟨i.val.x,(C.inside _ i.property).1⟩
def dst (i : C.links) : C.sites := ⟨i.val.y,(C.inside _ i.property).2⟩
def len (i : C.links) := i.val.len

abbrev Lists (W Ω : Type) (k : ℕ) := Fold (⊥ : SimpleGraph W) Ω k

def Fits (d : ℕ) (F : Lists C.sites Ω k) :=
  ∀ i, charge (C.len i) (F.colors (C.src i)) (F.colors (C.dst i)) ≤ C.len i / 2 * d

def retain (F : Fold G Ω k) : Lists C.sites Ω k :=
  F.pull Subtype.val (fun _ _ h => False.elim h)

theorem read (hn : Fintype.card Ω = 2*k+d) (F : Fold G Ω k) : C.Fits d (C.retain F) := by
  let X (v) : State Ω k := ⟨F.colors v,F.size v⟩
  have hg := (C.represents _ apart sym (total hn) X).mpr ⟨X,fun _ _ e => F.separate e,fun _ _ => rfl⟩
  intro i
  exact (criterion hn (X i.val.x) (X i.val.y)).mp (hg _ i.property)

theorem fill (hn : Fintype.card Ω = 2*k+d) (F : Lists C.sites Ω k)
    (hf : C.Fits d F) (o : C.sites) :
    ∃ Y : Fold G Ω k, ∀ i : C.sites, Y.colors i.val = F.colors i := by
  classical
  let a (v) : C.sites := if h : v ∈ C.sites then ⟨v,h⟩ else o
  have ha (i : C.sites) : a i.val = i := by simp [a,i.property]
  let X (v) : State Ω k := ⟨F.colors (a v),F.size _⟩
  have hg : Good apart C.links X := by
    intro l hl
    rw [criterion hn]
    have h := hf ⟨l,hl⟩
    have ex : a l.x = C.src ⟨l,hl⟩ := ha (C.src ⟨l,hl⟩)
    have ey : a l.y = C.dst ⟨l,hl⟩ := ha (C.dst ⟨l,hl⟩)
    simpa only [X,ex,ey,len] using h
  obtain ⟨Y,hy,hs⟩ := (C.represents _ apart sym (total hn) X).mp hg
  refine ⟨⟨fun v => (Y v).val,fun v => (Y v).property,fun _ _ e => hy e⟩,fun i => ?_⟩
  change (Y i.val).val = _
  rw [hs i.val i.property]
  simp only [X,ha]

end Core
end FracDenom.Excess
