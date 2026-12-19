/-
Three shared edges give two routes between the terminals. Closing
one missing incidence shortens the effective distance by one step.
-/
import FracDenom.SwitchMetric

open Finset
namespace FracDenom.Switch
variable {Ω : Type} {s d : ℕ} {A B C : Finset Ω}

structure Spine (Ω : Type) (s : ℕ) where
  p : Finset Ω
  q : Finset Ω
  left : p.card = s
  right : q.card = s
  sep : Disjoint p q

def Spine.fits (E : Spine Ω s) (A : Finset Ω) := Disjoint A E.p ∧ Disjoint A E.q

def width (on : Bool) : ℕ := if on then 2 else 3

structure Pages (s : ℕ) (on : Bool) (Y B : Finset Ω) where
  t : Finset Ω
  u : Finset Ω
  r : Finset Ω
  tsize : t.card = s
  usize : u.card = s
  rsize : r.card = s
  l : Spine Ω s
  m : Spine Ω s
  h : Spine Ω s
  ly : l.fits Y
  lt : l.fits t
  lu : l.fits u
  mt : m.fits t
  mr : m.fits r
  hb : h.fits B
  hr : h.fits r
  hu : Disjoint u h.p
  switch : on = true → Disjoint u h.q

variable [DecidableEq Ω]

omit [DecidableEq Ω] in
lemma Spine.fits.mono {E : Spine Ω s} (h : E.fits A) (hs : B ⊆ A) : E.fits B :=
  ⟨h.1.mono_left hs,h.2.mono_left hs⟩

variable [Fintype Ω] (hn : Fintype.card Ω = 3*s+d)
include hn

lemma Spine.close {E : Spine Ω s} (hA : E.fits A) (hB : E.fits B) (hb : B.card = s) :
    Close A B d := by
  have hp : Disjoint (A ∪ B) (E.p ∪ E.q) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr hA,disjoint_union_right.mpr hB⟩
  have h := card_le_univ ((A ∪ B) ∪ (E.p ∪ E.q))
  rw [card_union_of_disjoint hp,card_union_of_disjoint E.sep,E.left,E.right,hn] at h
  have := card_sdiff_add_card A B
  unfold Close; omega

/-- A prescribed extra set can also avoid the first end of a spine. -/
lemma spare_spine (h : A.card ≤ s+d) (h' : A ⊆ C) (hc : C.card ≤ 2*s+d) :
    ∃ E : Spine Ω s, E.fits A ∧ Disjoint C E.p := by
  have h1 := card_sdiff_add_card_eq_card (subset_univ C)
  rw [card_univ,hn] at h1
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show s ≤ (univ \ C).card by omega)
  have h2 := card_sdiff_add_card_eq_card (subset_univ (A ∪ P))
  rw [card_univ,hn] at h2
  have := card_union_le A P
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq (show s ≤ (univ \ (A ∪ P)).card by omega)
  have hd : Disjoint C P := sdiff_disjoint.symm.mono_right hP
  have he : Disjoint (A ∪ P) Q := sdiff_disjoint.symm.mono_right hQ
  exact ⟨⟨P,Q,hp,hq,he.mono_left subset_union_right⟩,
    ⟨hd.mono_left h',he.mono_left subset_union_left⟩,hd⟩

lemma spine (ha : A.card = s) (hb : B.card = s) (h : Close A B d) :
    ∃ E : Spine Ω s, E.fits A ∧ E.fits B := by
  have hU := h.union hb
  obtain ⟨E,hE,-⟩ := spare_spine hn hU Subset.rfl (by omega)
  exact ⟨E,hE.mono subset_union_left,hE.mono subset_union_right⟩

variable {on : Bool} {Y : Finset Ω}

lemma Pages.close (P : Pages s on Y B) (hb : B.card = s) :
    Close Y B (width on * d) := by
  cases on
  · have h1 := Spine.close hn P.ly P.lt P.tsize
    have h2 := Spine.close hn P.mt P.mr P.rsize
    have h3 := Spine.close hn P.hr P.hb hb
    simpa only [width,Bool.false_eq_true,ite_false,show 3*d = d+d+d by omega] using
      ((h1.chain h2).chain h3)
  · have h1 := Spine.close hn P.ly P.lu P.usize
    have h2 := Spine.close hn (E := P.h) ⟨P.hu,P.switch rfl⟩ P.hb hb
    simpa [width,two_mul] using h1.chain h2

lemma Pages.make (hy : Y.card = s) (hb : B.card = s) (h : Close Y B (width on * d)) :
    Nonempty (Pages s on Y B) := by
  cases on
  · have h' : Close Y B (d+(d+d)) := by
      simpa only [width,Bool.false_eq_true,ite_false,show 3*d = d+(d+d) by omega] using h
    obtain ⟨T,ht,hyt,htb,hT⟩ := middle hy hb h'
    obtain ⟨R,hr,htr,hrb,hR⟩ := middle ht hb htb
    have hsub : R ∪ B ⊆ Y ∪ B := union_subset
      (hR.trans (union_subset hT subset_union_right)) subset_union_right
    obtain ⟨l,ly,lt⟩ := spine hn hy ht hyt
    obtain ⟨m,mt,mr⟩ := spine hn ht hr htr
    have := card_union_le Y B
    obtain ⟨e,he,hd⟩ := spare_spine hn (hrb.union hb) hsub (by omega)
    exact ⟨⟨T,Y,R,ht,hy,hr,l,m,e,ly,lt,ly,mt,mr,he.mono subset_union_right,
      he.mono subset_union_left,hd.mono_left subset_union_left,by simp⟩⟩
  · have h' : Close Y B (d+d) := by simpa [width,two_mul] using h
    obtain ⟨U,hu,hyu,hub,-⟩ := middle hy hb h'
    obtain ⟨l,ly,lu⟩ := spine hn hy hu hyu
    obtain ⟨e,eu,eb⟩ := spine hn hu hb hub
    exact ⟨⟨U,U,U,hu,hu,hu,l,l,e,ly,lu,lu,lu,lu,eb,eu,eu.1,fun _ => eu.2⟩⟩

omit hn in
lemma Pages.redundant (P : Pages s false Y B) (n : Fintype.card Ω = 3*s) :
    Disjoint P.u P.h.q := by
  have h1 := Spine.close (d := 0) n P.lu P.lt P.tsize
  have h2 := Spine.close (d := 0) n P.mt P.mr P.rsize
  rw [h1.eq P.usize P.tsize,h2.eq P.tsize P.rsize]
  exact P.hr.2

end FracDenom.Switch
