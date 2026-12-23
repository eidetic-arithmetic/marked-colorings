/-
Only one band is needed. At equality every gate reads it as an
identification. Above equality one disjoint pair suffices globally.
Rows passing the tests have no horizon restriction.
-/
import FracDenom.SharedBridge

open SimpleGraph Finset Classical
namespace FracDenom.Shared.Bridge
open Rings Distant

variable {V U W M Ω : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Fintype Ω] [DecidableEq Ω] {p k g L d c s : ℕ}
    (R : Bridge V U W M p k g L d c) (T : Finset (M × M))

theorem send (hn : p*s ≤ k*Fintype.card Ω) (X : M → Finset Ω) (hx : ∀ i, (X i).card = s)
    (v : Fold R.H Ω s) (hd : Pass T X ∨ Disjoint (v.colors (R.b false)) (v.colors (R.b true))) :
    ∃ f : Fold (R.run T) Ω s, ∀ i, f.colors (R.mark i) = X i := by
  obtain ⟨q,hq,hx'⟩ := R.A.send T hn (v.colors ∘ R.b) (fun _ => v.size _) X hx hd
  obtain ⟨u,hu⟩ := R.B.extend _ hn q
  obtain ⟨f,hf,_⟩ := Paste.combine R.inj R.apart u v
    (fun i => (hu (.inl i)).symm.trans (hq i))
  exact ⟨f,fun i => (hf _).trans ((hu _).symm.trans (hx' i))⟩

theorem release (hs : 0 < s) (hl : s ≤ k*L) (h : Ratio p k) (hn : p*s < k*Fintype.card Ω)
    (X : M → Finset Ω) (hx : ∀ i, (X i).card = s) :
    ∃ f : Fold (R.run T) Ω s, ∀ i, f.colors (R.mark i) = X i := by
  obtain ⟨A,B,ha,hb,hd⟩ := two_sets ((double_le h s).trans ((rounded h.den).mpr hn.le))
  obtain ⟨v,h₁,h₂⟩ := unit_free R.band hs hl ((extra_iff h).mpr hn) A B ha hb
  exact R.send T hn.le X hx v (Or.inr (by rwa [h₁,h₂]))

theorem keep (hl : 0 < L) (h : Ratio p k) (hn : p*s ≤ k*Fintype.card Ω)
    (X : M → Finset Ω) (hx : ∀ i, (X i).card = s) (he : Pass T X) :
    ∃ f : Fold (R.run T) Ω s, ∀ i, f.colors (R.mark i) = X i := by
  obtain ⟨A,_,ha,_,_⟩ := two_sets ((double_le h s).trans ((rounded h.den).mpr hn))
  obtain ⟨v,_,_⟩ := unit_fill h R.band hl hn A ha
  exact R.send T hn X hx v (Or.inl he)

theorem read (h : Ratio p k) (f : Fold (R.run T) Ω s) :
    p*s < k*Fintype.card Ω ∨
      (p*s = k*Fintype.card Ω ∧ Pass T (f.colors ∘ R.mark)) := by
  let v := f.pull (Paste.right R.inj R.b) (fun _ _ e => Or.inr (map_adj_apply.mpr e))
  have hn := (rounded h.den).mp (R.band.floor (s := s) (n := Fintype.card Ω)
    ⟨_,inferInstance,rfl,⟨v⟩⟩)
  rcases hn.eq_or_lt with he|he
  · right; refine ⟨he,?_⟩
    obtain ⟨t,rfl,hv⟩ := grid_eq h he
    let u := f.pull (Paste.left _ R.b) (fun _ _ e => Or.inl (map_adj_apply.mpr e))
    obtain ⟨q,hq⟩ := R.B.back (R.A.run T) hv u
    have hy : u.colors (R.feed false) = u.colors (R.feed true) := by
      have hy := unit_equal R.band v hv
      simp only [v,Fold.pull,Paste.meet R.inj R.apart] at hy
      exact hy
    have hu : q.colors (.inl false) = q.colors (.inl true) :=
      (hq _).symm.trans (hy.trans (hq _))
    have hp := R.A.read T he q hu
    intro e h'
    change Disjoint (u.colors (R.B.tip (R.A.row e.1 none)))
      (u.colors (R.B.tip (R.A.row e.2 none)))
    rw [hq,hq]
    exact hp e h'
  · exact Or.inl he

theorem named (h : Ratio p k) (hs : 0 < s)
    (X : M → Finset Ω) (hx : ∀ i, (X i).card = s)
    (hl : p*s < k*Fintype.card Ω → s ≤ k*L) (hp : 0 < L) :
    (∃ f : Fold (R.run T) Ω s, ∀ i, f.colors (R.mark i) = X i) ↔
    p*s < k*Fintype.card Ω ∨ (p*s = k*Fintype.card Ω ∧ Pass T X) := by
  constructor
  · rintro ⟨f,hf⟩
    have he : f.colors ∘ R.mark = X := funext hf
    rw [← he]
    exact R.read T h f
  · rintro (hn|⟨hn,he⟩)
    · exact R.release T hs (hl hn) h hn X hx
    · exact R.keep T hp h hn.le X hx he

end FracDenom.Shared.Bridge
