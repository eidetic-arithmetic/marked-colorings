/-
For every graph and every amount of excess, the switch takes the
closed neighborhood of a prescribed radius in the set of counts.
-/
import FracDenom.SwitchGraph
import FracDenom.FirstSeparation

open Finset SimpleGraph

namespace FracDenom.Switch
variable {V Ω : Type} {G : SimpleGraph V} {a y : V} {on : Bool} {s d z : ℕ}

def atTile (f : Fold (graph G y on) Ω s) :=
  f.pull (pin y) (fun _ _ h => (localMap G y on).map_adj h)

def restrict (f : Fold (graph G y on) Ω s) :=
  f.pull Sum.inl (fun _ _ h => (old G y on).map_adj h)

def extend (f : Fold G Ω s) (g : Fold (tile on) Ω s) (he : g.colors none = f.colors y) :
    Fold (graph G y on) Ω s :=
  let C : Vertex V → Finset Ω := Sum.elim f.colors (fun i => g.colors (some i))
  have hp : ∀ i, C (pin y i) = g.colors i := by
    rintro (_|i)
    · exact he.symm
    · rfl
  ⟨C,by rintro (x|i); exact f.size x; exact g.size (some i),by
    rintro x w (⟨i,j,h,rfl,rfl⟩ | ⟨i,j,h,rfl,rfl⟩)
    · exact f.separate h
    · rw [hp,hp]; exact g.separate h⟩

variable [Fintype Ω] [DecidableEq Ω]

lemma tight_disjoint (hn : Fintype.card Ω = 3*s) (f : Fold (graph G y false) Ω s) :
    Disjoint (f.colors left) (f.colors right) :=
  (read (atTile f)).redundant hn

lemma close (hn : Fintype.card Ω = 3*s+d) (f : Fold (graph G y on) Ω s) :
    Close (f.colors (.inl y)) (f.colors mark) (width on*d) :=
  Pages.close hn (read (atTile f)) (f.size mark)

lemma write (hn : Fintype.card Ω = 3*s+d) (f : Fold G Ω s) {B : Finset Ω}
    (hb : B.card = s) (h : Close (f.colors y) B (width on*d)) :
    ∃ g : Fold (graph G y on) Ω s, (∀ x, g.colors (.inl x) = f.colors x) ∧
      g.colors mark = B := by
  obtain ⟨P⟩ := Pages.make hn (f.size y) hb h
  exact ⟨extend f (P.write (f.size y) hb) rfl,fun _ => rfl,rfl⟩

theorem neighborhood :
    pairCount (graph G y on) (.inl a) mark s (3*s+d) z ↔
      z ≤ s ∧ ∃ w, pairCount G a y s (3*s+d) w ∧ w ≤ z + width on*d ∧ z ≤ w + width on*d := by
  constructor
  · rintro ⟨Ω,i,j,f,hn,hz⟩
    have hc := close hn f
    have h := hc.loss (f.colors (.inl a))
    have h' := (hc.symm (f.size _) (f.size _)).loss (f.colors (.inl a))
    have he : f.joint (.inl a) mark = z := hz ()
    rw [← he]
    exact ⟨f.joint_le _ _,_,⟨Ω,i,j,restrict f,hn,fun _ => rfl⟩,h,h'⟩
  · rintro ⟨hz,w,⟨Ω,i,j,f,hn,hw⟩,hl,hu⟩
    have he : (f.colors y ∩ f.colors a).card = w := by
      rw [inter_comm]; exact hw ()
    rw [← he] at hl hu
    obtain ⟨B,hb,he',hc⟩ := adjust (f.size _) (f.size _) (by omega) hz hl hu
    obtain ⟨g,hg,hB⟩ := write hn f hb hc
    refine ⟨Ω,i,j,g,hn,fun _ => ?_⟩
    change (g.colors (.inl a) ∩ g.colors mark).card = z
    rw [hg,hB,inter_comm,he']

theorem separate_iff :
    pairCount (graph G y on) (.inl a) mark s (3*s+d) 0 ↔
      ∃ w ≤ width on*d, pairCount G a y s (3*s+d) w := by
  rw [neighborhood]
  simp [and_comm]

theorem tight_iff :
    pairCount (graph G y on) (.inl a) mark s (3*s) z ↔ pairCount G a y s (3*s) z := by
  rw [← add_zero (3*s),neighborhood]
  simp only [mul_zero,add_zero]
  constructor
  · rintro ⟨-,w,h,h1,h2⟩
    rwa [h1.antisymm h2] at h
  · exact fun h => ⟨Occurs.bounded h (),z,h,le_rfl,le_rfl⟩

end FracDenom.Switch
