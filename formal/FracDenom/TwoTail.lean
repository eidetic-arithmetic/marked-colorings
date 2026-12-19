/-
Moving a terminal outwards by one leaf replaces an overlap w by
any z for which w+z is between s minus the excess and s.
-/
import FracDenom.TwoAttach
import FracDenom.TwoSpan

open Finset SimpleGraph
namespace FracDenom.Two

variable {V Ω : Type} [DecidableEq Ω] [Fintype Ω] {G : SimpleGraph V} {i j : V}
    {s δ w z r l u : ℕ}

theorem append_list {A B : Finset Ω} (ha : A.card = s) (hb : B.card = s)
    (hn : Fintype.card Ω = 2*s+δ) (hw : (A ∩ B).card = w)
    (hl : w+z ≤ s) (hu : s ≤ w+z+δ) :
    ∃ C : Finset Ω, C.card = s ∧ Disjoint C A ∧ (C ∩ B).card = z := by
  have hd := distance A B
  have hx : Feasible (2*s+δ) s s (2*s) := by constructor <;> omega
  have hy : Feasible (2*s+δ) s s (2*s-2*z) := by constructor <;> omega
  obtain ⟨C,hc,hA,hB⟩ := regions A B ha hb hw hn hx hy (by omega) (by omega) (by omega) (by omega)
  have he := distance A C
  have hf := distance B C
  refine ⟨C,hc,?_,?_⟩
  · rw [disjoint_comm,disjoint_iff_inter_eq_empty,← card_eq_zero]; omega
  · rw [inter_comm]; omega

theorem move :
    pairCount (leaf G i) none (some j) s (2*s+δ) z ↔
      ∃ w, pairCount G i j s (2*s+δ) w ∧ w+z ≤ s ∧ s ≤ w+z+δ := by
  constructor
  · rintro ⟨Ω,t,d,f,hn,hz⟩
    let A := f.colors (some i)
    let B := f.colors (some j)
    let C := f.colors none
    have ha : A.card = s := f.size _
    have hb : B.card = s := f.size _
    have hc : C.card = s := f.size _
    have he : (C ∩ A).card = 0 := f.joint_zero.mpr (f.separate (tip.mpr rfl))
    have hf : (C ∩ B).card = z := hz ()
    have h₁ := distance A B
    have h₂ := distance C B
    have h₃ := distance C A
    have h₄ := triangle C B A
    rw [comm B A] at h₄
    have h₅ := perimeter C A B
    exact ⟨(A ∩ B).card,⟨Ω,t,d,f.pull some (fun _ _ e => old.mpr e),hn,fun _ => rfl⟩,by omega⟩
  · rintro ⟨w,⟨Ω,t,d,f,hn,hw⟩,hl,hu⟩
    obtain ⟨C,hc,he,hz⟩ := append_list (f.size i) (f.size j) hn
      (show (f.colors i ∩ f.colors j).card = w from hw ()) hl hu
    let g : Fold (leaf G i) Ω s := {
      colors := fun x => match x with
        | none => C
        | some v => f.colors v
      size := by rintro (_|v); exact hc; exact f.size _
      separate := by
        rintro (_|v) (_|u) h
        · exact (h.ne rfl).elim
        · obtain rfl := tip.mp h; exact he
        · obtain rfl := at_tip.mp h; exact he.symm
        · exact f.separate (old.mp h) }
    exact ⟨Ω,t,d,g,hn,fun _ => hz⟩

theorem Ends.move (h : Ends G i j r l u) (hu : u < r) :
    Ends (leaf G i) none (some j) r (r-u-1) (r-l) := by
  have := (h.bound _ h.high).1
  constructor
  · exact Two.move.mpr ⟨u,h.high,by omega⟩
  · exact Two.move.mpr ⟨l,h.low,by omega⟩
  · intro z hz
    obtain ⟨w,hw,ha,hb⟩ := Two.move.mp hz
    have := h.bound w hw
    omega

theorem First.move (h : First G r) (e : Ends G i j r l u) (hu : u < r) :
    First (leaf G i) r := by
  constructor
  · obtain ⟨x,p,hp⟩ := h.1
    exact ⟨_,p.map (embed _ i),by simpa using hp⟩
  · rintro m ⟨x,p,hp⟩
    have := (necessary (δ := 1) (e.move hu).low).2.1 p hp
    simpa using this

end FracDenom.Two
