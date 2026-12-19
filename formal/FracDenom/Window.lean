/-
The ceiling window at a chosen list of distinct variables.
The price is one global bound on the deficits.
-/
import FracDenom.SoftPins
import FracDenom.BoardPolytope

set_option synthInstance.maxSize 10000
namespace FracDenom
open Direct SectorProg

def Window (s d : ℕ) (x : ℝ) (n : ℕ) := n ≤ ⌈x⌉₊ ∧ ⌈x⌉₊ ≤ n+d ∧ (x = s → n = s)

namespace Window

variable {s d n : ℕ} {x : ℝ}

theorem floor (hd : 0 < d) (hx : 0 ≤ x) : Window s d x ⌊x⌋₊ := by
  have ⟨hl,hh⟩ := (Near.floor hx).band hx
  exact ⟨hl,hh.trans (Nat.add_le_add_left hd _),by rintro rfl; simp⟩

theorem drop (hd : x ≤ d) (hs : x < s) : Window s d x 0 :=
  ⟨Nat.zero_le _,(Nat.ceil_le.mpr hd).trans (by omega),fun he => (hs.ne he).elim⟩

end Window

namespace Rounding
variable {U I : Type} [Fintype U] [DecidableEq U] {P : Count.Prog U}
    {s d : ℕ} {f : U → ℝ} {a : I → U} {n : I → ℕ}

theorem marked (h : P.Sol (s : ℝ) f) (hd : 0 < d) (ha : Function.Injective a)
    (hn : ∀ i, Window s d (f (a i)) (n i)) :
    Occurs (graph (sys P)) alpha (fun i => beta (wv (a i))) s (3*s+d) n := by
  classical
  let k := Function.extend a n (fun w => ⌊f w⌋₊)
  have he (i) : k (a i) = n i := ha.extend_apply _ _ _
  have h1 (w : U) : Window s d (f w) (k w) := by
    by_cases hx : ∃ i, a i = w
    · obtain ⟨i,rfl⟩ := hx
      rw [he]
      exact hn _
    · unfold k
      rw [Function.extend_apply' _ _ _ hx]
      exact Window.floor hd (h.2 w).1
  have hf (w) (hw : w ∈ P.fulls) : k w = s := (h1 w).2.2 (h.1.2.2.1 w hw)
  have hz (w) (hw : w ∈ P.zeros) : k w = 0 := by
    have he' := (h1 w).1
    simpa [h.1.2.2.2 w hw] using he'
  have hu : (unpinned P).Sol (s:ℝ) f :=
    ⟨⟨h.1.1,h.1.2.1,by simp [unpinned],by simp [unpinned]⟩,h.2⟩
  obtain ⟨Ω,i,j,g,hg,hk⟩ := window hu hd hf hz (fun w => ⟨(h1 w).1,(h1 w).2.1⟩)
  exact ⟨Ω,i,j,g,hg,fun r => (hk (a r)).trans (he r)⟩

theorem decode (P : Count.Prog U) (f : FracColoring (graph (sys P))) (hf : f.weight = 3) :
    P.Sol 1 (fun i => eventMass f.w {alpha} {beta (wv i)}) := by
  obtain ⟨Ω,_,p,σ,hm,he⟩ := (transfer_real (sys P)
    (fun w => eventMass f.w Sectors.markA (Sectors.markB w))).mp ⟨f,hf,fun w => rfl⟩
  simpa only [he,Sectors.markA,Sectors.markB,TableSystem.mark,Finset.image_singleton,
    alpha,beta] using SectorProg.sound P hm

end Rounding
end FracDenom
