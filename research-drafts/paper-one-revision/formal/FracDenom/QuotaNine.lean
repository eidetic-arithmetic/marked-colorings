/-
The three generators excluded by independent interval tests.
The hidden arithmetic pays for three separate rounded counts.
-/
import FracDenom.QuotaGraph
import FracDenom.QuotaSum
import FracDenom.GapNine

open SimpleGraph
namespace FracDenom.Quota
open Rounded

variable {m N : ℕ}

theorem realize (D : Band) (T : List (List Rate)) (hm : 0 < m) (h : allFit T m)
    (hn : 63+175*(62+180*D.bits+space T) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Display G a b D (allFit T) :=
  install D (family T) ⟨m,hm,fun j L e => fits_mul (h L e) j⟩ hn

def triple : List Rate :=
  [⟨2,1,by decide,by decide⟩,⟨4,1,by decide,by decide⟩,⟨7,1,by decide,by decide⟩]

def three (m : ℕ) := ∃ a b c : ℕ, m = 4*a + 6*b + 7*c

theorem three_iff (m : ℕ) : fits triple m ↔ three m := by
  constructor
  · intro h
    simp only [fits,total,triple,height] at h
    by_cases e : m % 4 = 0
    · exact ⟨m/4,0,0,by omega⟩
    by_cases e' : m % 4 = 1
    · exact ⟨(m-13)/4,1,1,by omega⟩
    by_cases d : m % 4 = 2
    · exact ⟨(m-6)/4,1,0,by omega⟩
    exact ⟨(m-7)/4,0,1,by omega⟩
  rintro ⟨a,b,c,rfl⟩
  have h₄ : fits triple 4 := by simp [fits,total,triple,height]
  have h₆ : fits triple 6 := by simp [fits,total,triple,height]
  have h₇ : fits triple 7 := by simp [fits,total,triple,height]
  exact fits_add (fits_add (fits_mul h₄ a) (fits_mul h₆ b)) (fits_mul h₇ c)

theorem three_gate : Gate three 704 := by
  rw [show three = fits triple by funext m; exact propext (three_iff m).symm]
  exact (sum_gate triple).grow (by decide)

theorem three_graph (D : Band) (hn : 134113 + 31500*D.bits ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Display G a b D three :=
  install D three_gate ⟨4,by decide,fun j => ⟨j,0,0,by simp⟩⟩ (by omega)

theorem strict (hn : 134113 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Display G a b free three ∧
      (∀ m, TightFold G (3*m) ↔ three m) ∧
      ¬ ∃ L, ∀ m, TightFold G (3*m) ↔ Fits L m := by
  obtain ⟨G,a,b,h⟩ := three_graph free (N := N) (by simpa [free,Band.bits] using hn)
  have e (m) : TightFold G (3*m) ↔ three m := by
    rw [h.orders]
    constructor
    · rintro ⟨k,eq,_,f⟩
      rwa [show m = k by omega]
    exact fun f => ⟨m,rfl,free_fits m,f⟩
  refine ⟨G,a,b,h,e,?_⟩
  rintro ⟨L,f⟩
  have l (m) := (e m).symm.trans (f m)
  exact missing_nine ((l 9).mpr (nine ((l 4).mp ⟨1,0,0,rfl⟩)
    ((l 6).mp ⟨0,1,0,rfl⟩) ((l 7).mp ⟨0,0,1,rfl⟩)))

end FracDenom.Quota
