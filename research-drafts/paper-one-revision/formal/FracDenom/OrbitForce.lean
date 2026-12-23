/-
A subset of a star is within one position of its trace. Winding recovers every missing value.
-/
import FracDenom.OrbitIdeal

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}
variable {S T U : Finset (Color p)}
variable {R : Site p → Finset (Color p)} {r : ℕ}

def Limited (R : Site p → Finset (Color p)) (x : Color p) :=
  ∀ i y, y ∈ R i → x ∈ arc p.m y

theorem Close.sub {A B : Finset (Site p)} (a : Rich A) (b : Rich B)
    (hs : A ⊆ B) : Close A B := by
  have h₁ := a.many
  have h₂ := b.clear.bound p.left.den
  rcases eq_or_ne A B with rfl|hn
  · exact ⟨0,fun _ _ _ => Iff.rfl⟩
  obtain ⟨j,hj⟩ := Finset.sdiff_nonempty.mpr (show ¬B ⊆ A from fun hb => hn (Subset.antisymm hs hb))
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hj
  have he : A = B.erase j := eq_of_subset_of_card_le
    (fun i hi => mem_erase.mpr ⟨fun e => ha (e ▸ hi),hs hi⟩)
    (by rw [card_erase_of_mem hb]; omega)
  exact ⟨j,fun i hi _ => by rw [he,mem_erase,and_iff_right hi]⟩

theorem lap_end (R : Site p → Finset (Color p)) (r : ℕ) :
    race R r (p.q*p.n) = race R r 0 := by
  rw [race,race,add_zero,funext (closed p r)]

theorem Rows.force (a : Rows R) (f : Limited R x) :
    ∀ i y, y ∈ R i ↔ x ∈ arc p.m y := by
  have b := star_rows x
  obtain ⟨r,hr⟩ := fixed_loop b
  have he := (a.motion r).parallel (b.motion r) (fun z => Close.sub
    ((a.motion r).rich z) ((b.motion r).rich z) (fun i hi =>
      sees.mpr (window.mpr (f _ _ (sees.mp hi))))) (lap_end R r) (lap_end _ r)
  obtain ⟨y,hy⟩ := a.common (ne_of_eq_of_ne he hr)
  have hv : y = x := determine (fun z hz => f 0 z ((hy 0 z).mpr hz))
  exact hv ▸ hy

end FracDenom.Orbit
