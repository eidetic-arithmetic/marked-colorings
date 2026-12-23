/-
Adding one oriented pair to the edge list implements the corresponding single edge.
-/
import FracDenom.KeyboardBuild

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed

theorem extend_drawing {E : List (V × V)} {he : ∀ t, (t,t) ∉ E}
    {hn : ∀ t, (t,t) ∉ (a,b)::E} (d : a ≠ b) :
    drawing ((a,b)::E) hn = drawing E he ⊔ edge a b := by
  ext x y
  constructor
  · rintro (h|h)
    · rcases List.mem_cons.mp h with z|z
      · cases z; exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,d⟩)
      exact .inl (.inl z)
    rcases List.mem_cons.mp h with z|z
    · cases z; exact .inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,d.symm⟩)
    exact .inl (.inr z)
  rintro ((h|h)|h)
  · exact .inl (List.mem_cons_of_mem _ h)
  · exact .inr (List.mem_cons_of_mem _ h)
  rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (List.mem_cons_self ..)
  · exact .inr (List.mem_cons_self ..)

end FracDenom.Keyboard
