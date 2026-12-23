/-
Low exchanges preserve disjoint labels and permute the labels inside the exchanged set.
-/
import FracDenom.WitnessRecover

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


theorem Low.away (p : Low L W m f) (q : Low L W m (flip f S i j)) (d : Disjoint S T) :
    tag W (flip f S i j) T = tag W f T := by
  obtain ⟨r,hr,hs⟩ := third p.size i j
  apply recover p.size r
  intro s h
  have e : mix (flip f S i j) T s r = mix f T s r := by
    funext x
    by_cases hx : x ∈ T
    · have hn : x ∉ S := fun h' => Finset.disjoint_left.mp d h' hx
      simp [mix,flip,turn_apply,hx,hn]
    simp [mix,flip,turn_apply,hx,Equiv.swap_apply_of_ne_of_ne hr hs]
  rw [q.hit T h,p.hit T h,e]

theorem Low.inside (p : Low L W m f) (q : Low L W m (flip f S i j)) (d : T ⊆ S) :
    tag W (flip f S i j) T = (tag W f T).map (Equiv.swap i j) := by
  obtain ⟨r,hr,hs⟩ := third p.size i j
  have fix := Equiv.swap_apply_of_ne_of_ne hr hs
  apply recover p.size r
  intro s h
  have e : mix (flip f S i j) T s r = mix f T (Equiv.swap i j s) r := by
    funext x
    by_cases hx : x ∈ T
    · simp [mix,flip,turn_apply,hx,d hx]
    simp [mix,flip,turn_apply,hx,fix]
  have hn : Equiv.swap i j s ≠ r := by
    exact fun h' => h ((Equiv.swap i j).injective (h'.trans fix.symm))
  rw [q.hit T h,e,← p.hit T hn]
  cases tag W f T with
  | none => simp [Hit]
  | some u =>
    have h₁ : Equiv.swap i j u = r ↔ u = r := by
      exact ⟨fun h' => (Equiv.swap i j).injective (h'.trans fix.symm),fun h' => h' ▸ fix⟩
    have h₂ : u = Equiv.swap i j s ↔ Equiv.swap i j u = s := by
      rw [← (Equiv.swap i j).injective.eq_iff (a := u), Equiv.swap_apply_self]
    simp only [Hit,Option.map_some,Option.some.injEq,h₁,h₂]

end FracDenom.Witness
