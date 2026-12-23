/-
The two rows over each vertex need just one coloring and a choice of spare names.
-/
import FracDenom.TriplingConnect
import FracDenom.SeriesFold
import FracDenom.DoublingPrices

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}
variable {w : Test C} {i j : Row C}
variable {A : V → Test C → Bool → Finset Ω}

theorem on_palette (h : HasFold G k m) (s : R.card = m)
    (x : V) (p : N ⊆ R) (a : N.card = k) :
    ∃ B : Fold G Ω k, B.colors x = N ∧ ∀ y, B.colors y ⊆ R := by
  let e := Function.Embedding.subtype (· ∈ R)
  have b : (N.subtype (· ∈ R)).map e = N := subtype_map_of_mem fun _ i => p i
  obtain ⟨B,g⟩ := h.prescribe ((Fintype.card_coe R).trans s) x
    (show (N.subtype (· ∈ R)).card = k by rw [← card_map e,b,a])
  refine ⟨B.rename e,?_,?_⟩
  · change (B.colors x).map e = _
    rw [g,b]
  intro y o i
  obtain ⟨z,_,rfl⟩ := mem_map.mp i
  exact z.property

theorem spare (l : 3*k ≤ R.card) (a : N.card = k) (b : M.card = k) :
    ∃ D ⊆ R, D.card = k ∧ Disjoint D N ∧ Disjoint D M := by
  have h := card_union_le N M
  have g := card_le_card (show R ∩ (N ∪ M) ⊆ N ∪ M from inter_subset_right)
  have := card_sdiff_add_card_inter R (N ∪ M)
  obtain ⟨D,d,c⟩ := exists_subset_card_eq (by omega : k ≤ (R \ (N ∪ M)).card)
  have t : Disjoint D (N ∪ M) := Disjoint.mono_left d sdiff_disjoint
  exact ⟨D,d.trans sdiff_subset,c,Disjoint.mono_right subset_union_left t,
    Disjoint.mono_right subset_union_right t⟩

theorem buffers (h : HasFold G k (3*k+d)) (s : R.card = 3*k+d)
    (r : V) (p : N ⊆ R) (a : N.card = k) :
    ∃ B : V → Bool → Finset Ω, B r false = N ∧
      (∀ x u, B x u ⊆ R ∧ (B x u).card = k) ∧
      ∀ ⦃x y u v⦄, link G x y u v → Disjoint (B x u) (B y v) := by
  obtain ⟨F,g,t⟩ := on_palette h s r p a
  choose L l z b c using fun x =>
    spare (by omega : 3*k ≤ R.card) (F.size x) (F.size (Rings.parent G x))
  refine ⟨fun x u => if u then L x else F.colors x,g,?_,?_⟩
  · rintro x (_|_)
    · exact ⟨t x,F.size _⟩
    exact ⟨l x,z x⟩
  intro x y u v m
  cases u <;> cases v <;> simp only [link] at m
  · exact F.separate m
  · rcases m with rfl|⟨_,rfl⟩
    · exact (b _).symm
    exact (c _).symm
  rcases m with rfl|⟨_,rfl⟩
  · exact b _
  exact c _

end FracDenom.Tripling
