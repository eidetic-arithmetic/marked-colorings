/-
Realizing a relation at a single budget. A frame keeps the
attachment sites distinct and far apart. A test reads its
relation on one slice and is unrestricted on every other
slice above the specified price floor.
-/
import FracDenom.TableDistance
import FracDenom.CriticalFinal

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Girth
variable {I J V : Type} {G : SimpleGraph V} {a : I → V}
    {f : ℕ → ℕ} {s n t g d : ℕ}

def Supports (G : SimpleGraph V) (a : I → V) (X : I → Palette n s) : Prop :=
  ∃ u : Fold G (Fin n) s, ∀ i, u.colors (a i) = (X i).val

def Floor (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ ⦃s n⦄, HasFold G s n → f s ≤ n

structure Frame (G : SimpleGraph V) (a : I → V) (g d : ℕ) : Prop where
  connected : G.Connected
  degree : DegLE G d
  girth : (g+1:ℕ) ≤ G.egirth
  far : ∀ i j, i ≠ j → Far G (g+1) (a i) (a j)

structure Test (G : SimpleGraph V) (a : I → V) (f : ℕ → ℕ) (t : ℕ)
    (R : (I → Palette (f t) t) → Prop) : Prop where
  atPrice : ∀ X, Supports G a X ↔ R X
  other : ∀ ⦃s n⦄, f s ≤ n → (s ≠ t ∨ f s < n) →
    ∀ X : I → Palette n s, Supports G a X

def Viable (f : ℕ → ℕ) (t : ℕ) (R : (I → Palette (f t) t) → Prop) :=
  ∃ d A B : ℕ, ∀ g : ℕ,
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ A*B^g ∧ Floor G f ∧ Test G a f t R

theorem Frame.inject (h : Frame G a g d) : Function.Injective a :=
  fun i j e => by_contra (fun hn => (h.far i j hn).ne (Nat.succ_pos _) e)

theorem Frame.thin (h : Frame G a g d) {b : J → I} (hb : Function.Injective b) :
    Frame G (a ∘ b) g d :=
  ⟨h.connected,h.degree,h.girth,fun _ _ e => h.far _ _ (hb.ne e)⟩

theorem Supports.has {X : I → Palette n s} (h : Supports G a X) : HasFold G s n := by
  obtain ⟨u,_⟩ := h
  exact ⟨_,inferInstance,Fintype.card_fin n,⟨u⟩⟩

def lists (a : I → V) (u : Fold G (Fin n) s) (i : I) : Palette n s :=
  ⟨u.colors (a i),u.size _⟩

theorem supports_thin {b : J → I} {X : J → Palette n s} :
    Supports G (a ∘ b) X ↔ ∃ Y : I → Palette n s, Supports G a Y ∧ Y ∘ b = X := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨lists a u,⟨u,fun _ => rfl⟩,funext fun i => Subtype.ext (hu i)⟩
  rintro ⟨Y,⟨u,hu⟩,rfl⟩
  exact ⟨u,fun i => hu (b i)⟩

theorem palette_nonempty (h : s ≤ n) : Nonempty (Palette n s) := by
  obtain ⟨X,_,hc⟩ := exists_subset_card_eq
    (show s ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨X,hc⟩

theorem spare (hn : 3*s ≤ n) (X Y : Palette n s) :
    ∃ Z : Palette n s, Disjoint Z.val X.val ∧ Disjoint Z.val Y.val := by
  have hh := card_union_le X.val Y.val
  rw [X.property,Y.property] at hh
  have ht : s ≤ (X.val ∪ Y.val)ᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨Z,hz,hc⟩ := exists_subset_card_eq ht
  exact ⟨⟨Z,hc⟩,disjoint_left.mpr (fun _ hu hv => mem_compl.mp (hz hu) (mem_union_left _ hv)),
    disjoint_left.mpr (fun _ hu hv => mem_compl.mp (hz hu) (mem_union_right _ hv))⟩

end FracDenom.Interpolation
