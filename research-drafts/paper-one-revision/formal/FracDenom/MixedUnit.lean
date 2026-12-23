/-
A family of unit changes can always be coupled by one matching
if each price is possible separately, the prices are monotone
and all changed loose folds are independent.
-/
import FracDenom.MixedPrice

open SimpleGraph Finset
namespace FracDenom.Mixed
open Tables
open Interpolation (Policy bump palette_nonempty)

variable {I J V : Type} {G : SimpleGraph V} {a : I → V} {s p k : ℕ}
    {f : ℕ → ℕ} {g : Finset J → ℕ → ℕ} {A : Finset J} {E : Finset ℕ}

def permit (f : ℕ → ℕ) (g : Finset J → ℕ → ℕ) (I : Type) : Policy f I J :=
  fun A s _ => g A s = f s

structure Changes (h : Base f p k) (E : Finset ℕ) (g : Finset J → ℕ → ℕ) : Prop where
  lower : ∀ A s, f s ≤ g A s
  upper : ∀ A s, g A s ≤ f s + 1
  support : ∀ A s, s ∉ E → s ∉ h.tight → g A s = f s

variable {h : Base f p k}

theorem Changes.exact [Fintype V] (c : Changes h E g)
    (e : Low.Answer G a f (permit f g I A)) (s : ℕ) : foldPrice G s = g A s := by
  refine price e h.scale s (c.lower A s) (c.upper A s) ⟨fun ⟨_,hx⟩ => hx,fun he => ?_⟩
  obtain ⟨x⟩ := palette_nonempty (show s ≤ f s by have := h.scale.room s; omega)
  exact ⟨fun _ => x,he⟩

theorem Changes.necessary (c : Changes h E g) (hw : Weak f (permit f g I)) :
    Monotone g ∧ ∀ A, Swing.Price (g A) := by
  obtain ⟨V,i,G,a,hm,he⟩ := hw
  refine ⟨fun A B hab s => ?_,fun A => ⟨V,i,G A,c.exact (he A)⟩⟩
  rw [← c.exact (he A),← c.exact (he B)]
  obtain ⟨Ω,j,hΩ,⟨u⟩⟩ := foldPrice.has (G B) s
  exact HasFold.bound ⟨Ω,j,hΩ,⟨u.pull id (fun _ _ e => hm hab e)⟩⟩

variable [Fintype J] [DecidableEq J]

theorem Changes.install (c : Changes h E g) (he : ∀ s ∈ E, Swing.Price (bump f s))
    (hm : Monotone g) (hg : ∀ A, Swing.Price (g A)) (I : Type) [Fintype I] :
    Low.Program f (permit f g I) := by
  classical
  let b (A) := retained h (hg A) (c.lower A) (c.upper A)
  let D : Family J I := fun A => grades p k I (b A).tight
  have ht (A s) : s ∈ (b A).tight ↔ s ∈ h.tight ∧ g A s = f s :=
    retain_iff h (b A) (c.lower A)
  have hu ⦃A B⦄ (e : A ⊆ B) (s) (hb : g B s = f s) : g A s = f s :=
    le_antisymm ((hm e s).trans_eq hb) (c.lower A s)
  have hd : Antitone D := by
    intro A B hab z hz
    obtain ⟨hy,heq⟩ := (ht B _).mp hz.2
    exact ⟨hz.1,(ht A _).mpr ⟨hy,hu hab _ heq⟩⟩
  have hr : Interpolation.Coherent E (permit f g I) :=
    fun s _ => ⟨fun _ _ hx _ => hx,fun _ _ e _ hx => hu e s hx⟩
  obtain ⟨d,hp,hq⟩ := (b univ).touch
  have hw : Directions p k (D univ) := all_grades hp ((b univ).on.mpr hq)
  have eq : permit f g I = policy p k D E (permit f g I) := by
    funext A s X
    apply propext
    refine ⟨fun hx => ⟨fun _ => hx,?_⟩,?_⟩
    · intro t hs hn
      have hy : s ∈ (b A).tight := (ht A _).mpr ⟨h.grid.mpr ⟨t,hs,hn⟩,hx⟩
      exact ⟨⟨(data_total (lists X)).trans ((Fintype.card_fin _).trans hn),
        fun i => (data_count (lists X) i).trans ((X i).property.trans hs)⟩,hs ▸ hy⟩
    intro hx
    by_cases hs : s ∈ E
    · exact hx.1 hs
    by_cases hj : s ∈ h.tight
    · obtain ⟨t,rfl,hn⟩ := h.grid.mp hj
      exact ((ht A _).mp (hx.2 t rfl hn).2).2
    exact c.support A s hs hj
  rw [eq]
  exact build h.toRatio h.price h.floor hd hw he hr

theorem Changes.iff [Fintype I] (c : Changes h E g) (he : ∀ s ∈ E, Swing.Price (bump f s)) :
    Low.Program f (permit f g I) ↔ Monotone g ∧ ∀ A, Swing.Price (g A) :=
  ⟨fun hu => c.necessary (weak hu),fun ⟨hm,hg⟩ => c.install he hm hg I⟩

end FracDenom.Mixed
