/-
Two-name descent with prescribed behavior on every set using
exactly one of the deleted names.
-/
import FracDenom.TableFrame

open Finset SimpleGraph
namespace FracDenom.Descent

variable {s n : ℕ} {X Y U W : Finset (Fin n)}

structure Adjust (s : ℕ) (X Y : Finset (Fin n)) : Prop where
  size : Y.card = s
  fixed : X.card = s → Y = X
  insert : ∀ x ∈ Y, x ∉ X → X.card < s ∧ ∀ y ∉ X, x ≤ y
  remove : s < X.card → ∀ x ∈ Y, ∃ y ∈ X, y < x

theorem adjust (hn : s ≤ n) (h₁ : s ≤ X.card+1) (h₂ : X.card ≤ s+1) :
    ∃ Y, Adjust s X Y := by
  rcases lt_trichotomy X.card s with h|h|h
  · have hne : (univ \ X).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    let c := (univ \ X).min' hne
    have hc : c ∉ X := (mem_sdiff.mp (min'_mem _ hne)).2
    refine ⟨insert c X,by rw [card_insert_of_notMem hc]; omega,
      fun he => (h.ne he).elim,?_,fun he => (h.not_ge he.le).elim⟩
    intro x hx hx'
    obtain rfl := (mem_insert.mp hx).resolve_right hx'
    exact ⟨h,fun y hy => min'_le _ y (mem_sdiff.mpr ⟨mem_univ _,hy⟩)⟩
  · exact ⟨X,h,fun _ => rfl,fun _ hx hx' => (hx' hx).elim,
      fun he => (he.ne h.symm).elim⟩
  have hne : X.Nonempty := card_pos.mp (by omega)
  let c := X.min' hne
  have hc : c ∈ X := min'_mem _ hne
  refine ⟨X.erase c,by rw [card_erase_of_mem hc]; omega,fun he => (h.ne he.symm).elim,
    fun _ hx hx' => (hx' (mem_of_mem_erase hx)).elim,?_⟩
  intro _ x hx
  exact ⟨c,hc,lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm⟩

theorem Adjust.kept (h : Adjust s X Y) (e : Adjust s U W) (hd : Disjoint X U)
    (hc : 2*s ≤ X.card + U.card) {x : Fin n} (hx : x ∈ Y) (hy : x ∈ W) : x ∈ X := by
  by_contra hn
  obtain ⟨hl,hm⟩ := h.insert x hx hn
  obtain ⟨y,he,hy⟩ := e.remove (by omega) x hy
  exact hy.not_ge (hm y (fun hu => disjoint_left.mp hd hu he))

theorem Adjust.disjoint (h : Adjust s X Y) (e : Adjust s U W) (hd : Disjoint X U)
    (hc : 2*s ≤ X.card + U.card) : Disjoint Y W := by
  rw [add_comm] at hc
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd
    (h.kept e hd (by rwa [add_comm]) hx hy) (e.kept h hd.symm hc hy hx)

end FracDenom.Descent
