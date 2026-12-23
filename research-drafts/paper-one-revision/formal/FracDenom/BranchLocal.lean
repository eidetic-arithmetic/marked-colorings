/-
Local Boolean tests. A truth table on d bits expands into at most
2^d conjunctions, irrespective of the size of the ambient alphabet.
-/
import FracDenom.BranchRule

open Finset
namespace FracDenom.Branch
noncomputable section
open Classical

variable {W I : Type} {d e s : ℕ} {p q : Test W}

def Local (d : ℕ) (p : Test W) :=
  ∃ U : Finset W, U.card ≤ d ∧ ∀ a b, (∀ x ∈ U, a x = b x) → (p a ↔ p b)

theorem Local.small (h : Local d p) (hd : d ≤ e) : Local e p := by
  obtain ⟨U,hU,he⟩ := h
  exact ⟨U,hU.trans hd,he⟩

theorem variable_bit (w : W) (b : Bool) : Local 1 (fun a => a w = b) :=
  ⟨{w},(card_singleton _).le,fun _ _ h => by simp only [h w (mem_singleton_self _)]⟩

theorem Local.not (h : Local d p) : Local d (fun a => ¬p a) := by
  obtain ⟨U,hU,he⟩ := h
  exact ⟨U,hU,fun _ _ h => not_congr (he _ _ h)⟩

theorem Local.pair {F : Prop → Prop → Prop} (h : Local d p) (k : Local e q) :
    Local (d+e) (fun a => F (p a) (q a)) := by
  obtain ⟨U,hU,he⟩ := h
  obtain ⟨V,hV,hf⟩ := k
  refine ⟨U ∪ V,(card_union_le ..).trans (Nat.add_le_add hU hV),?_⟩
  intro a b h
  change F (p a) (q a) ↔ F (p b) (q b)
  rw [he a b (fun _ hx => h _ (mem_union_left _ hx)),hf a b (fun _ hx => h _ (mem_union_right _ hx))]

theorem Local.and (h : Local d p) (k : Local e q) :
    Local (d+e) (fun a => p a ∧ q a) := h.pair (F := And) k

theorem Local.or (h : Local d p) (k : Local e q) :
    Local (d+e) (fun a => p a ∨ q a) := h.pair (F := Or) k

theorem Local.iff (h : Local d p) (k : Local e q) :
    Local (d+e) (fun a => p a ↔ q a) := h.pair (F := Iff) k

def restrict (U : Finset W) (a : W → Bool) (w : U) := a w.val

def word (U : Finset W) (b : U → Bool) : Term W := univ.image fun w : U => (w.val,b w)

theorem word_hit (U : Finset W) (b : U → Bool) (a : W → Bool) :
    hit (word U b) a ↔ restrict U a = b := by
  constructor
  · intro h
    exact funext fun x => h (x.val,b x) (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  · intro h y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact congrFun h x

theorem tally_sum (σ : Fin s → W → Bool) (P : Test W) :
    tally σ P = ∑ i, if P (σ i) then 1 else 0 := by simp [tally]

theorem tally_not (σ : Fin s → W → Bool) (P : Test W) :
    tally σ P + tally σ (fun a => ¬ P a) = s := by
  rw [tally_sum,tally_sum,← sum_add_distrib]
  apply Eq.trans _ (show ∑ _i : Fin s, 1 = s by simp)
  exact sum_congr rfl fun i _ => by by_cases h : P (σ i) <;> simp [h]

theorem tally_all (σ : Fin s → W → Bool) (P : Test W) :
    s ≤ tally σ P ↔ ∀ i, P (σ i) := by
  have hs := card_filter_le univ (fun i => P (σ i))
  rw [card_univ,Fintype.card_fin] at hs
  constructor
  · intro h
    have he : univ.filter (fun i => P (σ i)) = univ := by
      rw [← card_eq_iff_eq_univ,Fintype.card_fin]; exact hs.antisymm h
    intro i
    exact (mem_filter.mp (show i ∈ univ.filter (fun i => P (σ i)) by rw [he]; simp)).2
  · intro h
    simp [tally,h]

structure Expansion (p : Test W) (d : ℕ) where
  I : Type
  fin : Fintype I
  term : I → Term W
  bound : Fintype.card I ≤ 2^d
  small : ∀ i, (term i).card ≤ d
  compute : ∀ {s : ℕ} (σ : Fin s → W → Bool), (∑ i, tally σ (hit (term i))) = tally σ p

attribute [instance] Expansion.fin

theorem Local.expand (h : Local d p) : Nonempty (Expansion p d) := by
  obtain ⟨U,hU,he⟩ := h
  let D (b : U → Bool) := ∃ a, p a ∧ restrict U a = b
  let I := {b // D b}
  have eval (a : W → Bool) : (∑ i : I, if hit (word U i.val) a then 1 else 0 : ℕ) =
      if p a then 1 else 0 := by
    by_cases ha : p a
    · let v : I := ⟨restrict U a,a,ha,rfl⟩
      rw [sum_eq_single v,ite_eq_left ha]
      · exact ite_eq_left ((word_hit ..).mpr rfl)
      · intro i _ hn
        exact ite_eq_right (fun h => hn (Subtype.ext ((word_hit ..).mp h).symm))
      · simp
    · rw [ite_eq_right ha]
      apply sum_eq_zero
      rintro ⟨b,y,hy,ey⟩ _
      refine ite_eq_right fun h => ha ((he a y ?_).mpr hy)
      intro w hw
      exact congrFun (((word_hit ..).mp h).trans ey.symm) (⟨w,hw⟩ : U)
  refine ⟨⟨I,inferInstance,fun i => word U i.val,?_,?_,?_⟩⟩
  · refine (Fintype.card_subtype_le D).trans ?_
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    gcongr
  · intro i
    exact card_image_le.trans (by simpa using hU)
  · intro s σ
    simp_rw [tally_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => eval _

end
end FracDenom.Branch
