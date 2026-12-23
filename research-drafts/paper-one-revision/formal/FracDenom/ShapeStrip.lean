/-
On the upper half of an interval of degrees, no two selected
generators can add to another point under observation.
-/
import FracDenom.ShapeBits

open Finset SimpleGraph
namespace FracDenom.Shape

variable {M : Type} {L N w r d : ℕ}

theorem atom [AddMonoid M] (a : M →+ ℕ) {T : Set M}
    (p : ∀ x ∈ T, L < a x) {x : M} (h : x ∈ AddSubmonoid.closure T) :
    x = 0 ∨ x ∈ T ∧ L < a x ∨ 2*L < a x := by
  induction h using AddSubmonoid.closure_induction with
  | mem x e => exact Or.inr (Or.inl ⟨e,p x e⟩)
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with i|i
    · simpa [i] using hy
    rcases hy with j|j
    · simpa [j] using Or.inr (a := x = 0) i
    right
    right
    rw [map_add]
    omega

theorem strip [AddMonoid M] (a : M →+ ℕ) {T : Set M}
    (p : ∀ x ∈ T, L < a x) {x : M} (u : L < a x) (v : a x ≤ 2*L) :
    x ∈ AddSubmonoid.closure T ↔ x ∈ T := by
  refine ⟨fun h => ?_,fun z => AddSubmonoid.subset_closure z⟩
  rcases atom a p h with rfl|⟨g,_⟩|g
  · rw [map_zero] at u; omega
  · exact g
  omega

variable [DecidableEq M]

theorem many (S : Finset M) (u : r*2^d ≤ #S) :
    2^(r*d) ≤ #(S.powersetCard r) := by
  let I := Fin r
  let J := Fin (2^d)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (I × J) ≤ Fintype.card S by simpa [I,J] using u)
  let k := fun (z : I → J) (i : I) => (f (i,z i)).val
  have h (z : I → J) : Function.Injective (k z) := by
    intro i j e
    exact congrArg Prod.fst (f.injective (Subtype.ext e))
  let b : (I → J) → S.powersetCard r := fun z =>
    ⟨univ.image (k z),mem_powersetCard.mpr ⟨by
      intro x g
      obtain ⟨i,_,rfl⟩ := mem_image.mp g
      exact (f (i,z i)).property,by rw [card_image_of_injective _ (h z)]; simp [I]⟩⟩
  have q : Function.Injective b := by
    intro z y e
    funext i
    have g : k z i ∈ univ.image (k y) := by
      rw [← (show univ.image (k z) = univ.image (k y) from congrArg Subtype.val e)]
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,t⟩ := mem_image.mp g
    obtain ⟨eq,a⟩ := Prod.mk.inj (f.injective (Subtype.ext t))
    subst j
    exact a.symm
  have := Fintype.card_le_of_injective _ q
  rw [Fintype.card_fun] at this
  simpa [I,J,← pow_mul,mul_comm d r] using this

variable {A : Type} [Fintype A]

abbrev Test (A M : Type) := ∀ n, SimpleGraph (Fin n) → (A → Fin n) → M → Prop

def Preserved (F : Test A M) := ∀ {n} {G H : SimpleGraph (Fin n)} {P Q : A → Fin n}
    (e : Equiv.Perm (Fin n)), (∀ v u, H.Adj (e v) (e u) ↔ G.Adj v u) →
      (∀ x, e (P x) = Q x) → ∀ z, F n G P z ↔ F n H Q z

def agrees (F : Test A M) (S : Finset M) : Question A (Finset M) :=
  fun n G P T => T ⊆ S ∧ ∀ z ∈ S, F n G P z ↔ z ∈ T

omit [Fintype A] [DecidableEq M] in
theorem Preserved.distinct {F : Test A M} (h : Preserved F) (S : Finset M) :
    Distinct (agrees F S) := by
  intro n G H P Q T U a b e f t
  ext z
  by_cases g : z ∈ S
  · exact (a.2 z g).symm.trans ((h e f t z).trans (b.2 z g))
  exact iff_of_false (fun x => g (a.1 x)) (fun x => g (b.1 x))

omit [DecidableEq M] in
theorem Preserved.rare {F : Test A M} (h : Preserved F) (S : Finset M) {B : Finset (Finset M)}
    (p : ∀ T ∈ B, T ⊆ S ∧ ∃ n ≤ N, ∃ (G : SimpleGraph (Fin n)) (P : A → Fin n),
      TreewidthLE G w ∧ ∀ z ∈ S, F n G P z ↔ z ∈ T) :
    #B ≤ 2^((2*w+4+Fintype.card A)*N+1) := by
  apply Distinct.small (R := agrees F S) (Preserved.distinct h S) (w := w) (N := N)
  intro T t
  obtain ⟨a,n,g,G,P,u,q⟩ := p T t
  exact ⟨n,g,G,P,u,a,q⟩

theorem Preserved.cost {F : Test A M} (h : Preserved F) (S : Finset M)
    (u : r*2^d ≤ #S) (e : (2*w+4+Fintype.card A)*N+1 < r*d) :
    ∃ T ⊆ S, #T = r ∧ ∀ n ≤ N, ∀ (G : SimpleGraph (Fin n)) (P : A → Fin n),
      TreewidthLE G w → ¬ ∀ z ∈ S, F n G P z ↔ z ∈ T := by
  have g := (Nat.pow_lt_pow_right (by decide : 1 < 2) e).trans_le (many S u)
  by_contra! q
  apply g.not_ge
  apply h.rare (w := w) (N := N) S
  intro T v
  obtain ⟨a,b⟩ := mem_powersetCard.mp v
  obtain ⟨n,p,G,P,t,f⟩ := q T a b
  exact ⟨a,n,p,G,P,t,f⟩

end FracDenom.Shape
