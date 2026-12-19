/-
A direct list assignment for two matchings. For each symbol, the
vertices that receive it are a kernel among its eligible vertices.
-/
import FracDenom.LadderLabels

open Finset
namespace FracDenom.Ladder

variable {α Ω : Type} {R : α → α → Prop} {B : α → Prop}

def avoid (R : α → α → Prop) (A : α → Prop) (X : Set α) : Set α :=
  {x | A x ∧ ∀ y, R x y → y ∉ X}

theorem alternating (R : α → α → Prop) (A C : α → Prop) :
    ∃ X Y : Set α, X = avoid R A Y ∧ Y = avoid R C X := by
  have h (P : α → Prop) : Antitone (avoid R P) :=
    fun _ _ e _ h => ⟨h.1,fun y a hy => h.2 y a (e hy)⟩
  let f : Set α →o Set α := ⟨_,(h A).comp (h C)⟩
  exact ⟨f.lfp,avoid R C f.lfp,(OrderHom.map_lfp f).symm,rfl⟩

theorem kernel (hb : ∀ x y, R x y → (B x ↔ ¬ B y)) (A : α → Prop) :
    ∃ K : Set α, ∀ x, x ∈ K ↔ A x ∧ ∀ y, R x y → y ∉ K := by
  classical
  obtain ⟨X,Y,hx,hy⟩ := alternating R (fun x => A x ∧ B x) (fun x => A x ∧ ¬ B x)
  have ha (x) : x ∈ X ↔ (A x ∧ B x) ∧ ∀ y, R x y → y ∉ Y := by rw [hx]; rfl
  have hc (x) : x ∈ Y ↔ (A x ∧ ¬ B x) ∧ ∀ y, R x y → y ∉ X := by rw [hy]; rfl
  refine ⟨X ∪ Y,fun x => ⟨?_,?_⟩⟩
  · rintro (e|e)
    · obtain ⟨⟨a,b⟩,h⟩ := (ha x).mp e
      exact ⟨a,fun y r => fun f => f.elim (fun g => (hb x y r).mp b ((ha y).mp g).1.2) (h y r)⟩
    · obtain ⟨⟨a,b⟩,h⟩ := (hc x).mp e
      exact ⟨a,fun y r => fun f => f.elim (h y r) (fun g => b ((hb x y r).mpr ((hc y).mp g).1.2))⟩
  · rintro ⟨a,h⟩
    by_cases e : B x
    · exact Or.inl ((ha x).mpr ⟨⟨a,e⟩,fun y r g => h y r (.inr g)⟩)
    · exact Or.inr ((hc x).mpr ⟨⟨a,e⟩,fun y r g => h y r (.inl g)⟩)

structure Partial (R : α → α → Prop) (L : α → Finset Ω) (a : ℕ) (T : Finset Ω)
    (C : α → Finset Ω) : Prop where
  small : ∀ x, (C x).card ≤ a
  allowed : ∀ x, C x ⊆ L x
  seen : ∀ x, C x ⊆ T
  proper : ∀ x y, R x y → Disjoint (C x) (C y)
  lost : ∀ x, (C x).card < a → ∀ z ∈ T, z ∈ L x → z ∉ C x → ∃ y, R x y ∧ z ∈ C y

theorem process (hb : ∀ x y, R x y → (B x ↔ ¬ B y)) (L : α → Finset Ω) (a : ℕ)
    (T : Finset Ω) : ∃ C, Partial R L a T C := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by constructor <;> simp⟩
  | @insert z T hz ih =>
    obtain ⟨C,h⟩ := ih
    obtain ⟨K,hk⟩ := kernel hb (fun x => z ∈ L x ∧ (C x).card < a)
    let F := fun x => if x ∈ K then insert z (C x) else C x
    have sub (x) : C x ⊆ F x := by unfold F; split <;> simp
    have mem (x u) : u ∈ F x ↔ (x ∈ K ∧ u = z) ∨ u ∈ C x := by
      by_cases e : x ∈ K <;> simp [F,e]
    have free (x) : z ∉ C x := fun e => hz (h.seen x e)
    refine ⟨F,?_,?_,?_,?_,?_⟩
    · intro x
      unfold F
      split
      · rename_i h'
        exact (card_insert_le ..).trans ((hk x).mp h').1.2
      exact h.small x
    · intro x u hu
      rcases (mem x u).mp hu with ⟨hx,rfl⟩|h'
      · exact ((hk x).mp hx).1.1
      exact h.allowed x h'
    · intro x u hu
      rcases (mem x u).mp hu with ⟨_,rfl⟩|h'
      · exact mem_insert_self ..
      exact mem_insert_of_mem (h.seen x h')
    · intro x y e
      refine disjoint_left.mpr fun u hx hy => ?_
      rcases (mem x u).mp hx with ⟨h₁,rfl⟩|h₁ <;> rcases (mem y _).mp hy with ⟨h₂,h₃⟩|h₂
      · exact ((hk x).mp h₁).2 y e h₂
      · exact free y h₂
      · exact free x (h₃ ▸ h₁)
      · exact disjoint_left.mp (h.proper x y e) h₁ h₂
    · intro x hx u hu hv hn
      have he := (card_le_card (sub x)).trans_lt hx
      rcases mem_insert.mp hu with rfl|h'
      · have hs : ¬ ∀ y, R x y → y ∉ K := fun g =>
          hn ((mem x _).mpr (.inl ⟨(hk x).mpr ⟨⟨hv,he⟩,g⟩,rfl⟩))
        push Not at hs
        obtain ⟨y,r,hy⟩ := hs
        exact ⟨y,r,(mem y _).mpr (.inl ⟨hy,rfl⟩)⟩
      obtain ⟨y,r,hy⟩ := h.lost x he u h' hv (fun hu => hn (sub x hu))
      exact ⟨y,r,sub y hy⟩

end FracDenom.Ladder
