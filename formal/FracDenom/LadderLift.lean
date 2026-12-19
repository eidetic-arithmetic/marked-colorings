/-
A fold on the original graph lifts on 2D+1 copies of the palette.
Intersections on every even rung recover all copies exactly.
-/
import FracDenom.LadderFrame
import FracDenom.LadderGraph

open Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned Port)

abbrev Label (D : ℕ) := Option (Fin 2 × Fin D)

def batch (D : ℕ) (l : Fin 2) : Finset (Label D) :=
  univ.map ⟨fun i : Fin D => some (l,i),by simp [Function.Injective]⟩

theorem labels_size (D : ℕ) : Fintype.card (Label D) = 2*D+1 := by simp [Label]

theorem batch_size (D : ℕ) (l : Fin 2) : (batch D l).card = D := by simp [batch]

theorem distinct (D : ℕ) {i j : Fin 2} (h : i ≠ j) : Disjoint (batch D i) (batch D j) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,_,rfl⟩ := mem_map.mp hz
  obtain ⟨y,_,e⟩ := mem_map.mp hw
  exact h (congrArg Prod.fst (Option.some.inj e.symm))

variable {D s n k : ℕ} {Ω V : Type} {G : SimpleGraph V} {t : Slots V}

def copies (D : ℕ) (A : Finset Ω) := A ×ˢ (univ : Finset (Label D))

def cell (f : Fold (net D G t) Ω k) (v : V) : Fold (block D) Ω k :=
  ⟨fun i => f.colors (v,i),fun _ => f.size _,fun _ _ h => f.separate (.inl ⟨rfl,h⟩)⟩

theorem count (D : ℕ) (A : Finset Ω) : (copies D A).card = (2*D+1)*A.card := by
  rw [copies,card_product,card_univ,labels_size,mul_comm]

theorem apart {A B : Finset Ω} {Z W : Finset (Label D)} (h : Disjoint A B ∨ Disjoint Z W) :
    Disjoint (A ×ˢ Z) (B ×ˢ W) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,b⟩ := mem_product.mp hx
  obtain ⟨c,e⟩ := mem_product.mp hy
  exact h.elim (fun h => disjoint_left.mp h a c) (fun h => disjoint_left.mp h b e)

theorem costs (D : ℕ) (hs : 3*s ≤ n) :
    (2*D+1)*s+D*(n-2*s) = s+D*n ∧ s+D*n ≤ (3*D+1)*(n-2*s) ∧
      n*(2*D+1) = 2*(s+D*n)+(n-2*s) := by
  let d := n-2*s
  have he : n = 2*s+d := by unfold d; omega
  have h₁ : s ≤ d := by unfold d; omega
  have hh := Nat.mul_le_mul_left D h₁
  change (2*D+1)*s+D*d = s+D*n ∧ s+D*n ≤ (3*D+1)*d ∧ n*(2*D+1) = 2*(s+D*n)+d
  rw [he]
  exact ⟨by ring,by nlinarith,by ring⟩

variable [Fintype Ω] [DecidableEq Ω]

theorem lift (D : ℕ) (f : Fold G Ω s) (hn : Fintype.card Ω = n) (hs : 3*s ≤ n)
    (ht : Assigned G t) :
    ∃ F : Fold (net D G t) (Ω × Label D) (s+D*n),
      ∀ v i, i ≤ 3*D → core (cell F v) i = copies D (f.colors v) := by
  obtain ⟨L,hm,hl⟩ := flags ht
  choose P hp hc hw using Theta.extras f hn hs ht
  let E := fun v p => P v p ×ˢ batch D (L v p)
  have hE (v p) : (E v p).card = D*(n-2*s) := by
    unfold E
    rw [card_product,batch_size,hc,mul_comm]
  have hS (v p) : Disjoint (E v p) (copies D (f.colors v)) := apart (.inl (hp v p))
  have hM (v p) : Disjoint (E v p) (E v (mate p)) := apart (.inr (distinct D (hm v p)))
  obtain ⟨he,_,ha⟩ := costs D hs
  have hn' : Fintype.card (Ω × Label D) = 2*(s+D*n)+(n-2*s) := by
    rw [Fintype.card_prod,hn,labels_size,ha]
  have hr (v) : (copies D (f.colors v)).card+D*(n-2*s) = s+D*n := by rw [count,f.size,he]
  have hu (v) : (copies D (f.colors v)).card ≤ (2*D+1)*(n-2*s) := by
    rw [count,f.size]
    exact Nat.mul_le_mul_left _ (by omega)
  choose A hA hB using fun v => frame (E v) (hr v) le_rfl (hu v) hn' (hE v) (hS v) (hM v)
  have sep (x y : Site D V) (e : (net D G t).Adj x y) :
      Disjoint ((A x.1).colors x.2) ((A y.1).colors y.2) := by
    rcases e with ⟨e,h⟩|⟨e,h₁,h₂⟩
    · rw [e]; exact (A _).separate h
    rw [h₁,h₂,hA,hA]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨apart (.inl (f.separate e)),apart (.inl (hw _ _ _ e.symm rfl).symm)⟩,
       disjoint_union_right.mpr ⟨apart (.inl (hw _ _ _ e rfl)),apart (.inr (distinct D (hl _ _ e)))⟩⟩
  exact ⟨⟨fun x => (A x.1).colors x.2,fun x => (A x.1).size _,sep⟩,hB⟩

end FracDenom.Ladder
