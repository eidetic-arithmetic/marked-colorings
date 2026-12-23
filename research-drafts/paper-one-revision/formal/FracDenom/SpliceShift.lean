/-
Shift graphs as finite guards for a product. Coloring consecutive
windows by different labels costs arbitrarily many labels, even
when the length of the windows is fixed.
-/
import FracDenom.TailRamp

open SimpleGraph Finset
namespace FracDenom.Splice

abbrev Tuple (l N : ℕ) := {x : Fin (l+1) → Fin N // StrictMono x}

variable {l N : ℕ} {C : Type}

def Next (x y : Tuple l N) :=
  x.val 0 < y.val 0 ∧ ∀ i : Fin l, x.val i.succ = y.val i.castSucc

def shift (l N : ℕ) : SimpleGraph (Tuple l N) where
  Adj x y := Next x y ∨ Next y x
  symm.symm _ _ h := h.symm
  loopless.irrefl _ := fun h => h.elim (fun e => e.1.false) (fun e => e.1.false)

def front (x : Tuple (l+1) N) : Tuple l N :=
  ⟨x.val ∘ Fin.castSucc,x.property.comp Fin.strictMono_castSucc⟩

def back (x : Tuple (l+1) N) : Tuple l N :=
  ⟨x.val ∘ Fin.succ,x.property.comp Fin.strictMono_succ⟩

theorem merge {x y : Tuple l N} (h : Next x y) :
    ∃ z : Tuple (l+1) N, front z = x ∧ back z = y := by
  let u := Fin.cons (α := fun _ => Fin N) (x.val 0) y.val
  have he (i : Fin (l+1)) : u i.castSucc = x.val i := by
    cases i using Fin.cases with
    | zero => simp [u]
    | succ i => simp [u,Fin.castSucc_succ,h.2 i]
  have hu : StrictMono u := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [he,show u i.succ = y.val i from Fin.cons_succ ..]
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => rw [h.2]; exact y.property Fin.castSucc_lt_succ
  exact ⟨⟨u,hu⟩,Subtype.ext (funext he),Subtype.ext (funext fun i => by simp [back,u])⟩

theorem join {x y : Tuple (l+1) N} (h : back x = front y) : Next x y := by
  have he (i : Fin (l+1)) : x.val i.succ = y.val i.castSucc :=
    congrFun (congrArg Subtype.val h) i
  refine ⟨?_,he⟩
  have hx := x.property (Fin.castSucc_lt_succ (i := (0 : Fin (l+1))))
  rw [he] at hx
  simpa using hx

def tower : ℕ → ℕ → ℕ
  | 0,m => m
  | l+1,m => tower l (2^m)

theorem colors [Fintype C] (c : Tuple l N → C)
    (hc : ∀ x y, Next x y → c x ≠ c y) : N ≤ tower l (Fintype.card C) := by
  classical
  induction l generalizing C with
  | zero =>
    let f (i : Fin N) : Tuple 0 N := ⟨fun _ => i,fun a b h => by omega⟩
    have hh (i j : Fin N) (h : i < j) : c (f i) ≠ c (f j) :=
      hc _ _ ⟨h,fun t => Fin.elim0 t⟩
    have hu : Function.Injective (c ∘ f) := by
      intro i j e
      rcases lt_trichotomy i j with h|h|h
      · exact (hh _ _ h e).elim
      · exact h
      exact (hh _ _ h e.symm).elim
    simpa [tower] using Fintype.card_le_of_injective _ hu
  | succ l ih =>
    let d (x : Tuple l N) := univ.filter fun a : C =>
      ∃ z : Tuple (l+1) N, front z = x ∧ c z = a
    have hd (x y) (h : Next x y) : d x ≠ d y := by
      obtain ⟨z,hx,hy⟩ := merge h
      intro e
      have ha : c z ∈ d x := mem_filter.mpr ⟨mem_univ _,z,hx,rfl⟩
      rw [e] at ha
      obtain ⟨w,hw,hc'⟩ := (mem_filter.mp ha).2
      exact hc z w (join (hy.trans hw.symm)) hc'.symm
    simpa only [tower,Fintype.card_finset] using ih d hd

def Expensive (G : SimpleGraph C) (m : ℕ) :=
  ∀ (A : Type) [Fintype A], Fintype.card A ≤ m →
    ∀ c : C → A, ∃ x y, G.Adj x y ∧ c x = c y

theorem large (l m : ℕ) : Expensive (shift l (tower l m+1)) m := by
  intro A i ha c
  by_contra! hc
  let e : A ↪ Fin m := Function.Embedding.nonempty_of_card_le (by simpa using ha) |>.some
  have ht := colors (e ∘ c) (fun x y h => e.injective.ne (hc x y (Or.inl h)))
  rw [Fintype.card_fin] at ht
  omega

end FracDenom.Splice
