/-
Simulate an entire marked graph at one price. The simulated
marks can repeat. The actual marks are distinct, since each
gets a private variable constrained by equality.
-/
import FracDenom.TableDisjoint

open SimpleGraph Finset
namespace FracDenom.Interpolation
variable {V I : Type} {f : ℕ → ℕ} {n t : ℕ}

def inside (I : Type) (G : SimpleGraph V) : (I ⊕ V) → (I ⊕ V) → Prop
  | .inr x, .inr y => G.Adj x y
  | _, _ => False

def copies (a : I → V) : (I ⊕ V) → (I ⊕ V) → Prop
  | .inl i, .inr x => a i = x
  | _, _ => False

theorem trace (G : SimpleGraph V) (a : I → V) (X : I → Palette n t) :
    (∃ F : I ⊕ V → Palette n t,
      ((True ∧ ∀ i j, inside I G i j → separate (F i) (F j)) ∧
        ∀ i j, copies a i j → F i = F j) ∧ F ∘ Sum.inl = X) ↔ Supports G a X := by
  constructor
  · rintro ⟨F,⟨⟨_,hs⟩,hc⟩,rfl⟩
    refine ⟨⟨fun v => (F (.inr v)).val,fun _ => palette_card _,
      fun x y e => hs (.inr x) (.inr y) e⟩,fun i => ?_⟩
    exact congrArg Subtype.val (hc (.inl i) (.inr (a i)) rfl).symm
  rintro ⟨u,hu⟩
  let F := Sum.elim X (lists id u)
  refine ⟨F,⟨⟨trivial,?_⟩,?_⟩,rfl⟩
  · rintro (_|x) (_|y) e
    · exact e.elim
    · exact e.elim
    · exact e.elim
    exact u.separate e
  rintro (i|_) (_|y) e
  · exact e.elim
  · change a i = y at e
    subst y
    exact Subtype.ext (hu i).symm
  · exact e.elim
  · exact e.elim

variable [Fintype I]

theorem Rich.simulate (h : Rich f t) [Fintype V] (G : SimpleGraph V) (a : I → V) :
    Viable f t (fun X => Supports G a X) := by
  have hx := (h.free (I ⊕ V) t).system h.disjoint (inside I G)
    (by rintro (_|_) e; exact e.elim; exact e.ne rfl)
  have hy := hx.system h.equality (copies a) (by rintro (_|_) e <;> exact e.elim)
  convert hy.project h.toBasis (Sum.inl_injective (α := I) (β := V)) using 1
  exact funext fun X => propext (trace G a X).symm

theorem Rich.pos (h : Rich f t) : 0 < t := by
  obtain ⟨_,_,_,hh⟩ := h.signal
  obtain ⟨r,hp,hr,_⟩ := hh 0
  exact hp.trans_le hr

theorem Rich.empty (h : Rich f t) : Viable f t (fun _ : I → Palette (f t) t => False) := by
  let V := Fin (f t + 1)
  let a : I → V := fun _ => ⟨0,by omega⟩
  convert h.simulate ⊤ a using 1
  funext X
  symm
  apply eq_false
  rintro ⟨u,_⟩
  choose c hc using fun v => card_pos.mp (h.pos.trans_eq (u.size v).symm)
  have hi : Function.Injective c := by
    intro x y e
    by_contra ne
    exact disjoint_left.mp (u.separate (v := x) (w := y) ne) (hc x) (e.symm ▸ hc y)
  have := Fintype.card_le_of_injective c hi
  simp [V] at this

end FracDenom.Interpolation
