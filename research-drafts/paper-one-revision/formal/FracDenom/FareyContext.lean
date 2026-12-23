/-
An exchange of a and b has a context, the other k-1 letters.
Any two contexts are connected by exchanges avoiding a and b.
-/
import FracDenom.FareyRule

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

structure Width (k : ℕ) (V : Type) [Fintype V] : Prop where
  depth : 4 ≤ k
  spare : 2*k+4 ≤ Fintype.card V

structure Context (k : ℕ) (a b : V) (R : Finset V) : Prop where
  size : R.card+1 = k
  left : a ∉ R
  right : b ∉ R

omit [DecidableEq V] in
theorem Context.flip (h : Context k a b R) : Context k b a R := ⟨h.size,h.right,h.left⟩

theorem changed (e : Change x y R S) : S.card = R.card := by
  obtain ⟨U,hu,hd⟩ := change e.old e.fresh
  exact (e.unique hu).symm ▸ hd

theorem Context.step (h : Context k a b R) (e : Change x y R S) (ha : y ≠ a) (hb : y ≠ b) :
    Context k a b S :=
  ⟨by rw [changed e,h.size],by simp [e.entry,ha.symm,h.left],by simp [e.entry,hb.symm,h.right]⟩

def Nearby (R S : Finset V) := ∃ x y, Change x y R S

omit [DecidableEq V] in
theorem Nearby.flip (h : Nearby R S) : Nearby S R := by
  obtain ⟨x,y,e⟩ := h
  exact ⟨y,x,e.flip⟩

theorem path {P : Finset V → Prop} (h : Context k a b R) (p : P R)
    (next : ∀ ⦃S T⦄, Context k a b S → Context k a b T → Nearby S T → P S → P T)
    (t : Context k a b T) : P T := by
  suffices ∀ d : ℕ, ∀ U, Context k a b U → P U → (U \ T).card = d → P T from
    this _ R h p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U hu hp hd
    rcases eq_or_ne U T with rfl|hne
    · exact hp
    obtain ⟨x,y,S,e,hs,hl,_,he⟩ := closer
      (show U.card = T.card by have := hu.size; have := t.size; omega) hne
    have hv : Context k a b S :=
      ⟨by rw [hs,hu.size],fun h => (mem_union.mp (he h)).elim hu.left t.left,
        fun h => (mem_union.mp (he h)).elim hu.right t.right⟩
    exact ih _ (hl.trans_eq hd) S hv (next hu hv ⟨x,y,e⟩ hp) rfl

def Diff (c : Finset V → W) (a b : V) (R : Finset V) :=
  c (insert a R) ≠ c (insert b R)

theorem Diff.flip (h : Diff c a b R) : Diff c b a R := Ne.symm h

theorem Diff.ne (h : Diff c a b R) : a ≠ b := by
  rintro rfl
  exact h rfl

def Persistent (k : ℕ) (c : Finset V → W) (a b : V) :=
  ∀ ⦃R⦄, Context k a b R → Diff c a b R

theorem Persistent.flip (h : Persistent k c a b) : Persistent k c b a :=
  fun _ e => (h e.flip).flip

end FracDenom.Farey
