/-
The value after an exchange is fixed once we avoid one
departure and one arrival in each coordinate.
-/
import FracDenom.WindowsCenter

open Finset
namespace FracDenom.Windows
open Palettes

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

def Typical (c : Row n → W) (R : Row n) (d : W) :=
  ∃ a b, ∀ ⦃x y S⦄, Move x y R S → Sep x a → Sep y b → c S = d

theorem Move.source (e : Move a b R S) (h : Valid k R) :
    ∃ U, Ctx k a b U ∧ R = add a U ∧ S = add b U := by
  choose U hu hr hs using fun i => Farey.source (e i) (h i)
  exact ⟨U,hu,funext hr,funext hs⟩

theorem Typical.here (l : Rule k c) (m : Wide n k) (h : Valid k R) :
    ∃ d, Typical c R d := by
  by_cases he : ∃ a b S, Move a b R S ∧ c R ≠ c S
  · obtain ⟨a,b,S,e,hd⟩ := he
    obtain ⟨U,u,rfl,rfl⟩ := e.source h
    choose x hx _ _ using fun i => Farey.member (show 3 ≤ (U i).card by
      have := (u i).size; have := (m i).depth; omega) (a i) (b i)
    choose y hy ya yb _ _ using fun i => (m i).fresh (show (U i).card ≤ k i+2 by
      have := (u i).size; omega) (a i) (b i) (a i) (b i)
    obtain ⟨Z,hz⟩ := move (show In x U from hx) (show Away y U from hy)
    have hz' := hz.step u ya yb
    refine ⟨c (add a Z),a,b,?_⟩
    intro j v T f hh hv
    have hja : Sep v a := fun i g => (f i).fresh (g.symm ▸ (e i).old)
    have ht : In a T := fun i => ((f i).keep _ (hh.flip i) (hja.flip i)).mp (e i).old
    let X : Row n := fun i => (T i).erase (a i)
    have ht' : Move j v U X := by
      intro i
      have hw := Farey.remove (f i) (hh i) (hja i)
      simpa only [add,erase_insert (u i).left] using hw
    have hd' : Diff c b a U := Ne.symm hd
    have hw : add a X = T := funext fun i => insert_erase (ht i)
    exact hw ▸ l.around m u.flip (ht'.step u hja hv).flip hz'.flip
      e.sep.flip hd' ht'.near hz.near
  choose a _ using fun i => card_pos.mp (show 0 < (R i).card by
    rw [h]; have := (m i).depth; omega)
  exact ⟨c R,a,a,fun x y S e _ _ =>
    Eq.symm (not_ne_iff.mp (fun hv => he ⟨x,y,S,e,hv⟩))⟩

end FracDenom.Windows
