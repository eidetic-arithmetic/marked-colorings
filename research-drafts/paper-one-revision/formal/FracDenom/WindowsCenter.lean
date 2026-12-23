/-
In the persistent case one exclusion per coordinate fixes
the selected value on all remaining tuples.
-/
import FracDenom.WindowsIncident

open Finset
namespace FracDenom.Windows
open Palettes

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

def Center (k : I → ℕ) (c : Row n → W) (a : Letter n) :=
  ∃ b x, ∀ y, Sep a y → Sep b y → Sep x y → Persistent k c a y

variable [Fintype I]

theorem center (l : Rule k c) (m : Wide n k) (ab : Persistent k c a b)
    (ax : Persistent k c a x) (bx : Sep b x) : Center k c a :=
  ⟨b,x,fun _ ay by' xy => (ab.incident l m ay by').resolve_right fun h =>
    ax.meet l m h ab.1 ay bx.flip xy⟩

theorem Persistent.centered (ab : Persistent k c a b) (l : Rule k c) (m : Wide n k) :
    ∃ x, Center k c x := by
  choose x _ xa xb _ _ using fun i => (m i).fresh
    (show (∅ : Finset (Fin (n i))).card ≤ k i+2 by simp) (a i) (b i) (a i) (b i)
  rcases ab.incident l m (Sep.flip xa) (Sep.flip xb) with ha|hb
  · exact ⟨a,center l m ab ha (Sep.flip xb)⟩
  exact ⟨b,center l m ab.flip hb (Sep.flip xa)⟩

theorem Persistent.equal (ab : Persistent k c a b) (l : Rule k c) (m : Wide n k)
    (hr : Valid k R) (hs : Valid k S) (ra : Away a R) (sa : Away a S)
    (rb : In b R) (sb : In b S) : c R = c S := by
  have cut (X : Row n) (hx : Valid k X) (xa : Away a X) (xb : In b X) :
      ∃ U, Ctx k a b U ∧ add b U = X := by
    refine ⟨fun i => (X i).erase (b i),fun i => ?_,funext fun i => insert_erase (xb i)⟩
    exact ⟨by rw [card_erase_of_mem (xb i),hx]; have := (m i).depth; omega,
      fun he => xa i (mem_of_mem_erase he),notMem_erase _ _⟩
  obtain ⟨U,u,eu⟩ := cut _ hr ra rb
  obtain ⟨Z,z,ez⟩ := cut _ hs sa sb
  exact eu ▸ ez ▸ ab.same l m u z

theorem Center.away (ha : Center k c a) (l : Rule k c) (m : Wide n k)
    (hr : Valid k R) (hs : Valid k S) (ra : Away a R) (sa : Away a S) : c R = c S := by
  have r : Ctx (fun i => k i+1) a a R := fun i => ⟨by simp [hr i],ra i,ra i⟩
  have s : Ctx (fun i => k i+1) a a S := fun i => ⟨by simp [hs i],sa i,sa i⟩
  apply path (P := fun X => c R = c X) m.more r rfl _ s
  intro X Y hx hy h he
  obtain ⟨u,v,e⟩ := h.moves
  obtain ⟨b,z,hb⟩ := ha
  have size : Valid k X := fun i => Nat.succ.inj (hx i).size
  choose w hw wb wz using fun i => Farey.member
    (show 3 ≤ ((X i).erase (u i)).card by
      rw [card_erase_of_mem (e i).old,size]; have := (m i).depth; omega) (b i) (z i)
  have hX : In w X := fun i => mem_of_mem_erase (hw i)
  have hY : In w Y := fun i => ((e i).entry _).mpr (Or.inr (mem_erase.mp (hw i)))
  have aw : Sep a w := fun i ho => (hx i).left (ho.symm ▸ hX i)
  exact he.trans ((hb w aw (Sep.flip wb) (Sep.flip wz)).equal l m size
    (fun i => Nat.succ.inj (hy i).size) (fun i => (hx i).left)
    (fun i => (hy i).left) hX hY)

end FracDenom.Windows
