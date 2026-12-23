/-
Persistent pairs meet, and some letter forms a persistent pair
with every other letter. The value is fixed when this letter is absent.
-/
import FracDenom.FareyIncident

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

variable [Fintype V]

theorem Persistent.meet (u : Persistent k c a b) (l : Rule k c) (m : Width k V)
    (v : Persistent k c x y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    False := by
  have hk := m.depth
  obtain ⟨U,hu,ha,hb,hx,hy⟩ := m.choose a b x y (k-2) (by omega)
  have r : Context k a b (insert x U) :=
    ⟨by rw [card_insert_of_notMem hx]; omega,by simp [ax,ha],by simp [bx,hb]⟩
  have s : Context k a b (insert y U) :=
    ⟨by rw [card_insert_of_notMem hy]; omega,by simp [ay,ha],by simp [by',hb]⟩
  have t : Context k x y (insert b U) :=
    ⟨by rw [card_insert_of_notMem hb]; omega,by simp [bx.symm,hx],by simp [by'.symm,hy]⟩
  apply v t
  rw [insert_comm x b,insert_comm y b]
  exact u.same l m r s

def Center (k : ℕ) (c : Finset V → W) (a : V) :=
  ∀ b, b ≠ a → Persistent k c a b

theorem center (l : Rule k c) (m : Width k V) (ab : Persistent k c a b)
    (ax : Persistent k c a x) (hx : x ≠ b) : Center k c a := by
  obtain ⟨R,_,_,r,_⟩ := triple m a b x
  intro y hy
  by_cases e : y = x
  · subst y; exact ax
  exact (ab.incident l m y).resolve_right fun by' =>
    ax.meet l m by' (ab r).ne hy.symm hx (Ne.symm e)

theorem Persistent.centered (ab : Persistent k c a b) (l : Rule k c) (m : Width k V) :
    ∃ x, Center k c x := by
  obtain ⟨x,_,xa,xb,_,_⟩ := m.fresh (show (∅ : Finset V).card ≤ k+2 by simp) a b a b
  rcases ab.incident l m x with ha|hb
  · exact ⟨a,center l m ab ha xb⟩
  exact ⟨b,center l m ab.flip hb xa⟩

theorem Persistent.equal (ab : Persistent k c a b) (l : Rule k c) (m : Width k V)
    (hr : R.card = k) (hs : S.card = k) (ra : a ∉ R) (sa : a ∉ S)
    (rb : b ∈ R) (sb : b ∈ S) : c R = c S := by
  have r : Context k a b (R.erase b) :=
    ⟨by rw [card_erase_of_mem rb]; have := m.depth; omega,fun he => ra (mem_of_mem_erase he),
      notMem_erase _ _⟩
  have s : Context k a b (S.erase b) :=
    ⟨by rw [card_erase_of_mem sb]; have := m.depth; omega,fun he => sa (mem_of_mem_erase he),
      notMem_erase _ _⟩
  simpa only [insert_erase rb,insert_erase sb] using ab.same l m r s

theorem Center.away (ha : Center k c a) (l : Rule k c) (m : Width k V)
    (hr : R.card = k) (hs : S.card = k) (ra : a ∉ R) (sa : a ∉ S) : c R = c S := by
  have r : Context (k+1) a a R := ⟨by rw [hr],ra,ra⟩
  have s : Context (k+1) a a S := ⟨by rw [hs],sa,sa⟩
  apply path (P := fun X => c R = c X) r rfl _ s
  rintro X Y hx hy ⟨u,v,e⟩ he
  have h₁ := hx.size
  have h₂ := hy.size
  have hd := m.depth
  obtain ⟨b,hb,bu,bv⟩ := member (show 3 ≤ X.card by omega) u v
  exact he.trans ((ha b (fun h => hx.left (h ▸ hb))).equal l m (by omega) (by omega)
    hx.left hy.left hb ((e.keep _ bu bv).mp hb))

end FracDenom.Farey
