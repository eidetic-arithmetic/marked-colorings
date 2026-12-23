/-
At a given set, all exchanges avoiding one departure and one
arrival give the same value. The exceptions can depend on the set.
-/
import FracDenom.FareyStar

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

def Typical (c : Finset V → W) (R : Finset V) (d : W) :=
  ∃ a b, ∀ ⦃x y S⦄, Change x y R S → x ≠ a → y ≠ b → c S = d

theorem remove (e : Change x y R S) (xa : x ≠ a) (ya : y ≠ a) :
    Change x y (R.erase a) (S.erase a) := by
  refine ⟨mem_erase.mpr ⟨xa,e.old⟩,by simp [e.fresh],mem_erase.mpr ⟨ya,e.used⟩,
    by simp [e.lost],fun z hu hv => ?_⟩
  simp only [mem_erase,e.keep z hu hv]

theorem source (e : Change a b R S) (h : R.card = k) :
    ∃ U, Context k a b U ∧ R = insert a U ∧ S = insert b U := by
  have he := e.old
  have hu : Context k a b (R.erase a) :=
    ⟨by rw [card_erase_of_mem he]; have := card_pos.mpr ⟨_,he⟩; omega,notMem_erase _ _,
      fun f => e.fresh (mem_of_mem_erase f)⟩
  have hm := exchange e.ne hu.left hu.right
  rw [insert_erase he] at hm
  exact ⟨_,hu,(insert_erase he).symm,e.unique hm⟩

variable [Fintype V]

theorem Typical.here (l : Rule k c) (m : Width k V) (h : R.card = k) :
    ∃ d, Typical c R d := by
  have hk := m.depth
  by_cases he : ∃ a b S, Change a b R S ∧ c R ≠ c S
  · obtain ⟨a,b,S,e,hd⟩ := he
    obtain ⟨U,u,rfl,rfl⟩ := source e h
    obtain ⟨x,hx,_,_⟩ := member (show 3 ≤ U.card by have := u.size; omega) a b
    obtain ⟨y,hy,ya,yb,_,_⟩ := m.fresh (show U.card ≤ k+2 by
      have := u.size; omega) a b a b
    obtain ⟨Z,hz,_⟩ := change hx hy
    have hz' := u.step hz ya yb
    refine ⟨c (insert a Z),a,b,?_⟩
    intro i j T f hi hj
    have hja : j ≠ a := fun ee => f.fresh (ee.symm ▸ e.old)
    have ht := (f.keep a hi.symm hja.symm).mp e.old
    have ht' := remove f hi hja
    rw [erase_insert u.left] at ht'
    have hv := u.step ht' hja hj
    have hd' : Diff c b a U := Ne.symm hd
    simpa only [insert_erase ht] using
      l.around m u.flip hv.flip hz'.flip hd' ⟨_,_,ht'⟩ ⟨_,_,hz⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
  exact ⟨c R,a,a,fun x y S e _ _ =>
    Eq.symm (not_ne_iff.mp (fun hv => he ⟨x,y,S,e,hv⟩))⟩

end FracDenom.Farey
