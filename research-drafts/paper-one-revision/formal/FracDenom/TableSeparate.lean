/-
An invariant equivalence on t-subsets that identifies two
different points must also identify one pair a single exchange
apart. By symmetry and connectivity it identifies every pair.
-/
import FracDenom.TableAverage

open Finset
namespace FracDenom.Interpolation
open Palettes
variable {n t : ℕ} {M : Finset (Palette n t)} {X Y Z W : Palette n t}

def together (M : Finset (Palette n t)) (X Y : Palette n t) :=
  ∀ p : Equiv.Perm (Fin n), permute p X ∈ M ↔ permute p Y ∈ M

theorem together.orbit (h : together M X Y)
    (he : (X.val ∩ Y.val).card = (Z.val ∩ W.val).card) : together M Z W := by
  obtain ⟨p,hx,hy⟩ := PairSets.transport rfl X.property Y.property Z.property W.property he
  have hz : permute p X = Z := Subtype.ext hx
  have hw : permute p Y = W := Subtype.ext hy
  intro q
  rw [← hz,← hw,← permute_mul,← permute_mul]
  exact h _

theorem overlap_step {x y : Fin n} (e : Change x y X.val Y.val) :
    (X.val ∩ Y.val).card = t-1 := by
  have hl : (X.val \ Y.val).card ≤ 1 := e.close
  have hp := card_pos.mpr (show (X.val \ Y.val).Nonempty from
    ⟨x,mem_sdiff.mpr ⟨e.old,e.lost⟩⟩)
  have hc := card_sdiff_add_card_inter X.val Y.val
  rw [X.property] at hc
  omega

theorem together.step (h : together M X Y) (hn : 2*t < n) (he : X ≠ Y) :
    ∃ Z : Palette n t, together M Y Z ∧ (Y.val ∩ Z.val).card = t-1 := by
  obtain ⟨x,hx,hx'⟩ := difference (Y.property.trans X.property.symm)
    (fun e => he (Subtype.ext e.symm))
  have hu := card_union_le X.val Y.val
  rw [X.property,Y.property] at hu
  have hp : 0 < (X.val ∪ Y.val)ᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨y,hy⟩ := card_pos.mp hp
  obtain ⟨hy',hy''⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hy))
  obtain ⟨T,e,hT⟩ := change hx hy''
  let Z : Palette n t := ⟨T,hT.trans Y.property⟩
  have hi : X.val ∩ Y.val = X.val ∩ Z.val := by
    ext z
    rw [mem_inter,mem_inter]
    exact and_congr_right fun hz => e.keep _ (fun a => hx' (a ▸ hz)) (fun a => hy' (a ▸ hz))
  have hj : together M X Z := h.orbit (congrArg card hi)
  exact ⟨Z,fun p => (h p).symm.trans (hj p),overlap_step e⟩

theorem together.all (h : together M X Y) (hn : 2*t < n) (he : X ≠ Y)
    (U V : Palette n t) : U ∈ M ↔ V ∈ M := by
  obtain ⟨Z,hz,ht⟩ := h.step hn he
  induction d : (U.val \ V.val).card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    by_cases e : U = V
    · rw [e]
    obtain ⟨x,y,A,ha,hc,hl,_⟩ := closer (U.property.trans V.property.symm)
      (fun eq => e (Subtype.ext eq))
    let T : Palette n t := ⟨A,hc.trans U.property⟩
    have hm : together M U T := hz.orbit (ht.trans (overlap_step ha).symm)
    have hid (P : Palette n t) : permute 1 P = P := Subtype.ext map_refl
    have hu := hm 1
    rw [hid,hid] at hu
    exact hu.trans (ih _ (hl.trans_eq d) T rfl)

end FracDenom.Interpolation
