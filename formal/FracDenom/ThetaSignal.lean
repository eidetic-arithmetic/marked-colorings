/-
At the threshold the two readings agree. Each four-list
intersection has cardinality a multiple of three. Conversely,
three copies retain the complete original list on every vertex.
-/
import FracDenom.ThetaRatio

open Finset SimpleGraph
namespace FracDenom.Theta

variable {V Ω : Type} [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V} {t : Slots V} {k s : ℕ}

theorem signal_exact (f : Fold (net G t) Ω k) (he : 4*Fintype.card Ω = 9*k) :
    ∃ d : ℕ, k = 4*d ∧ Fintype.card Ω = 9*d ∧
      ∃ g : Fold G Ω (3*d), ∀ v, g.colors v = read f v ∧
        f.colors (v,0) ∩ f.colors (v,1) = g.colors v ∧
        f.colors (v,3) ∩ f.colors (v,2) = g.colors v := by
  let d := k/4
  have hd : k = 4*d := by unfold d; omega
  have h (v : V) : (read f v).card = 3*d ∧
      f.colors (v,0) ∩ f.colors (v,1) = read f v ∧
      f.colors (v,3) ∩ f.colors (v,2) = read f v := by
    let g := f.pull (Prod.mk v) (H := block) (fun _ _ e => local_iff.mpr e)
    exact (block_read g (d := d) (by omega)).2.2 hd
  exact ⟨d,hd,by omega,⟨read f,fun v => (h v).1,fun _ _ => read_disjoint f⟩,
    fun v => ⟨rfl,(h v).2⟩⟩

theorem three_copies [Fintype V] (ht : Assigned G t) (f : Fold G Ω s)
    (hn : Fintype.card Ω = 3*s) :
    ∃ g : Fold (net G t) (Ω × Label) (4*s), ∀ v, read g v = triple (f.colors v) := by
  rw [show 4*s = 3*s+s by omega]
  exact lift f hn le_rfl ht

theorem at_one [Nonempty V] (f : Fold (net G t) Ω k) (he : 4*Fintype.card Ω = 9*k)
    (r : ℕ) (h : ∀ v, (read f v).card = r) : 3 ∣ r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨d,_,_,g,hg⟩ := signal_exact f he
  exact ⟨d,by rw [← h v,← (hg v).1,g.size]⟩

end FracDenom.Theta
