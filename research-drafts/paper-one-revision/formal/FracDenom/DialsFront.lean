/-
The first register. The last two exposed events have counts u,v
such that the final product is r u+v. They use at most four bits.
-/
import FracDenom.DialsRows

open Finset
namespace FracDenom.Dials
open Branch Radix

variable {A : Type} {n s t c : ℕ} (G : Grid A n)

def firstCost (m n : ℕ) :=
  loadCost m + (budget 6 + (budget 6 +
    (n*(2*budget 6) + ((n+1)*(2*budget 6)+n*(2*budget 6)))))

theorem compile_first [Fintype A] (c : ℕ) :
    Compiles 6 (firstCost (Fintype.card A) n) (first G c) := by
  have ha := Compiles.group (Q := add G) (add_ok G)
  have hb := Compiles.group (Q := mirror G) (mirror_ok G)
  have hd := Compiles.group (Q := rise G c) (rise_ok G c)
  simp only [Place,Fintype.card_fin] at ha hb hd
  have empty (b : Tag) := ((cell_small G b 0).small (by decide : 3 ≤ 6)).zero
  have hc := (compile_load G).both ((empty 0).both ((empty 2).both (ha.both (hb.both hd))))
  refine hc.iff fun s σ => and_congr_right fun h => ?_
  simp only [add_iff h,mirror_iff h,rise_iff h]
  exact ⟨fun ⟨a,b,d,e,f⟩ => ⟨a,b,d,e,f⟩,fun hh =>
    ⟨hh.zero,hh.empty,hh.add,hh.first,hh.next⟩⟩

theorem fill_first (hn : 3 ≤ n) (hc : c < (n+1)^(n+2)) (hs : c*t ≤ s) (ht : (n+1)^2*t ≤ s) :
    ∃ σ, first G c s σ ∧ unit σ = t := by
  have he := works G (by omega) hc t
  have hh := he.room hn hc hs ht
  obtain ⟨σ,hσ,hx,hy,hz,hu⟩ := four G (s := s) (left n c t) (right G c t) (line n t) (pile n t) (by rw [pile_total]; exact hh)
  have hu' : unit σ = t := by
    rw [unit,← Grid.split_sum hσ.1,hu,pile_total]
  refine ⟨σ,⟨hσ,?_⟩,hu'⟩
  rw [hu',read,read,read,hx,hy,hz]
  exact he

def high (c : ℕ) : Test (Pad A) :=
  fun a => mark 1 a ∨ G.cell (mark 2) (index n c n) a

def low (c : ℕ) : Test (Pad A) := G.cell (mark 2) (index n c (n+1))

theorem high_small (c : ℕ) : Local 4 (high G c) := (mark_small 1).or (cell_small ..)

theorem low_small (c : ℕ) : Local 3 (low G c) := cell_small ..

variable {G}

theorem first_counts {σ : Fin s → Pad A → Bool} (h : first G c s σ) (hc : c < (n+1)^(n+2)) :
    (n+1)*tally σ (high G c) + tally σ (low G c) = c*unit σ := by
  unfold high
  rw [tally_or σ _ _ (fun j hm he => (h.1.2 j).ne (by decide) hm he.1),
    ← Grid.split_sum h.1.1 (mark 1)]
  exact h.2.product hc

end FracDenom.Dials
