/-
Canonical decreasing approximations and an exact local criterion.
-/
import FracDenom.LimitsDefect

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}

open Palettes

def factor (u : ℕ → ℕ) (L : ℕ) (i : Fin (L+1)) : Layer 0 1 :=
  ⟨u (i.val+1),i.val+1,Nat.succ_pos _,by simp⟩

abbrev test (u : ℕ → ℕ) (L : ℕ) := graph (factor u L)

noncomputable def cut (u : ℕ → ℕ) (L : ℕ) := foldPrice (test u L)

theorem price (u : ℕ → ℕ) (L : ℕ) : Price (cut u L) :=
  ⟨_,inferInstance,_,fun _ => rfl⟩

theorem fits (u : ℕ → ℕ) (L : ℕ) : Through (cut u L) u (L+1) := by
  rintro (_|s) hs h
  · omega
  let i : Fin (L+1) := ⟨s,by omega⟩
  exact HasFold.bound ⟨Fin (u (s+1)),inferInstance,Fintype.card_fin _,
    ⟨Palettes.read (factor u L) i⟩⟩

theorem pull (hf : Price f) (he : Through f u (L+1)) : f ≤ cut u L := by
  obtain ⟨V,v,G,hg⟩ := hf
  have ex (i : Fin (L+1)) : Nonempty (Fold G (Fin (u (i.val+1))) (i.val+1)) := by
    obtain ⟨A,j,hc,⟨q⟩⟩ := foldPrice.le.mp
      ((hg _).trans_le (he (i.val+1) (Nat.succ_pos _) i.isLt))
    exact ⟨q.relabel (Fintype.equivFinOfCardEq hc)⟩
  let w (i) := (ex i).some
  let j : G →g test u L :=
    ⟨fun x i => ⟨(w i).colors x,(w i).size x⟩,fun e i => (w i).separate e⟩
  intro s
  obtain ⟨A,k,ha,⟨z⟩⟩ := foldPrice.has (test u L) s
  rw [← hg]
  exact HasFold.bound ⟨_,k,ha,⟨z.pull j (fun _ _ r => j.map_adj r)⟩⟩

theorem antitone (u : ℕ → ℕ) : Antitone (cut u) := by
  intro i j h
  exact pull (price ..) fun t ht he => fits u j t ht (by omega)

theorem finite (h : Best u q) :
    ∃ L, ∀ M ≥ L, cut u M ≤ u ∧ ∀ g, Price g → g ≤ u → g ≤ cut u M := by
  obtain ⟨L,_,e⟩ := suffice h
  refine ⟨L,fun M hm => ⟨(e _ (series (price ..))).mpr ?_,
    fun g hg hu => pull hg fun s _ _ => hu s⟩⟩
  exact fun s hs hl => fits u M s hs (by omega)

theorem agrees (h : LocalPrice f) (L : ℕ) : f ≤ cut f L := by
  intro s
  obtain ⟨g,w,e⟩ := h (max s (L+1))
  rw [← e _ (le_max_left ..)]
  exact pull w (fun i _ hi => (e i (hi.trans (le_max_right ..))).le) s

theorem entry (h : LocalPrice f) (hl : s ≤ L+1) : cut f L s = f s := by
  rcases eq_zero_or_pos s with rfl|hs
  · rw [(series (price ..)).zero,(localSeries h).zero]
  exact le_antisymm (fits f L _ hs hl) (agrees h L s)

theorem locally_iff : LocalPrice f ↔ ∀ L, f ≤ cut f L := by
  refine ⟨agrees,fun h L => ⟨_,price f L,fun t ht => ?_⟩⟩
  apply le_antisymm _ (h L t)
  rcases eq_zero_or_pos t with rfl|h'
  · rw [(series (price ..)).zero]; exact Nat.zero_le _
  exact fits f L t h' (by omega)

theorem stabilizes (h : LocalPrice f) (hb : Best f q) :
    ∃ L, ∀ M ≥ L, cut f M = f := by
  obtain ⟨L,e⟩ := finite hb
  exact ⟨L,fun M hm => le_antisymm (e M hm).1 (agrees h M)⟩

theorem criterion (h : LocalPrice f) : Price f ↔ ∃ q, Best f q := by
  refine ⟨minimum,?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨L,e⟩ := stabilizes h hq
  rw [← e L le_rfl]
  exact price ..

theorem exact : Price f ↔ LocalPrice f ∧ ∃ q, Best f q :=
  ⟨fun w => ⟨fun _ => ⟨f,w,fun _ _ => rfl⟩,minimum w⟩,fun ⟨h,w⟩ => (criterion h).mpr w⟩

end FracDenom.Limits
