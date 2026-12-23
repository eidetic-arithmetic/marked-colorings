/-
Determine the minimum palette anywhere in the one-spare range
and the global fold prices at every nonempty setting.
-/
import FracDenom.TraySwitch
import FracDenom.DiagramPrice

open SimpleGraph
namespace FracDenom.Tray.Reading
open Diagram

variable {V : Type} [Fintype V] [DecidableEq V] {m L Q s : ℕ} {G : SimpleGraph V}
    {a : V} {b : Fin m → V} {S : AddSubmonoid (Data m)} {z : Fin m → ℕ}
    (h : Reading S L Q G a b)
include h

theorem lower_price (s : ℕ) : 3*s ≤ foldPrice G s := by
  exact_mod_cast (mul_le_mul_of_nonneg_right h.lower
    (Nat.cast_nonneg s)).trans (foldPrice.lower G s)

theorem has (s : ℕ) : HasFold G s (3*s) ↔ ∃ z, (s,z) ∈ S := by
  rw [hasFold_iff G a b]
  exact exists_congr (h.exact s)

theorem price_at (he : HasFold G s (3*s+1)) [Decidable (∃ z, (s,z) ∈ S)] :
    foldPrice G s = if ∃ z, (s,z) ∈ S then 3*s else 3*s+1 := by
  have hb := h.lower_price s
  split
  · exact ((h.has s).mpr ‹_›).bound.antisymm hb
  · exact he.bound.antisymm (Nat.lt_of_not_ge fun e =>
      ‹¬ ∃ z, (s,z) ∈ S› ((h.has s).mp (foldPrice.le.mp e)))

theorem value (hs : 0 < s) (hz : ∀ i, z i ≤ s)
    (he : Within S L s 1 z ∨ s ≤ Q) [Decidable ((s,z) ∈ S)] :
    LeastPalette G a b s z (if (s,z) ∈ S then 3*s else 3*s+1) := by
  have hb (n) (ho : Occurs G a b s n z) : 3*s ≤ n :=
    (h.lower_price s).trans ((hasFold_iff G a b _ _).mpr ⟨_,ho⟩).bound
  split
  · exact ⟨(h.exact s z).mpr ‹_›,hb⟩
  · refine ⟨he.elim (h.spare s 1 hs one_pos z hz) (fun hu => h.box s hs hu z hz),fun n ho => ?_⟩
    exact lt_of_le_of_ne (hb n ho) (fun e => ‹(s,z) ∉ S› ((h.exact s z).mp (e.symm ▸ ho)))

theorem live_iff : Live S ↔ fracChromaticNumber G = 3 := by
  constructor
  · rintro ⟨⟨s,z⟩,hp,hs⟩
    obtain ⟨l,-⟩ := (h.multisets _ _).mpr hp
    exact ((fracChromaticNumber_le (l.toFrac hs)).trans_eq
      (by rw [IntColoring.toFrac_weight]; norm_num)).antisymm h.lower
  · intro hc
    by_contra hn
    have h0 : slopes S = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨p,hp,hs,_⟩ => hn ⟨p,hp,hs⟩
    obtain ⟨f,hf⟩ := exists_optimal G
    have he : (fun i => eventMass f.w {a} {b i}) ∈ convexHull ℝ (slopes S) :=
      h.real ⟨f,hf.trans hc,fun _ => rfl⟩
    simp [h0] at he

theorem blocked (hq : 0 < Q) (hn : ¬ Live S) :
    3 < fracChromaticNumber G ∧ fracChromaticNumber G ≤ 3+1/(Q:ℝ) ∧
      ∀ c : ℤ, ∀ d : ℕ, 0 < d → fracChromaticNumber G = c/d → Q ≤ d := by
  have hx := lt_of_le_of_ne h.lower (Ne.symm (mt h.live_iff.mpr hn))
  have hu := HasFold.one_upper hq ((hasFold_iff G a b _ _).mpr
    ⟨_,h.box Q hq le_rfl 0 (fun _ => Nat.zero_le _)⟩)
  exact ⟨hx,hu,fun _ _ => gap_denominator hq hx hu⟩

theorem all_prices (hl : 0 < L) (hs : 0 < s) (hu : Live S ∨ s ≤ Q)
    [Decidable (∃ z, (s,z) ∈ S)] :
    foldPrice G s = if ∃ z, (s,z) ∈ S then 3*s else 3*s+1 := by
  apply h.price_at
  rw [hasFold_iff G a b]
  rcases hu with ⟨⟨q,z⟩,hp,hq⟩|hu
  · change 0 < q at hq
    let x := slope (q,z)
    have h1 : x ∈ convexHull ℝ (slopes S) := subset_convexHull ℝ _ ⟨_,hp,hq,rfl⟩
    obtain ⟨Ω,_,_,f,_,he⟩ := (h.exact _ _).mpr hp
    have hx (i) : 0 ≤ s*x i ∧ s*x i ≤ s := by
      change 0 ≤ (s:ℝ)*((z i:ℝ)/q) ∧ (s:ℝ)*((z i:ℝ)/q) ≤ s
      have hz : z i ≤ q := (he i).symm.trans_le (f.joint_le _ _)
      exact ⟨by positivity,mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast hz))⟩
    have h2 (i) := Near.floor (hx i).1
    refine ⟨_,h.spare _ _ hs one_pos _ (fun i => (h2 i).le (hx i).1 (hx i).2)
      (Or.inr ⟨_,h1,fun i => ?_⟩)⟩
    apply le_trans _ (show (1:ℝ) ≤ ↑(L*1) by exact_mod_cast (show 1 ≤ L*1 by omega))
    rw [abs_le]
    constructor <;> linarith [(h2 i).1,(h2 i).2]
  · exact ⟨_,h.box s hs hu 0 (fun _ => Nat.zero_le _)⟩

end FracDenom.Tray.Reading
