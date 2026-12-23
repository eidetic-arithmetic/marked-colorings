/-
Every setting has an exact two-level price through the horizon.
At nonempty settings the unmarked prices hold for all folds.
-/
import FracDenom.DiagramPlanar
import FracDenom.FoldPrice

open SimpleGraph Finset
namespace FracDenom.Diagram

def Live {m : ℕ} (S : AddSubmonoid (Data m)) := ∃ p ∈ S, 0 < p.1

namespace Result
variable {V : Type} [Fintype V] [DecidableEq V] {m L s n : ℕ}
    {G : SimpleGraph V} {a : V} {b : Fin m → V} {S : AddSubmonoid (Data m)}
    {z : Fin m → ℕ} (e : Result S L G a b)
include e

theorem lower : 3 ≤ fracChromaticNumber G := by
  obtain ⟨_,h⟩ := e.triangle
  exact h.chi

theorem floor (h : HasFold G s n) : 3*s ≤ n := by
  classical
  obtain ⟨_,he⟩ := e.triangle
  obtain ⟨Ω,i,rfl,⟨f⟩⟩ := h
  exact f.lower he

theorem live_iff : Live S ↔ fracChromaticNumber G = 3 := by
  constructor
  · rintro ⟨⟨s,z⟩,hp,hs⟩
    obtain ⟨l,_⟩ := (e.multisets _ _).mpr hp
    exact le_antisymm ((fracChromaticNumber_le (l.toFrac hs)).trans_eq
      (by rw [IntColoring.toFrac_weight]; norm_num)) e.lower
  · intro hc
    by_contra hn
    have h0 : slopes S = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨p,hp,hs,_⟩ => hn ⟨p,hp,hs⟩
    obtain ⟨f,hf⟩ := exists_optimal G
    have he : (fun i => eventMass f.w {a} {b i}) ∈ convexHull ℝ (slopes S) :=
      e.real ⟨f,hf.trans hc,fun _ => rfl⟩
    simp [h0] at he

theorem upper (hl : 0 < L) : fracChromaticNumber G ≤ 3 + 1/(L:ℝ) := by
  have h := e.spare L 1 hl one_pos 0 (fun _ => Nat.zero_le _) (Or.inl (by simp))
  exact HasFold.one_upper hl ((hasFold_iff G a b _ _).mpr ⟨_,h⟩)

theorem blocked (hl : 0 < L) (h : ¬ Live S) :
    3 < fracChromaticNumber G ∧ fracChromaticNumber G ≤ 3+1/(L:ℝ) ∧
      ∀ c : ℤ, ∀ d : ℕ, 0 < d → fracChromaticNumber G = c/d → L ≤ d := by
  have hx := lt_of_le_of_ne e.lower (Ne.symm (mt e.live_iff.mpr h))
  exact ⟨hx,e.upper hl,fun _ _ => gap_denominator hl hx (e.upper hl)⟩

theorem fits (hp : (s,z) ∈ S) (i : Fin m) : z i ≤ s := by
  obtain ⟨Ω,j,k,f,_,he⟩ := (e.exact _ _).mpr hp
  exact (he i).symm.trans_le (f.joint_le _ _)

theorem minimum (hs : 0 < s) (hz : ∀ i, z i ≤ s)
    (h : Within S L s 1 z) [Decidable ((s,z) ∈ S)] :
    LeastPalette G a b s z (if (s,z) ∈ S then 3*s else 3*s+1) := by
  have hlow (n) (f : Occurs G a b s n z) : 3*s ≤ n :=
    e.floor ((hasFold_iff G a b _ _).mpr ⟨_,f⟩)
  split
  · exact ⟨(e.exact _ _).mpr ‹_›,hlow⟩
  · refine ⟨e.spare _ _ hs one_pos _ hz h,fun n f => ?_⟩
    have hh := hlow n f
    have he : n ≠ 3*s := fun he => ‹(s,z) ∉ S› ((e.exact _ _).mp (he ▸ f))
    omega

theorem box (hs : 0 < s) (hl : s ≤ L) (hz : ∀ i, z i ≤ s)
    [Decidable ((s,z) ∈ S)] :
    LeastPalette G a b s z (if (s,z) ∈ S then 3*s else 3*s+1) :=
  e.minimum hs hz (Or.inl (by simpa using hl))

theorem one (hl : 0 < L) (h : Live S) (hs : 0 < s) : HasFold G s (3*s+1) := by
  obtain ⟨⟨q,z⟩,hp,hq⟩ := h
  change 0 < q at hq
  let x := slope (q,z)
  have h1 : x ∈ convexHull ℝ (slopes S) := subset_convexHull ℝ _ ⟨_,hp,hq,rfl⟩
  have hx (i) : 0 ≤ s*x i ∧ s*x i ≤ s := by
    change 0 ≤ (s:ℝ)*((z i:ℝ)/q) ∧ (s:ℝ)*((z i:ℝ)/q) ≤ s
    exact ⟨by positivity,mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast e.fits hp i))⟩
  have h2 (i) := Near.floor (hx i).1
  apply (hasFold_iff G a b _ _).mpr
  refine ⟨_,e.spare _ _ hs one_pos _ (fun i => (h2 i).le (hx i).1 (hx i).2)
    (Or.inr ⟨_,h1,fun i => ?_⟩)⟩
  apply le_trans _ (show (1:ℝ) ≤ ↑(L*1) by exact_mod_cast (show 1 ≤ L*1 by omega))
  rw [abs_le]
  constructor <;> linarith [(h2 i).1,(h2 i).2]

theorem price (hl : 0 < L) (h : Live S) (s : ℕ) [Decidable (∃ z, (s,z) ∈ S)] :
    foldPrice G s = if ∃ z, (s,z) ∈ S then 3*s else 3*s+1 := by
  have he : HasFold G s (3*s) ↔ ∃ z, (s,z) ∈ S := by
    rw [hasFold_iff G a b]
    exact exists_congr (e.exact s)
  have hx := e.floor (foldPrice.has G s)
  split
  · exact (he.mpr ‹_›).bound.antisymm hx
  · have hs : 0 < s := by
      by_contra! hz
      exact ‹¬ ∃ z, (s,z) ∈ S› ⟨0,by rw [show s = 0 by omega]; exact S.zero_mem⟩
    have hn : foldPrice G s ≠ 3*s := fun heq =>
      ‹¬ ∃ z, (s,z) ∈ S› (he.mp (heq ▸ foldPrice.has G s))
    exact (e.one hl h hs).bound.antisymm (by omega)

end Result
end FracDenom.Diagram
