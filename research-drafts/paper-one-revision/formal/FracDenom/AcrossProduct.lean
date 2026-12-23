/-
A universal finite graph for positive requirements. A solution
on any other graph gives a marked homomorphism into this product.
At minimum price there are no additional generators.
-/
import FracDenom.AcrossFinite

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Rings Palettes

variable {M V I : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Nonempty I]
    {p k : ℕ} {G : SimpleGraph V} {b : M → V} {P : I → Layer p k}
    (a : M → Palettes.Point P) {E : AddSubmonoid (Record M)}

def score (i : I) : Record M := ((P i).s, panel a i)

def rowsAt (i : I) (j : M) := (a j i).val

omit [DecidableEq M] [Fintype I] [DecidableEq I] [Nonempty I] in
theorem recorded (i : I) :
    ((P i).s,data (rowsAt a i)) = score a i := rfl

theorem projection (i : I) : score a i ∈ laws (Palettes.graph P) a :=
  (named (rowsAt a i)).mpr ⟨Palettes.read P i,fun _ => rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem maps (he : ∀ i, score a i ∈ laws G b) :
    ∃ q : G →g Palettes.graph P, ∀ j, q (b j) = a j := by
  choose f hf using fun i => (named (rowsAt a i)).mp (he i)
  exact ⟨⟨fun x i => ⟨(f i).colors x,(f i).size x⟩,fun e i => (f i).separate e⟩,
    fun j => funext fun i => Subtype.ext (hf i j)⟩

theorem least (he : ∀ i, score a i ∈ laws G b) :
    laws (Palettes.graph P) a ≤ laws G b := by
  obtain ⟨q,hq⟩ := maps a he
  exact reverse q hq

theorem rigid (h : Ratio p k) (he : ∀ i, Exact (P i) → score a i ∈ E) {z : Record M}
    (hz : z ∈ laws (Palettes.graph P) a) (ht : p*z.1 = k*size z) : z ∈ E := by
  obtain ⟨t,hs,hn⟩ := Distant.grid_eq h ht
  have hv := mem.mp hz
  rw [hs,hn] at hv
  obtain ⟨c,hc,hm,hw⟩ := (read_count a h le_rfl _).mp hv
  have eq : z = ∑ i, c i • score a i := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      simpa [score,amount] using hs.trans hm.symm
    · rw [Prod.snd_sum]
      exact funext fun b => by simpa [score,sum_apply] using hw b
  rw [eq]
  apply E.sum_mem
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  exact E.nsmul_mem (he i (hc i hi).1) _

open ColoringTransport in
theorem lower (h : Ratio p k) (P : I → Layer p k) :
    (p:ℝ)/k ≤ fracChromaticNumber (Palettes.graph P) := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  obtain ⟨v⟩ := (Palettes.connected h P).nonempty
  obtain ⟨r,_,_⟩ := Palettes.covered h P v
  apply le_fracChromaticNumber
  intro f
  exact (Distant.circle_lower h).trans
    ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
      (pullFrac_weight _ _ _))

end FracDenom.Tables.Across
