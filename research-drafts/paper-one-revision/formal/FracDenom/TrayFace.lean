/-
Exact integral observations at tight terminals determine the
entire real image, without any assumptions on the internal
vertices of the graph.
-/
import FracDenom.TrayReserve
import FracDenom.BoardMargin

open Finset SimpleGraph
namespace FracDenom.Tray
open Diagram

variable {J R V : Type} [Fintype R] [Fintype V] [DecidableEq V]
    {m L B Q : ℕ} {M : Family J m} {T : Finset J} {G : SimpleGraph V}
    {a : V} {b : Fin m → V}

theorem face (A : ListOf M R) (hr : Regular M) (ha : NoSlack G 3 a)
    (hb : ∀ i, NoSlack G 3 (b i))
    (h : ∀ s z, Occurs G a b s (3*s) z → (s,z) ∈ M T) :
    image3 G a b ⊆ convexHull ℝ (slopes (M T)) := by
  rintro x ⟨f,hf,hx⟩
  let P (w : Finset V → ℝ) (c : ℝ) :=
    ∃ t, A.Weights T c t ∧ ∀ i, A.observation t i = eventMass w {a} {b i}
  suffices P f.w 1 by
    obtain ⟨t,ht,he⟩ := this
    rw [← show A.observation t = x from funext fun i => (he i).trans (hx i)]
    exact ht.hull hr
  have hw : f.weight = ((2+1:ℕ):ℝ) := by norm_num [hf]
  refine f.induction_on_scale hw P ⟨0,⟨by simp,by simp,by simp [ListOf.degree]⟩,
    by simp [ListOf.observation,eventMass]⟩ ?_
  rintro k _ _ l _ _ w c ⟨y,hy,he⟩ t ht
  let z (i) := intEvent l.w {a} {b i}
  have hm : (k,z) ∈ M T := h _ _ (Occurs.of_noSlack ha hb l (fun _ => rfl))
  obtain ⟨n,hn,hz⟩ := (A.mem_iff T k z).mp hm
  refine ⟨_,hy.add (hn.scale ht.le),fun i => ?_⟩
  have hi : A.observation (fun r => y r + t * ↑(n r)) i =
      A.observation y i + t * ↑(z i) := by
    rw [← hz i]
    simp only [ListOf.observation,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  rw [hi,he]
  simp only [eventMass,z,intEvent,sum_add_distrib,mul_sum,Nat.cast_sum]

structure Reading (S : AddSubmonoid (Data m)) (L Q : ℕ) (G : SimpleGraph V)
    (a : V) (b : Fin m → V) : Prop extends Profile S L G a b where
  lower : 3 ≤ fracChromaticNumber G
  left : NoSlack G 3 a
  right : ∀ i, NoSlack G 3 (b i)
  box : OpenBox G a b Q

theorem reading (A : ListOf M R) (hr : Regular M) (hv : ∀ r, (A.gen r).1 ≤ B)
    (hq : horizon (Fintype.card R) B L ≤ Q)
    (ha : NoSlack G 3 a) (hb : ∀ i, NoSlack G 3 (b i)) (hl : 3 ≤ fracChromaticNumber G)
    (hf : ∀ s z, Occurs G a b s (3*s) z ↔ (s,z) ∈ M T)
    (he : OpenBox G a b Q) : Reading (M T) L Q G a b :=
  ⟨⟨face A hr ha hb (fun s z => (hf s z).mp),hf,
    fun _ _ _ hd _ hz => near A hv hq he (fun s z => (hf s z).mpr) hd hz⟩,hl,ha,hb,he⟩

theorem Reading.multisets {S : AddSubmonoid (Data m)} (h : Reading S L Q G a b)
    (s : ℕ) (z : Fin m → ℕ) :
    (∃ l : IntColoring G 3 s, ∀ i, intEvent l.w {a} {b i} = z i) ↔ (s,z) ∈ S := by
  rw [← h.exact]
  exact ⟨fun ⟨l,hl⟩ => Occurs.of_noSlack h.left h.right l hl,Occurs.toInt⟩

end FracDenom.Tray
