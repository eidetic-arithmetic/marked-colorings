/-
Recovering even a finite window of the tight folds requires
the full order of growth in the shared binary construction.
No price is specified for the graphs in the lower bound.
-/
import FracDenom.ShapeStrip
import FracDenom.CoinGraph
import FracDenom.CliqueSumOuterplanar

open SimpleGraph Finset
namespace FracDenom.Shape

variable {w r L d N n : ℕ}

theorem transport {G H : SimpleGraph (Fin n)} (e : G ≃g H) {s : ℕ}
    (h : TightFold H s) : TightFold G s := by
  obtain ⟨k,⟨Ω,f,t,⟨F⟩⟩,a⟩ := h
  exact ⟨k,⟨Ω,f,t,⟨F.pull e (fun ⦃_ _⦄ z => e.map_rel_iff.mpr z)⟩⟩,
    by rwa [CliqueSumOuterplanar.fracChromaticNumber_iso e]⟩

def scales : Test Empty ℕ := fun _ G _ m => TightFold G (3*m)

theorem scales_hold : Preserved scales := by
  intro n G H P Q e a _ m
  let f : G ≃g H := ⟨e,fun {v u} => a v u⟩
  exact ⟨transport f.symm,transport f⟩

def line (L : ℕ) := Ioc L (2*L)

theorem length (L : ℕ) : #(line L) = L := by
  simp [line]
  omega

theorem line_iff {T : Finset ℕ} (h : T ⊆ line L) {p : ℕ} (v : p ∈ line L) :
    p ∈ AddSubmonoid.closure (T : Set ℕ) ↔ p ∈ T :=
  strip (AddMonoidHom.id ℕ) (L := L) (T := (T : Set ℕ))
    (fun _ f => (mem_Ioc.mp (h f)).1) (x := p) (mem_Ioc.mp v).1 (mem_Ioc.mp v).2

theorem folds (u : r*2^d ≤ L) (e : (2*w+4)*N+1 < r*d) :
    ∃ T ⊆ line L, #T = r ∧ ∀ n ≤ N, ∀ G : SimpleGraph (Fin n), TreewidthLE G w →
      ¬ ∀ m ∈ line L, TightFold G (3*m) ↔ m ∈ T := by
  obtain ⟨T,a,b,h⟩ := Preserved.cost (F := scales) scales_hold (line L) (w := w) (N := N)
    (r := r) (d := d) (by rwa [length]) (by simpa using e)
  exact ⟨T,a,b,fun _ p G g => h _ p G (fun x => x.elim) g⟩

theorem sharp (e : (2*w+4)*N+1 < r*d) :
    ∃ T ⊆ line (r*2^d), #T = r ∧
      (∀ n ≤ N, ∀ G : SimpleGraph (Fin n), TreewidthLE G w →
        ¬ ∀ m ∈ line (r*2^d), TightFold G (3*m) ↔ m ∈ T) ∧
      ∀ n ≥ Coins.cost Rounded.free r (d+1),
        Exchange.GraphData Rounded.free (AddSubmonoid.closure (T : Set ℕ)) n := by
  obtain ⟨T,a,b,h⟩ := folds (L := r*2^d) le_rfl e
  refine ⟨T,a,b,h,fun n f => Coins.free_scales (d := d+1) ?_ ?_ (by rwa [b])⟩
  · rw [← card_pos,b]
    exact Nat.pos_of_mul_pos_right (by omega : 0 < r*d)
  intro p g
  obtain ⟨x,y⟩ := mem_Ioc.mp (a g)
  rw [b,pow_succ,← mul_assoc]
  omega

end FracDenom.Shape
