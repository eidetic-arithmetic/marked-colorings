/-
Complete classification of the real interval, first positive
tight fold, and least eventual shift at price eight thirds. The
graph can always be chosen plane, of width three, with bounded
degree and the exact list criterion at every fold.
-/
import FracDenom.GapNecessary

open SimpleGraph
namespace FracDenom.Rounded

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {D : Band} {N g u m s t : ℕ}

def ShiftSet (G : SimpleGraph V) (d : ℕ) :=
  ∀ k, (∃ T w, Shifts (foldPrice G) T k w) ↔ d ∣ k

theorem all_shifts (i : V) (G : SimpleGraph V) : ShiftSet G (tightGcd G) := by
  intro k
  exact ⟨fun ⟨_,_,h⟩ => (foldPrice.necessary h).2,
    fun e => ⟨_,(foldPrice.by_size i G k).mpr e⟩⟩

theorem prescribe (hg : 0 < g) (hu : 0 < u) (f : Compatible D g u)
    (ht : g*(u*(u+1)) ≤ 2^t) (hn : 32263+31500*D.bits+63000*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (i j : Fin N) (L : List Band), Window G i j D L ∧
      (∀ m, Fits L m ↔ Scale g u (u+1) m) ∧
      FirstFold G (3*(g*u)) ∧ tightGcd G = 3*g ∧ ShiftSet G (3*g) := by
  obtain ⟨G,i,j,L,w,e⟩ := Rounded.pair D hg hu (Nat.succ_pos _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)) ht hn
  have hd := w.gcd hg hu e f.2
  exact ⟨G,i,j,L,w,e,w.first hg hu (by omega) e f.1,hd,hd ▸ all_shifts i G⟩

theorem classify (hg : 0 < g) (hu : 0 < u)
    (ht : g*(u*(u+1)) ≤ 2^t) (hn : 32263+31500*D.bits+63000*t ≤ N) :
    (∃ (G : SimpleGraph (Fin N)) (i j : Fin N), Shows G i j D ∧
       FirstFold G (3*(g*u)) ∧ tightGcd G = 3*g) ↔ Compatible D g u := by
  constructor
  · rintro ⟨_,_,_,h,f,d⟩
    exact h.necessary f d
  intro h
  obtain ⟨G,i,j,L,w,_,f,d,_⟩ := prescribe hg hu h ht hn
  exact ⟨G,i,j,⟨w.price,w.mass⟩,f,d⟩

theorem Shows.transfer (h : Shows G i j D) (f : FirstFold G s) (ht : s ≤ 2^t)
    (hn : 32263+31500*D.bits+126000*t ≤ N) :
    ∃ (H : SimpleGraph (Fin N)) (a b : Fin N) (L : List Band), Window H a b D L ∧
      FirstFold H s ∧ tightGcd H = tightGcd G ∧ ShiftSet H (tightGcd G) := by
  obtain ⟨g,u,hg,hu,rfl,d,e⟩ := h.structure_of_orders f
  have le : u ≤ g*u := Nat.le_mul_of_pos_left u hg
  have h₂ : g*(u*(u+1)) ≤ 2^(2*t) := by
    rw [← mul_assoc,two_mul,pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨H,a,b,L,w,_,l,c,p⟩ := prescribe hg hu e h₂ (N := N) (by omega)
  exact ⟨H,a,b,L,w,l,c.trans d.symm,d.symm ▸ p⟩

end FracDenom.Rounded
