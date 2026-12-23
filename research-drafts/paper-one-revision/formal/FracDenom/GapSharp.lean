/-
The first tight fold stays six and the period stays three, but
all affine recursions can start exponentially late. Every pair
of prescribed lists extends at every tight fold.
-/
import FracDenom.GapLast

open SimpleGraph
namespace FracDenom.Rounded

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {L : List Band} {N g u v t : ℕ}

theorem two_generators (hg : 0 < g) (hu : 1 < u) (he : u ≤ v) (hc : u.Coprime v)
    (ht : g*(u*v) ≤ 2^t) (hn : 32263+63000*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (i j : Fin N) (L : List Band), Window G i j free L ∧
      (∀ s, TightFold G s ↔ ∃ k, s = 3*g*k ∧ Generated u v k) ∧
      FirstFold G (3*(g*u)) ∧ tightGcd G = 3*g ∧ ShiftSet G (3*g) ∧
      Missing G (3*g) (3*g*(u*v-u-v)) := by
  have hb : free.bits = 0 := by simp [Band.bits,free]
  obtain ⟨G,i,j,L,w,e⟩ := Rounded.pair free hg (by omega : 0 < u) (by omega) hc ht
    (N := N) (by rw [hb]; omega)
  have d := w.pair_gcd e hc
  exact ⟨G,i,j,L,w,w.steps e,w.first hg (by omega) he e (free_fits _),d,d ▸ all_shifts i G,
    w.last e hg hu (hu.trans_le he) hc⟩

theorem long_delay (hn : 221263+63000*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (i j : Fin N) (L : List Band), Window G i j free L ∧
      FirstFold G 6 ∧ tightGcd G = 3 ∧ ShiftSet G 3 ∧
      Missing G 3 (3*(2*2^t-1)) ∧
      ∀ T d r, 0 < d → Shifts (foldPrice G) T d r → 3*2^t < T := by
  have ht : 0 < 2^t := by positivity
  have hc : Nat.Coprime 2 (2*2^t+1) := by
    rw [Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  have he : 1*(2*(2*2^t+1)) ≤ 2^(t+3) := by rw [pow_add]; norm_num; omega
  obtain ⟨G,i,j,L,w,_,f,g,s,h⟩ := two_generators (by decide : 0 < 1)
    (by decide : 1 < 2) (by omega) hc he (N := N) (by omega)
  have a : Missing G 3 (3*(2*2^t-1)) := by
    rw [show 2*2^t-1 = 2*(2*2^t+1)-2-(2*2^t+1) by omega]
    exact h
  refine ⟨G,i,j,L,w,f,g,s,a,?_⟩
  intro T d r hd z
  have b : Missing G (tightGcd G) (3*(2*2^t-1)) := g.symm ▸ a
  have := b.delay hd z
  omega

end FracDenom.Rounded
