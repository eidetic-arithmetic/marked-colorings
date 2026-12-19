/-
A width-free lower bound, using only the existence of two
colorings. They may use different palettes and different folds.
-/
import FracDenom.TwoTour

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {i j : V} {m r l u s δ z : ℕ}

theorem necessary (h : pairCount G i j s (2*s+δ) z) : WalkBounds G i j s δ z := by
  classical
  apply (walk_bounds (count_le h)).mpr
  obtain ⟨Ω,t,d,f,hn,hz⟩ := h
  have hs := toSolves f δ
  have he := distance (f.colors i) (f.colors j)
  rw [f.size,f.size,show (f.colors i ∩ f.colors j).card = z from hz ()] at he
  obtain ⟨h₁,h₂⟩ := (hs.on hn {i,j}).compare i (by simp) j (by simp)
  unfold lengths
  exact ⟨hs.consistent hn,by omega⟩

theorem bipartite (hc : G.Connected) (h : ∀ m, ¬ Loop G m) :
    HasFold G 1 2 := by
  classical
  obtain ⟨x⟩ := hc.nonempty
  let p : ∀ y, G.Walk x y := fun y => (hc.preconnected x y).some
  let f : V → Fin 2 := fun y => ⟨(p y).length%2,by omega⟩
  have he (y z) (e : G.Adj y z) : f y ≠ f z := by
    intro he
    have ha : (p y).length%2 = (p z).length%2 := congrArg Fin.val he
    let q := (p y).append (Walk.cons e (p z).reverse)
    apply h (q.length/2)
    exact ⟨x,q,by simp only [q,Walk.length_append,Walk.length_cons,Walk.length_reverse]; omega⟩
  exact ⟨Fin 2,inferInstance,Fintype.card_fin _,
    ⟨⟨fun y => {f y},fun y => rfl,fun y z e => disjoint_singleton.mpr (he y z e)⟩⟩⟩

variable [Fintype V]

theorem First.two_prices (hf : First G m) (hc : G.Connected) {t ε : ℕ}
    (ha : pairCount G i j s (2*s+δ) l) (hb : pairCount G i j t (2*t+ε) u) :
    ∃ a b, a+b+m+1 = Fintype.card V ∧ s ≤ l+a*δ ∧ u ≤ b*ε := by
  obtain ⟨p,q,a,b,hp,hq,he⟩ := hf.split hc i j
  exact ⟨a,b,he,(necessary ha).2.2.1 p hp,(necessary hb).2.2.2 q hq⟩

theorem First.span (hf : First G m) (hc : G.Connected)
    (ha : pairCount G i j s (2*s+δ) l) (hb : pairCount G i j s (2*s+δ) u) :
    s+u ≤ l+(Fintype.card V-(m+1))*δ ∧ s ≤ m*δ := by
  obtain ⟨a,b,he,h₁,h₂⟩ := hf.two_prices hc ha hb
  obtain ⟨x,p,hp⟩ := hf.1
  rw [show Fintype.card V-(m+1) = a+b by omega,Nat.add_mul]
  exact ⟨by omega,(necessary ha).2.1 p hp⟩

theorem Spectrum.lower (h : Spectrum G i j r l u) (hc : G.Connected) :
    2*r+1+(u-l) ≤ Fintype.card V := by
  classical
  rcases alternatives G with he|⟨m,hf⟩
  · obtain ⟨Ω,t,hn,⟨c⟩⟩ := bipartite hc he
    have hy : pairCount G i j 1 (2*1+0) (c.joint i j) := ⟨Ω,t,_,c,hn,fun _ => rfl⟩
    have := ((h.test 1 0 _).mp hy).2.1
    omega
  · obtain ⟨h₁,h₂⟩ := hf.span (δ := 1) hc h.ends.low h.ends.high
    have := h.order
    have := hf.size
    omega

end FracDenom.Two
