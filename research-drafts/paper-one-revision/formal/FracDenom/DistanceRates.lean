/-
Arbitrary initial integer charges are compatible with every
pair of rational asymptotic charges in the metric triangle.
The constructed graphs can keep all three tight sets equal.
-/
import FracDenom.DistanceModel
import FracDenom.ChangesPrefix

open SimpleGraph
namespace FracDenom.Distance
open Changes Girth

variable {p D L u v q : ℕ} {a b : ℕ → ℕ}

theorem tail_cap (hq : 0 < q) (hu : left D*u + right D*v ≤ q) (s : ℕ) :
    need (left D) (u*s/q) + need (right D) (v*s/q) ≤ s := by
  refine (Nat.add_le_add (Nat.sub_le ..) (Nat.sub_le ..)).trans ?_
  apply le_of_mul_le_mul_left _ hq
  have he := Nat.mul_le_mul_right s hu
  rw [add_mul,mul_assoc,mul_assoc] at he
  rw [mul_add,mul_left_comm q (left D),mul_left_comm q (right D)]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
    (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))).trans he

theorem initial (hD : 2 ≤ D)
    (h : ∀ s ≤ L, need (left D) (a s) + need (right D) (b s) ≤ s)
    (hq : 0 < q) (hu : left D*u + right D*v ≤ q) :
    Plan D (Changes.step L q) (after L q u a) (after L q v b) := by
  refine ⟨hD,Nat.mul_pos hq (Nat.succ_pos _),?_,fun _ => after_shift hq _ _,
    fun _ => after_shift hq _ _⟩
  intro s
  by_cases hs : s ≤ L
  · simpa [after,hs] using h s hs
  simpa [after,hs] using tail_cap hq hu s

theorem prescribe (hD : 2 ≤ D)
    (h : ∀ s ≤ L, need (left D) (a s) + need (right D) (b s) ≤ s)
    (hq : 0 < q) (hu : left D*u + right D*v ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      G.Connected ∧ Far G D x y ∧ (∃ t : G.Walk x y, t.length = D) ∧
      Pair G x y (after L q u a) (after L q v b) ∧
      fracChromaticNumber (G ⊔ edge x y) = fracChromaticNumber G + (u:ℝ)/q ∧
      fracChromaticNumber (Changes.identify G x y) = fracChromaticNumber G + (v:ℝ)/q := by
  classical
  have hh := initial hD h hq hu
  obtain ⟨V,i,G,x,y,hc,hf,hw,he⟩ := hh.exact
  refine ⟨_,i,inferInstance,_,_,_,hc,hf,hw,he,?_⟩
  simpa only [after_ratio hq] using he.gains hh.schedule

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}

theorem rates (h : Pair G x y a b) (hD : 2 ≤ D) (hd : Far G D x y) (hc : G.Connected) :
    ∃ q u v : ℕ, 0 < q ∧ left D*u + right D*v ≤ q ∧
      fracChromaticNumber (G ⊔ edge x y) = fracChromaticNumber G + (u:ℝ)/q ∧
      fracChromaticNumber (Changes.identify G x y) = fracChromaticNumber G + (v:ℝ)/q := by
  obtain ⟨q,hq⟩ := plan h hD hd hc
  exact ⟨q,_,_,hq.positive,hq.rate,h.gains hq.schedule⟩

theorem Placed.value (h : Placed D p a b G x y) : fracChromaticNumber G = Changes.slope p :=
  Swing.value G (Nat.mul_pos (by decide : 0 < 2) h.schedule.pos)
    (fun s => by rw [h.price]; exact ordinary_le ..)
    (by rw [h.price]; exact ordinary_eq (dvd_refl _))

theorem scales (h : Plan D q a b)
    (k : Placed D (q*2) (target q (left D) a) (target q (right D) b) G x y) (s : ℕ) :
    (TightFold G s ↔ 4*q ∣ s) ∧ (TightFold (G ⊔ edge x y) s ↔ 4*q ∣ s) ∧
      (TightFold (Changes.identify G x y) s ↔ 4*q ∣ s) := by
  have hr := pair_of_targets h.distance k
  have hs := h.schedule.multiple (show 0 < 2 by decide)
  obtain ⟨he,hf⟩ := hr.gains hs
  rw [k.value] at he hf
  rw [show 4*q = 2*(q*2) by ring]
  exact ⟨(Line.zero hs.pos).scales
      (fun t => by simpa using k.price t) (by simpa using k.value) s,
    hs.first.scales (fun t => by rw [hr.joined,k.price]) he s,
    hs.second.scales (fun t => by rw [hr.merged,k.price]) hf s⟩

end FracDenom.Distance
