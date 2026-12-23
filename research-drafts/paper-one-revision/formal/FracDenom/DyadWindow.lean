/-
All reduced prices in a closed interval and every intersection
on each dyadic refinement. The same graph witnesses the specified
fold and supports the universal statement at every multiple.
-/
import FracDenom.DyadPin

open SimpleGraph
namespace FracDenom.Dyad

variable {s r t p q u x N : ℕ}

theorem coprime (h : Nat.Coprime p q) (hp : p = 8*s+3*r) (hq : q = 3*s+r) :
    Nat.Coprime s r := by
  have hs := Nat.gcd_dvd_left s r
  have hr := Nat.gcd_dvd_right s r
  have h₁ : s.gcd r ∣ p := hp.symm ▸ dvd_add (dvd_mul_of_dvd_right hs 8)
    (dvd_mul_of_dvd_right hr 3)
  have h₂ : s.gcd r ∣ q := hq.symm ▸ dvd_add (dvd_mul_of_dvd_right hs 3) hr
  exact Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂)

theorem window (hq : 0 < q) (hc : Nat.Coprime p q)
    (hl : 8*q ≤ 3*p) (hh : 133*p ≤ 355*q)
    (ht : (3*q-p)*2^u ≤ 2^t) (hx : x ≤ 4*(q*2^u)) (hn : 1196+720*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (i j : Fin N), Pin G i j (4*(p*2^u)) (4*(q*2^u)) x := by
  let s := 3*q-p
  let r := 3*p-8*q
  have h : 0 < s ∧ 44*r ≤ s ∧ p = 8*s+3*r ∧ q = 3*s+r := by unfold s r; omega
  obtain ⟨hs,hb,hp,hq'⟩ := h
  have hsr := coprime hc hp hq'
  let a := 4*(s*2^u)
  let b := 4*(r*2^u)
  have ha : 0 < a := by unfold a; positivity
  have ep : 4*(p*2^u) = 8*a+3*b := by unfold a b; rw [hp]; ring
  have eq : 4*(q*2^u) = 3*a+b := by unfold a b; rw [hq']; ring
  have buildAll (z) (hz : z ≤ 3*a+b) : Code a b z (592+360*t) := by
    apply reduced_count hb hs hsr u ht
    unfold a b at hz
    omega
  obtain ⟨G,i,j,l,hf⟩ := build buildAll (show x ≤ 3*a+b by omega) (N := N) (by omega)
  rw [ep,eq]
  exact ⟨G,i,j,hf.pin (by omega) (by omega)⟩

theorem scales (hq : 0 < q) (hc : Nat.Coprime p q) (hl : 8*q ≤ 3*p) (hh : 133*p ≤ 355*q)
    (hx : x ≤ q*2^u) (hn : 1196+720*(Nat.clog 2 (3*q-p)+u) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (i j : Fin N),
      Pin G i j (4*(p*2^u)) (4*(q*2^u)) (4*x) ∧ fracChromaticNumber G = (p:ℝ)/q ∧
      ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
        eventMass f.w {i} {j} = (x:ℝ)/(q*2^u) := by
  have ht : (3*q-p)*2^u ≤ 2^(Nat.clog 2 (3*q-p)+u) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
  obtain ⟨G,i,j,h⟩ := window hq hc hl hh ht (Nat.mul_le_mul_left 4 hx) hn
  refine ⟨G,i,j,h,?_,?_⟩
  · rw [h.price]; push_cast; field_simp
  intro f hf
  rw [(h.optimal f hf).2.2]; push_cast; field_simp

theorem arbitrary {d j : ℕ} (hd : 0 < d) (hj : j ≤ d)
    (hn : 6956+720*Nat.clog 2 d ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (i l : Fin N),
      Pin G i l (4*(1080*d+1)) (4*(405*d)) (4*(405*j)) ∧
      fracChromaticNumber G = 8/3+1/(405*(d:ℝ)) ∧
      ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
        eventMass f.w {i} {l} = (j:ℝ)/d := by
  have hc : Nat.Coprime (1080*d+1) (405*d) := by
    let u := 1080*d+1
    let v := 405*d
    have hu := Nat.gcd_dvd_left u v
    have hv := Nat.gcd_dvd_right u v
    have he : u.gcd v ∣ 3 := by
      rw [show 3 = 3*u - 8*v by unfold u v; omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
    have hi := Nat.dvd_sub hu (dvd_mul_of_dvd_left he (360*d))
    exact Nat.eq_one_of_dvd_one (by rwa [show u-3*(360*d) = 1 by unfold u; omega] at hi)
  have hq : 0 < 405*d := by omega
  have ht : Nat.clog 2 (3*(405*d)-(1080*d+1)) ≤ Nat.clog 2 d+8 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) d
    omega
  obtain ⟨G,i,l,h,hv,hr⟩ := scales (N := N) (x := 405*j) (u := 0) hq hc
    (by omega) (by omega) (by omega) (by omega)
  simp only [pow_zero,mul_one] at h hr
  refine ⟨G,i,l,h,?_,?_⟩
  · rw [hv]; push_cast; field_simp; ring
  intro f hf
  rw [hr f hf]; push_cast; field_simp

end FracDenom.Dyad
