/-
The cost of making one spare symbol erase a forced overlap through a
prescribed fold. The whole forced mass can be one while the price of
vetoing it is as small as the determinant bound allows in order.
-/
import FracDenom.Pinned

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors Base3
variable {V W C E : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a v : V}
    {p q L s z : ℕ}

abbrev single (v : V) : Unit → V := fun _ => v

structure RangeForces (G : SimpleGraph V) (a v : V) (p q L : ℕ) : Prop extends Forces G a v p q where
  box : OpenBox G a (single v) L

lemma Pins.lift {Y : Sys W C E} {w : W} {b : W → V} (h : Pins Y w p q) (hq : 0 < q)
    (hr : Horizon Y L G a b) : RangeForces G a (b w) p q L := by
  obtain ⟨σ,hσ,hp⟩ := h.exact
  obtain ⟨l,hl⟩ := ((hr.tight q hq (freq σ)).mpr ⟨σ,hσ,fun _ => rfl⟩).toInt
  refine ⟨⟨hr.chi,hr.degree,hr.connected,hr.triangles,hr.left,hr.right w,
    fun he => hr.ports.away w (Or.inl he.symm),hr.joined w,?_,l,(hl w).trans hp⟩,?_⟩
  · intro f hf
    obtain ⟨Ω,j,μ,τ,ht,he⟩ := (hr.real (fun i => eventMass f.w {a} {b i})).mp ⟨f,hf,fun _ => rfl⟩
    exact (he w).symm.trans (h.value Ω j μ τ ht)
  · exact hr.box.restrict (v := fun _ : Unit => w) (fun _ _ _ => Subsingleton.elim _ _)

theorem range_forcing (p q L : ℕ) (hq : 0 < q) (hp : p ≤ q) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (x y : U),
      RangeForces H x y p q L ∧
      (Fintype.card U : ℝ) ≤ 175392000 * forcingSize q + 14256000 * forcingSize L := by
  classical
  obtain ⟨W,C,E,i,j,k,Y,w,hpin,hn⟩ := pinned p q hq hp
  obtain ⟨σ,hσ,-⟩ := hpin.exact
  have hne : Image Y (mass (fun _ : Fin q => 1 / (q : ℝ)) σ) :=
    ⟨Fin q,inferInstance,_,σ,batch_uniform hσ hq,fun w => rfl⟩
  obtain ⟨U,e,d,H,x,y,hH,hN⟩ := horizon Y hne L
  refine ⟨U,e,d,H,x,y w,hpin.lift hq hH,?_⟩
  have he : 410 + 1390 * Fintype.card W + 99 * Fintype.card C ≤
      232 * Fintype.card (Tab W C E × Fin 3) := by
    simp only [Tab,Wire,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
      Fintype.card_fin,Fintype.card_bool]
    omega
  have hr : (410 : ℝ) + 1390 * Fintype.card W + 99 * Fintype.card C ≤
      232 * (Fintype.card (Tab W C E × Fin 3) : ℝ) := by exact_mod_cast he
  linarith

lemma Forces.cross (h : Forces G a v p q) (hq : 0 < q) (hs : 0 < s)
    (l : IntColoring G 3 s) : intEvent l.w {a} {v} * q = p * s := by
  have he := h.mass (l.toFrac hs) (by rw [IntColoring.toFrac_weight]; norm_num)
  rw [IntColoring.toFrac_event,div_eq_div_iff (by positivity) (by positivity)] at he
  exact_mod_cast he

namespace RangeForces
variable (h : RangeForces G a v p q L)
include h

theorem exact (hq : 0 < q) (hc : p.Coprime q) (hs : 0 < s) (z : ℕ) :
    Occurs G a (single v) s (3*s) (fun _ => z) ↔ z*q = p*s := by
  constructor
  · intro ho
    obtain ⟨l,hl⟩ := ho.toInt
    exact (hl () ▸ h.cross hq hs l : z*q = p*s)
  · intro he
    have hd : q ∣ s := hc.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
    obtain ⟨l⟩ := (h.scales hq hc s).mpr hd
    exact Occurs.ofInt (h.triangles _) (fun _ => h.triangles _) l
      (fun _ => Nat.eq_of_mul_eq_mul_right hq ((h.cross hq hs l).trans he.symm))

theorem minimum (hq : 0 < q) (hc : p.Coprime q) (hs : 0 < s) (hl : s ≤ L) (hz : z ≤ s) :
    LeastPalette G a (single v) s (fun _ => z) (if z*q = p*s then 3*s else 3*s+1) :=
  (h.box s hs hl _ (fun _ => hz)).minimum (h.triangles _) (h.exact hq hc hs z)

theorem veto (hq : 0 < q) (hp : 0 < p) (hL : 0 < L) :
    ¬ G.Adj a v ∧ 3 < fracChromaticNumber (G ⊔ edge a v) ∧
    fracChromaticNumber (G ⊔ edge a v) ≤ 3 + 1 / (L : ℝ) ∧
    ∀ c : ℤ, ∀ d : ℕ, 0 < d → fracChromaticNumber (G ⊔ edge a v) = c / d → L ≤ d := by
  obtain ⟨hna,hlt,-⟩ := h.toForces.veto hq hp
  have hu := (h.box L hL le_rfl 0 (fun _ => Nat.zero_le _)).veto hL (i := ()) rfl
  exact ⟨hna,hlt,hu,fun _ _ hd he => gap_denominator hL hlt hu hd he⟩


/-- One period of complete freedom suffices to price every fold. -/
theorem folds (hq : 0 < q) (hc : p.Coprime q) (hL : q ≤ L) (s : ℕ) :
    LeastFold G s (if q ∣ s then 3*s else 3*s+1) := by
  have he (t) : HasFold G t (3*t) ↔ q ∣ t := hasFold_mul_iff.trans (h.scales hq hc t)
  have hl (n) (hn : HasFold G s n) : 3*s ≤ n := by
    obtain ⟨A,_,rfl,⟨f⟩⟩ := hn
    classical
    exact f.lower (h.triangles a)
  split
  · exact ⟨(he _).mpr ‹q ∣ s›,hl⟩
  · refine ⟨?_,fun n hn => ?_⟩
    · let d := s % q
      let t := q * (s / q)
      have hd : 0 < d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ‹¬ q ∣ s›)
      have ht : t + d = s := Nat.div_add_mod s q
      obtain ⟨z,hz⟩ := (hasFold_iff G a (single v) t _).mp
        ((he t).mpr (dvd_mul_right _ _))
      have hh := hz.add (h.box d hd ((Nat.mod_lt s hq).le.trans hL) 0 (fun _ => Nat.zero_le _))
      rw [ht,show 3*t+(3*d+1)=3*s+1 by omega] at hh
      exact (hasFold_iff _ _ _ _ _).mpr ⟨_,hh⟩
    · have : n ≠ 3*s := fun en => ‹¬ q ∣ s› ((he s).mp (en ▸ hn))
      have := hl n hn
      omega

end RangeForces

/-- Neither lower bound requires a degree restriction. A missing zero
corner suffices for positive mass, and a missing unit corner for zero. -/
theorem forcing_box_lower (hχ : fracChromaticNumber G = 3) (hq : 0 < q)
    (hc : p.Coprime q) (hL : 0 < L) (hb : OpenBox G a (single v) L)
    (hm : ∀ f : FracColoring G, f.weight = 3 → eventMass f.w {a} {v} = (p : ℝ) / q) :
    q^2 ≤ Fintype.card V ^ Fintype.card V ∧ L^2 ≤ Fintype.card V ^ Fintype.card V := by
  refine ⟨forced_mass_denominator G {a} {v} hq hc (fun f hf => hm f (hf.trans hχ)),?_⟩
  by_cases hp : p = 0
  · apply hb.bound hL hχ (u := fun _ => true)
    rintro ⟨f,hf,he⟩
    have eq := (hm f hf).symm.trans (he ())
    simp [hp,Corner.point] at eq
  · apply hb.bound hL hχ (u := fun _ => false)
    rintro ⟨f,hf,he⟩
    have eq := (hm f hf).symm.trans (he ())
    simp [hp,hq.ne',Corner.point] at eq

theorem sharp_folds (q : ℕ) (hq : 0 < q) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      H.Connected ∧ (∀ v, TriangleAt H v) ∧ fracChromaticNumber H = 3 ∧ DegLE H 4 ∧
      FirstFold H q ∧ (∀ s, LeastFold H s (if q ∣ s then 3*s else 3*s+1)) ∧
      (Fintype.card U : ℝ) ≤ 189648000 * forcingSize q := by
  obtain ⟨U,j,k,H,x,y,h,hN⟩ := range_forcing 1 q q hq hq
  have hc := Nat.coprime_one_left q
  exact ⟨U,j,k,H,h.connected,h.triangles,h.chi,h.degree,first_of_multiples hq (h.tight hq hc),
    h.folds hq hc le_rfl,by linarith⟩

end FracDenom.Direct
