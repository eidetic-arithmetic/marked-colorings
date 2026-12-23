/-
A final missing multiple of the period forces every positive
eventual affine recursion to start strictly later.
-/
import FracDenom.GapClassify

open SimpleGraph
namespace FracDenom.Rounded

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {L : List Band} {N g u v a b m s t d T r : ℕ}

theorem generated_iff :
    Generated u v m ↔ m ∈ AddSubmonoid.closure ({u,v} : Set ℕ) := by
  rw [AddSubmonoid.mem_closure_pair]
  simp only [Generated,smul_eq_mul,mul_comm _ u,mul_comm _ v,eq_comm (a := m)]

theorem final_gap (hu : 1 < u) (hv : 1 < v) (hc : u.Coprime v) :
    ¬ Generated u v (u*v-u-v) ∧ ∀ m > u*v-u-v, Generated u v m := by
  simp only [generated_iff]
  exact frobeniusNumber_iff.mp (frobeniusNumber_pair hc hu hv)

def Missing (G : SimpleGraph V) (p s : ℕ) :=
  p ∣ s ∧ ¬ TightFold G s ∧ ∀ m, s < m → p ∣ m → TightFold G m

theorem Missing.delay (h : Missing G (tightGcd G) s) (hd : 0 < d)
    (f : Shifts (foldPrice G) T d r) : s < T := by
  obtain ⟨e,u⟩ := foldPrice.necessary f
  by_contra! g
  have a := foldPrice.tight_iff.mp (h.2.2 (s+d) (by omega) (dvd_add h.1 u))
  rw [f _ g,Nat.cast_add,e,Nat.cast_add,mul_add] at a
  exact h.2.1 (foldPrice.tight_iff.mpr (add_right_cancel a))

theorem Window.steps (w : Window G i j free L)
    (h : ∀ m, Fits L m ↔ Scale g u v m) (s : ℕ) :
    TightFold G s ↔ ∃ k, s = 3*g*k ∧ Generated u v k := by
  rw [w.orders]
  constructor
  · rintro ⟨m,rfl,f⟩
    obtain ⟨k,rfl,l⟩ := (h _).mp (fits_cons.mp f).2
    exact ⟨k,(mul_assoc _ _ _).symm,l⟩
  rintro ⟨k,rfl,l⟩
  exact ⟨g*k,mul_assoc _ _ _,fits_cons.mpr ⟨free_fits _,(h _).mpr ⟨k,rfl,l⟩⟩⟩

theorem Window.pair_gcd (w : Window G i j free L)
    (h : ∀ m, Fits L m ↔ Scale g u v m) (hc : u.Coprime v) :
    tightGcd G = 3*g := by
  have a := ((w.steps h _).mpr ⟨u,rfl,Generated.left _ _⟩).gcd
  have b := ((w.steps h _).mpr ⟨v,rfl,Generated.right _ _⟩).gcd
  have d := Nat.dvd_gcd a b
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at d
  exact Nat.dvd_antisymm d (w.base_dvd h)

theorem Window.last (w : Window G i j free L)
    (h : ∀ m, Fits L m ↔ Scale g u v m)
    (hg : 0 < g) (hu : 1 < u) (hv : 1 < v) (hc : u.Coprime v) :
    Missing G (3*g) (3*g*(u*v-u-v)) := by
  have gp : 0 < 3*g := by positivity
  obtain ⟨n,y⟩ := final_gap hu hv hc
  refine ⟨dvd_mul_right _ _,?_,?_⟩
  · intro f
    obtain ⟨k,e,a⟩ := (w.steps h _).mp f
    exact n ((Nat.eq_of_mul_eq_mul_left gp e).symm ▸ a)
  rintro _ e ⟨k,rfl⟩
  exact (w.steps h _).mpr ⟨k,rfl,y _ (Nat.lt_of_mul_lt_mul_left e)⟩

end FracDenom.Rounded
