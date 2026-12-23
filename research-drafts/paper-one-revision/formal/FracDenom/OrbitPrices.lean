/-
A single finite graph prices every fold through the cutoff, with arbitrary one-name surcharges at primary folds.
-/
import FracDenom.OrbitCompensate
import FracDenom.PentagonImplication

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}


variable {E : Finset ℕ}

abbrev bank (p : Band) (L : ℕ) (E : Finset ℕ) := trial p (designation p L) E

theorem bank_has (hs : 0 < s) (hl : s ≤ L) :
    HasFold (bank p L E) s n ↔
     (p.q*s < p.h*n ∧ ∀ a ∈ E, s = fold p a → n ≠ size p a) := by
  refine ⟨fun v => ⟨fits.mp (strict_trial hs v),?_⟩,fun h =>
    fulfill (sufficient_stock p L) hl h.1 h.2⟩
  rintro a ha rfl rfl
  exact (enabled_iff.mp v).2 ha

theorem bank_price (hs : 0 < s) (hl : s ≤ L) :
    foldPrice (bank p L E) s = budget p s + if s ∈ E.image (fold p) then 1 else 0 := by
  classical
  have hw := (bank_has hs hl).mp (foldPrice.has (bank p L E) s)
  have hu := fits.mpr hw.1
  split_ifs with he
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    rw [budget_fold] at hu ⊢
    exact le_antisymm (supply_raised (sufficient_stock p L) E hl).bound
      (Nat.succ_le_of_lt (hu.lt_of_ne (hw.2 a ha rfl).symm))
  rw [add_zero]
  exact le_antisymm (fulfill (sufficient_stock p L) hl (tight p s)
    (E := E) (fun a ha he' => (he (mem_image.mpr ⟨a,ha,he'.symm⟩)).elim)).bound hu

theorem independent_bounds {H : Finset (ℕ × ℕ)} (hh : ∀ z ∈ H, p.q*z.1 < p.h*z.2)
    (hv : p.h*n = p.q*t+1) : Pentagon.Entails H t n ↔ (t,n) ∈ H := by
  refine ⟨fun he => ?_,fun hm _ _ _ hu => hu _ hm⟩
  obtain ⟨a,rfl,rfl⟩ := unit_excess hv
  by_contra hn
  let L := H.sup Prod.fst
  have hu : HasFold (bank p L {a}) (fold p a) (size p a) := by
    apply he _ inferInstance
    intro z hz
    refine fulfill (sufficient_stock p L) (le_sup (f := Prod.fst) hz) (hh z hz) ?_
    intro b hb hs hc
    obtain rfl := mem_singleton.mp hb
    exact hn ((Prod.ext hs hc : z = (fold p b,size p b)) ▸ hz)
  exact (enabled_iff.mp hu).2 (mem_singleton_self _)

end FracDenom.Orbit
