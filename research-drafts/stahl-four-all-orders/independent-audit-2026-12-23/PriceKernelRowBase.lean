import PriceKernelBase
namespace StahlPrices

/-- Only the partition floor has been replaced by a supplied number. The
    remaining finite arithmetic uses the original formulas without alteration. -/
def sidesWith (r : Row) (f : Nat) : Nat × Nat :=
  let m := r.n-r.z
  let b := r.n+r.E-7
  let c := if b ≤ 14 then 5 else 3
  let bills := (List.range 5).map (bill r.n m r.w r.price)
  let cost := c*((bills.take 4).foldl max 0)+(b-c)*(bills.foldl max 0)
  let demand := c4 r.n + r.E*c3 (r.n-1)-c4 m
  (f+r.w*demand,cost)

def verifiesWith (r : Row) (f : Nat) : Bool :=
  let (l,h) := sidesWith r f
  0 < r.margin && l == h+r.margin

theorem verifies_of_floor_eq (r : Row) (f : Nat)
    (hf : floorPrice (r.n-r.z) r.price = f) (hv : verifiesWith r f = true) :
    verifies r = true := by
  simpa only [verifies, sides, verifiesWith, sidesWith, hf] using hv

#print axioms verifies_of_floor_eq
end StahlPrices
