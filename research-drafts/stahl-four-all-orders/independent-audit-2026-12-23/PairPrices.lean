import Std

namespace StahlPrices

def c2 (n : Nat) := n*(n-1)/2
def c3 (n : Nat) := n*(n-1)*(n-2)/6
def c4 (n : Nat) := n*(n-1)*(n-2)*(n-3)/24
def leaves (n t : Nat) := c3 (n-1)-c3 (n-1-t)

structure Profile where
  edges : Nat := 0
  e1 : Nat := 0
  e2 : Nat := 0
  e3 : Nat := 0
  e4 : Nat := 0
  deriving Repr

def Profile.add (p : Profile) (x : Nat) : Profile :=
  ⟨p.edges+c2 x, p.e1+x, p.e2+x*p.e1, p.e3+x*p.e2, p.e4+x*p.e3⟩

/-- Enumerate integer partitions in nonincreasing order. Fuel decreases
    on every positive part, so n units of fuel suffice. -/
def partitions : Nat → Nat → Nat → Profile → List Profile
  | fuel+1, left, cap, p =>
    if left == 0 then [p] else
    ((List.range (min left cap)).map (·+1)).flatMap
      (fun x => partitions fuel (left-x) x (p.add x))
  | 0, left, _, p => if left == 0 then [p] else []

def profiles (n : Nat) := partitions n n n {}

def floorPrice (m price : Nat) : Nat :=
  ((profiles m).map (fun p => 100*p.e4 + price*p.edges)).foldl min (100*c4 m)

def extra (n t : Nat) : Nat :=
  match t with
  | 0 => 13*n-69
  | 1 => 9*n-52
  | 2 => min (4*(n-3)-9) (leaves n 4+2-c2 (n-6)-leaves n 2)
  | 3 => n-4
  | _ => 1

def bill (n m w price t : Nat) : Nat :=
  ((List.range (t+1)).map (fun a =>
    100*extra n t + w*(leaves n t-leaves m a)+price*a)).foldl max 0

structure Row where
  n : Nat
  E : Nat
  z : Nat
  w : Nat
  price : Nat
  margin : Nat
  deriving Repr

def sides (r : Row) : Nat × Nat :=
  let m := r.n-r.z
  let b := r.n+r.E-7
  let c := if b ≤ 14 then 5 else 3
  let bills := (List.range 5).map (bill r.n m r.w r.price)
  let cost := c*((bills.take 4).foldl max 0)+(b-c)*(bills.foldl max 0)
  let demand := c4 r.n + r.E*c3 (r.n-1)-c4 m
  (floorPrice m r.price+r.w*demand,cost)

def verifies (r : Row) : Bool :=
  let (l,h) := sides r
  0 < r.margin && l == h+r.margin

def rows : List Row := [
  ⟨14, 3, 1, 64, 2624, 116⟩,
  ⟨15, 3, 1, 60, 3030, 2660⟩,
  ⟨16, 3, 1, 56, 3416, 6676⟩,
  ⟨16, 3, 2, 56, 2828, 1428⟩,
  ⟨16, 4, 1, 58, 3538, 15938⟩,
  ⟨16, 4, 2, 60, 3030, 10780⟩,
  ⟨16, 4, 3, 66, 2706, 6946⟩,
  ⟨16, 4, 4, 77, 2502, 4368⟩,
  ⟨17, 2, 1, 52, 3770, 1180⟩,
  ⟨17, 3, 1, 52, 3770, 12520⟩,
  ⟨17, 3, 2, 52, 3172, 5912⟩,
  ⟨17, 3, 3, 52, 2626, 696⟩,
  ⟨18, 2, 1, 49, 4165, 8912⟩,
  ⟨18, 3, 1, 49, 4165, 22826⟩,
  ⟨18, 3, 2, 49, 3553, 12500⟩,
  ⟨18, 3, 3, 49, 2989, 5910⟩,
  ⟨19, 1, 1, 46, 4531, 2148⟩,
  ⟨19, 2, 1, 46, 4531, 18792⟩,
  ⟨19, 2, 2, 46, 3910, 6560⟩,
  ⟨19, 3, 1, 47, 4630, 30015⟩,
  ⟨19, 3, 2, 46, 3910, 17732⟩,
  ⟨19, 3, 3, 46, 3335, 7652⟩,
  ⟨20, 1, 1, 41, 4633, 10180⟩,
  ⟨20, 2, 1, 44, 4972, 25520⟩,
  ⟨20, 2, 2, 44, 4334, 11120⟩,
  ⟨20, 3, 1, 51, 5763, 45685⟩,
  ⟨20, 3, 2, 44, 4334, 31040⟩,
  ⟨20, 3, 3, 44, 3740, 18992⟩,
  ⟨21, 1, 1, 40, 5140, 18080⟩,
  ⟨21, 2, 1, 42, 5397, 40980⟩,
  ⟨21, 2, 2, 41, 4633, 24164⟩,
  ⟨21, 3, 1, 51, 6554, 66152⟩,
  ⟨21, 3, 2, 51, 5763, 48447⟩,
  ⟨21, 3, 3, 42, 4137, 33374⟩,
  ⟨22, 1, 1, 39, 5655, 36335⟩,
  ⟨22, 2, 1, 40, 5800, 63120⟩,
  ⟨22, 2, 2, 40, 5140, 40820⟩,
  ⟨22, 3, 1, 49, 7105, 95197⟩,
  ⟨22, 3, 2, 51, 6553, 71258⟩,
  ⟨22, 3, 3, 51, 5763, 53555⟩,
  ⟨23, 1, 1, 38, 6175, 58428⟩,
  ⟨23, 2, 1, 48, 7800, 91056⟩,
  ⟨23, 2, 2, 38, 5510, 64076⟩,
  ⟨24, 1, 1, 36, 6516, 85164⟩,
  ⟨24, 2, 1, 47, 8507, 125921⟩,
  ⟨24, 2, 2, 48, 7800, 94544⟩,
  ⟨25, 1, 1, 35, 7018, 116518⟩,
  ⟨25, 2, 1, 47, 9424, 168220⟩,
  ⟨25, 2, 2, 47, 8507, 132336⟩,
  ⟨26, 1, 1, 45, 9945, 161620⟩,
  ⟨26, 2, 1, 46, 10166, 221760⟩,
  ⟨26, 2, 2, 47, 9424, 178252⟩,
  ⟨27, 1, 1, 45, 10913, 216885⟩,
  ⟨28, 1, 1, 45, 11925, 281345⟩,
  ⟨29, 1, 1, 45, 12983, 356635⟩,
  ⟨30, 1, 1, 44, 13772, 447068⟩,
  ⟨31, 1, 1, 43, 14556, 550941⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_margin : verifies ⟨14,3,1,64,2624,116⟩ = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_eight_margins : (rows.take 8).all verifies = true := by decide

#print axioms first_margin
#print axioms first_eight_margins
#eval rows.length
#eval rows.all verifies

end StahlPrices
