import PriceKernelMinimum
namespace StahlPrices

theorem e4_two_add (p : Profile) (a b : Nat) :
    ((p.add a).add b).e4 = p.e4 + (a+b)*p.e3 + a*b*p.e2 := by
  change p.e4 + a*p.e3 + b*(p.e3+a*p.e2) = _
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem twice_c2 (n : Nat) : 2*c2 n = n*(n-1) := by
  unfold c2
  have hm : (n*(n-1))%2=0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n with hz | ho
    · simp [hz]
    · have h : (n-1)%2=0 := by omega
      simp [h]
  have h := Nat.div_add_mod (n*(n-1)) 2
  omega

theorem c2_succ (n : Nat) : c2 (n+1) = c2 n+n := by
  by_cases hz : n=0
  · subst n
    decide
  · have hn : 1 ≤ n := by omega
    have hl : n ≤ n*n := by
      simpa using Nat.mul_le_mul_left n hn
    have h := twice_c2 n
    have h' := twice_c2 (n+1)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one] at h
    rw [show n+1-1=n by omega, Nat.add_mul, Nat.one_mul] at h'
    omega

theorem c2_add (a b : Nat) : c2 (a+b) = c2 a+c2 b+a*b := by
  induction b with
  | zero => simp [c2]
  | succ b ih =>
    rw [Nat.add_succ]
    change c2 ((a+b)+1) = c2 a+c2 (b+1)+a*(b+1)
    rw [c2_succ, c2_succ, ih, Nat.mul_add, Nat.mul_one]
    omega

/-- At fixed total part size, the loss or saving depends affinely on ab.
    The equation avoids subtraction even when the signed coefficient is negative. -/
theorem twoPart_price_affinity (p : Profile) (a b price : Nat) :
    profileValue price ((p.add a).add b) + price*(a*b) =
      profileValue price (p.add (a+b)) + (100*p.e2)*(a*b) := by
  unfold profileValue
  rw [e4_two_add]
  change 100*(p.e4 + (a+b)*p.e3 + a*b*p.e2) + price*(p.edges+c2 a+c2 b) + price*(a*b) =
    100*(p.e4 + (a+b)*p.e3) + price*(p.edges+c2 (a+b)) + (100*p.e2)*(a*b)
  simp only [c2_add, Nat.mul_add]
  ac_rfl

/-- When the slope is nonnegative, merging the two parts is nonincreasing. -/
theorem merge_no_increase (p : Profile) (a b price : Nat)
    (h : price ≤ 100*p.e2) :
    profileValue price (p.add (a+b)) ≤ profileValue price ((p.add a).add b) := by
  have h1 := twoPart_price_affinity p a b price
  have h2 := Nat.mul_le_mul_right (a*b) h
  omega

/-- When the slope is nonpositive, increasing the product at fixed total
    part size is nonincreasing. This is the numerical balancing step. -/
theorem balance_no_increase (p : Profile) (a b c d price : Nat)
    (hs : a+b = c+d) (hc : 100*p.e2 ≤ price) (hp : a*b ≤ c*d) :
    profileValue price ((p.add c).add d) ≤ profileValue price ((p.add a).add b) := by
  let delta := c*d-a*b
  have hm : c*d = a*b + delta := by unfold delta; omega
  have ha := twoPart_price_affinity p a b price
  have hb := twoPart_price_affinity p c d price
  rw [← hs, hm, Nat.mul_add, Nat.mul_add] at hb
  have h := Nat.mul_le_mul_right delta hc
  omega

/-- Profile coordinates are invariant under permuting the chosen parts. -/
theorem add_swap (p : Profile) (a b : Nat) :
    (p.add a).add b = (p.add b).add a := by
  cases p
  unfold Profile.add
  congr 1 <;> simp only [Nat.mul_add] <;> ac_rfl

theorem profile_perm {xs ys : List Nat} (hp : xs.Perm ys) (p : Profile) :
    xs.foldl Profile.add p = ys.foldl Profile.add p :=
  hp.foldl_eq' (fun x _ y _ z => add_swap z x y) p

theorem product_balance (a b : Nat) (h : b+1 < a) :
    a*b < (a-1)*(b+1) := by
  have hab : b ≤ a*b := by
    simpa using Nat.mul_le_mul_right b (show 1 ≤ a by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_sub_right_distrib, Nat.one_mul]
  omega

theorem unit_balance_no_increase (p : Profile) (a b price : Nat)
    (hgap : b+1 < a) (hc : 100*p.e2 ≤ price) :
    profileValue price ((p.add (a-1)).add (b+1)) ≤
      profileValue price ((p.add a).add b) :=
  balance_no_increase p a b (a-1) (b+1) price
    (by omega) hc (Nat.le_of_lt (product_balance a b hgap))

#print axioms twoPart_price_affinity
#print axioms profile_perm
#print axioms unit_balance_no_increase
#print axioms merge_no_increase
#print axioms balance_no_increase
end StahlPrices
