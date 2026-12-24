import GraphCloneCharging
namespace StahlGraphClone
open StahlFour StahlStructure StahlPrices

theorem sum_map_mul_left (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem demand_ge_length (ss : List (FourSet n)) (e : Fin n → Nat) :
    ss.length ≤ (ss.map (fun s => 1+marked e s)).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

def edgeCount (c : PairClass n) (xs : List (Fin n)) : Nat :=
  (cliqueLists c.edges (fun _ => true) xs 2).length

def billSum (cs : List (PairClass n)) (m w p : Nat) : Nat :=
  (cs.map (fun c => bill n m w p c.t)).sum

/-- Actual union graph and palette incidence accounting. The local capacity
premises are exactly the per-family estimates still to be established from
the structural classification, not an assumed aggregate price result. -/
theorem cover_pair_price_aggregate (cs : List (PairClass n))
    (xs : List (Fin n)) (hn : xs.Nodup) (outside : List (FourSet n))
    (e : Fin n → Nat) (hcover : Covers (cs.map PairClass.family) 1 e)
    (sym : ∀ c ∈ cs, ∀ u v, c.edges u v = c.edges v u)
    (w p D : Nat) (hw : w ≤ 100)
    (hD : D ≤ (outside.map (fun s => 1 + marked e s)).sum)
    (hcap : ∀ c ∈ cs,
      c.a ≤ c.t ∧
      edgeCount c xs ≤ c.a ∧
      (independentFourMasks (unionEdges cs) xs hn).countP c.family ≤ extra n c.t ∧
      (independentFourMasks (unionEdges cs) xs hn).countP c.family +
        outside.countP c.family ≤ extra n c.t + leaves n c.t - leaves xs.length c.a) :
    floorPrice xs.length p + w*D ≤ billSum cs xs.length w p := by
  let ind := independentFourMasks (unionEdges cs) xs hn
  let X : PairClass n → Nat := fun c => ind.countP c.family
  let Y : PairClass n → Nat := fun c => outside.countP c.family
  let A : PairClass n → Nat := fun c => edgeCount c xs
  have hfloor := graph_floorPrice_masks (unionEdges cs) (unionEdges_symm cs sym) xs hn p
  change floorPrice xs.length p ≤ 100*ind.length +
    p*(cliqueLists (unionEdges cs) (fun _ => true) xs 2).length at hfloor
  have hX : ind.length ≤ (cs.map X).sum :=
    Nat.le_trans (demand_ge_length ind e) (paid_cover_lower cs ind e hcover)
  have hY : D ≤ (cs.map Y).sum :=
    Nat.le_trans hD (paid_cover_lower cs outside e hcover)
  have hA : (cliqueLists (unionEdges cs) (fun _ => true) xs 2).length ≤ (cs.map A).sum :=
    union_pair_count_le cs xs hn
  have ha' := Nat.mul_le_mul_left p hA
  have hx' := Nat.mul_le_mul_left 100 hX
  have hy' := Nat.mul_le_mul_left w hY
  have hsum : floorPrice xs.length p + w*D ≤
      100*(cs.map X).sum + w*(cs.map Y).sum + p*(cs.map A).sum := by omega
  rw [← sum_map_mul_left cs X 100, ← sum_map_mul_left cs Y w, ← sum_map_mul_left cs A p,
    ← StahlFour.sum_map_add, ← StahlFour.sum_map_add] at hsum
  apply Nat.le_trans hsum
  apply sum_map_mono_nat
  intro c hc
  obtain ⟨hat,hedge,hx,hxy⟩ := hcap c hc
  have hb := class_charge_bound (X c) (Y c) (extra n c.t) (leaves n c.t)
    (leaves xs.length c.a) c.a w p hw hx hxy
  have hA' : p*A c ≤ p*c.a := Nat.mul_le_mul_left p hedge
  have hc' := class_bill_ge n xs.length w p c.t c.a hat
  omega

def smallMax (n m w p : Nat) := ((List.range 4).map (bill n m w p)).foldl max 0
def allMax (n m w p : Nat) := ((List.range 5).map (bill n m w p)).foldl max 0

theorem class_max_bound (n m w p t : Nat) (ht : t ≤ 4) :
    bill n m w p t ≤ if t < 4 then smallMax n m w p else allMax n m w p := by
  split
  · apply max_fold_ge
    apply List.mem_map.mpr
    exact ⟨t,List.mem_range.mpr (by omega),rfl⟩
  · apply max_fold_ge
    apply List.mem_map.mpr
    exact ⟨t,List.mem_range.mpr (by omega),rfl⟩

theorem smallMax_le_allMax (n m w p : Nat) : smallMax n m w p ≤ allMax n m w p := by
  have h : List.range 5 = List.range 4 ++ [4] := by decide
  unfold allMax
  rw [h,List.map_append,List.foldl_append]
  exact max_fold_seed _ _

theorem sum_small_large (cs : List (PairClass n)) (A B : Nat) :
    (cs.map (fun c => if c.t < 4 then A else B)).sum =
      cs.countP (fun c => decide (c.t < 4))*A +
      (cs.length-cs.countP (fun c => decide (c.t < 4)))*B := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hcount : cs.countP (fun c => decide (c.t < 4)) ≤ cs.length := List.countP_le_length
    simp only [List.map_cons,List.sum_cons,ih,List.countP_cons,List.length_cons,decide_eq_true_eq]
    split
    · rename_i h
      have hsub : cs.length+1-(cs.countP (fun c => decide (c.t < 4))+1) =
        cs.length-cs.countP (fun c => decide (c.t < 4)) := by omega
      rw [hsub,Nat.add_mul]
      omega
    · rename_i h
      simp only [h,ite_false,Nat.add_zero]
      have hsub : cs.length+1-cs.countP (fun c => decide (c.t < 4)) =
        (cs.length-cs.countP (fun c => decide (c.t < 4)))+1 := by omega
      rw [hsub,Nat.add_mul]
      omega

theorem billSum_budget (cs : List (PairClass n)) (m w p c : Nat)
    (ht : ∀ d ∈ cs, d.t ≤ 4) (hc : c ≤ cs.countP (fun d => decide (d.t < 4))) :
    billSum cs m w p ≤ c*smallMax n m w p + (cs.length-c)*allMax n m w p := by
  let A := smallMax n m w p
  let B := allMax n m w p
  let k := cs.countP (fun d => decide (d.t < 4))
  have hh := sum_map_mono_nat cs (fun d => bill n m w p d.t)
    (fun d => if d.t < 4 then A else B)
    (fun d hd => class_max_bound _ _ _ _ _ (ht d hd))
  rw [sum_small_large] at hh
  change billSum cs m w p ≤ k*A + (cs.length-k)*B at hh
  have hk : k ≤ cs.length := List.countP_le_length
  have hB : A ≤ B := smallMax_le_allMax _ _ _ _
  have hsplit : k = c+(k-c) := by omega
  have hsplit' : cs.length-c = (cs.length-k)+(k-c) := by omega
  have hmul := Nat.mul_le_mul_left (k-c) hB
  have h1 : k*A = c*A+(k-c)*A := by
    conv => lhs; rw [hsplit]
    rw [Nat.add_mul]
  have h2 : (cs.length-c)*B = (cs.length-k)*B+(k-c)*B := by rw [hsplit',Nat.add_mul]
  change billSum cs m w p ≤ c*A+(cs.length-c)*B
  omega

/-- Connect any certified arithmetic row to the actual cover inequality.
The remaining hypotheses are the actual geometric per-family capacities and
mark-demand count, rather than an assumed graph reduction or numerical gap. -/
theorem certified_row_no_cover (r : Row) (hr : verifies r = true)
    (cs : List (PairClass r.n)) (xs : List (Fin r.n)) (hn : xs.Nodup)
    (outside : List (FourSet r.n)) (e : Fin r.n → Nat)
    (hcover : Covers (cs.map PairClass.family) 1 e)
    (sym : ∀ c ∈ cs, ∀ u v, c.edges u v = c.edges v u)
    (hm : xs.length = r.n-r.z) (hb : cs.length = r.n+r.E-7)
    (hw : r.w ≤ 100)
    (hD : c4 r.n + r.E*c3 (r.n-1)-c4 xs.length ≤
      (outside.map (fun s => 1+marked e s)).sum)
    (hcap : ∀ c ∈ cs,
      c.a ≤ c.t ∧ edgeCount c xs ≤ c.a ∧
      (independentFourMasks (unionEdges cs) xs hn).countP c.family ≤ extra r.n c.t ∧
      (independentFourMasks (unionEdges cs) xs hn).countP c.family +
        outside.countP c.family ≤ extra r.n c.t + leaves r.n c.t-leaves xs.length c.a)
    (ht : ∀ c ∈ cs, c.t ≤ 4)
    (hc : (if cs.length ≤ 14 then 5 else 3) ≤ cs.countP (fun c => decide (c.t < 4))) :
    False := by
  have h1 := cover_pair_price_aggregate cs xs hn outside e hcover sym r.w r.price
    (c4 r.n + r.E*c3 (r.n-1)-c4 xs.length) hw hD hcap
  have h2 := billSum_budget cs xs.length r.w r.price (if cs.length ≤ 14 then 5 else 3) ht hc
  rw [hm] at h1
  rw [hm,hb] at h2
  unfold verifies at hr
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq,beq_iff_eq] at hr
  unfold sides at hr
  change 0 < r.margin ∧
    floorPrice (r.n-r.z) r.price + r.w*(c4 r.n+r.E*c3 (r.n-1)-c4 (r.n-r.z)) =
      (if r.n+r.E-7 ≤ 14 then 5 else 3)*smallMax r.n (r.n-r.z) r.w r.price +
      (r.n+r.E-7-(if r.n+r.E-7 ≤ 14 then 5 else 3))*allMax r.n (r.n-r.z) r.w r.price +
        r.margin at hr
  omega

#print axioms sum_map_mul_left
#print axioms demand_ge_length
#print axioms cover_pair_price_aggregate
#print axioms class_max_bound
#print axioms smallMax_le_allMax
#print axioms sum_small_large
#print axioms billSum_budget
#print axioms certified_row_no_cover
end StahlGraphClone
