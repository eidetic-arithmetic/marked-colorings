import StahlFour

namespace StahlFour

def unitWeight (x : Fin n) : Fin n → Nat := fun i => if i = x then 1 else 0

theorem sum_single (xs : List (Fin n)) (x : Fin n) (k : Nat) :
    (xs.map (fun i => if i = x then k else 0)).sum = xs.count x * k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases h : i = x
    · subst i
      simp [ih, Nat.add_mul, Nat.add_comm]
    · simp [ih, h]

theorem weight_unit (x : Fin n) : weight (unitWeight x) = 1 := by
  unfold weight unitWeight
  rw [sum_single, (List.nodup_finRange n).count_of_mem (List.mem_finRange x)]

theorem marked_unit (x : Fin n) (s : FourSet n) :
    marked (unitWeight x) s = if s.val x then 1 else 0 := by
  unfold marked unitWeight
  have hh : (fun i => if s.val i then (if i = x then 1 else 0) else 0) =
      (fun i => if i = x then (if s.val x then 1 else 0) else 0) := by
    funext i
    by_cases he : i = x
    · subst i; simp
    · simp [he]
  rw [hh,sum_single,(List.nodup_finRange n).count_of_mem (List.mem_finRange x)]
  simp

theorem weight_add (a d : Fin n → Nat) :
    weight (fun i => a i + d i) = weight a + weight d := by
  unfold weight
  exact sum_map_add _ _ _

def Nonstar (f : Family n) : Prop := ¬ ∃ i : Fin n, IsStar f i

/-- Separate all actual star families and enlarge those classes to full
    stars. Incidence increases, while palette length is preserved.
    Empty classes are also stars whenever there is a ground point. -/
theorem separate_stars (fs : List (Family n))
    (hf : ∀ f ∈ fs, Intersecting f) :
    ∃ a : Fin n → Nat, ∃ rest : List (Family n),
      (∀ f ∈ rest, Nonstar f ∧ Intersecting f) ∧
      weight a + rest.length = fs.length ∧
      (∀ s, incidence fs s ≤ marked a s + incidence rest s) := by
  induction fs with
  | nil =>
    refine ⟨fun _ => 0,[],?_⟩
    simp [weight_const, marked_const, incidence]
  | cons f fs ih =>
    obtain ⟨a,rest,hr,hlen,hinc⟩ := ih (fun g hg => hf g (by simp [hg]))
    by_cases hs : ∃ i : Fin n, IsStar f i
    · obtain ⟨i,hi⟩ := hs
      refine ⟨fun j => a j + unitWeight i j,rest,hr,?_⟩
      constructor
      · rw [weight_add,weight_unit]
        simp only [List.length_cons]
        omega
      · intro s
        rw [marked_add,marked_unit]
        have hh := hinc s
        have hcons : incidence (f::fs) s = incidence fs s + if f s then 1 else 0 := by
          exact List.countP_cons
        rw [hcons]
        have hineq : (if f s then 1 else 0) ≤ (if s.val i then 1 else 0) := by
          cases he : f s with
          | false => simp
          | true => rw [hi s he]; simp
        omega
    · refine ⟨a,f::rest,?_⟩
      constructor
      · intro g hg
        rcases List.mem_cons.mp hg with h | h
        · subst g
          exact ⟨hs,hf f (by simp)⟩
        · exact hr g h
      constructor
      · simp only [List.length_cons]; omega
      · intro s
        have hh := hinc s
        change List.countP (fun g => g s) (f::fs) ≤
            marked a s + List.countP (fun g => g s) (f::rest)
        simp only [List.countP_cons]
        change List.countP (fun g => g s) fs ≤ marked a s +
          List.countP (fun g => g s) rest at hh
        omega

theorem separated_cover (fs : List (Family n)) (base : Nat)
    (h : Covers fs base (fun _ => 0)) :
    ∃ a : Fin n → Nat, ∃ rest : List (Family n),
      (∀ f ∈ rest, Nonstar f ∧ Intersecting f) ∧
      (stars a ++ rest).length = fs.length ∧
      Covers (stars a ++ rest) base (fun _ => 0) := by
  obtain ⟨a,rest,hr,hl,hi⟩ := separate_stars fs h.1
  refine ⟨a,rest,hr,?_⟩
  constructor
  · simpa only [List.length_append,stars,length_starsFrom,weight] using hl
  · constructor
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact starsFrom_intersecting _ _ _ hg
      · exact (hr g hg).2
    · intro s
      have hh := h.2 s
      have hc := hi s
      have htarget : incidence (stars a ++ rest) s = marked a s + incidence rest s := by
        unfold incidence
        rw [List.countP_append]
        exact congrArg (fun x => x + incidence rest s) (incidence_starsFrom (List.finRange n) a s)
      rw [htarget]
      omega

theorem remove_one_each_star (n q : Nat) (hn : 8 ≤ n) (hq : 2 ≤ q)
    (a : Fin n → Nat) (ha : ∀ i, 1 ≤ a i)
    (rest : List (Family n))
    (h : Covers (stars a ++ rest) (4*q-3) (fun _ => 0))
    (hlen : (stars a ++ rest).length = q*n-7) :
    let d : Fin n → Nat := fun i => a i-1
    Covers (stars d ++ rest) (4*(q-1)-3) (fun _ => 0) ∧
      (stars d ++ rest).length = (q-1)*n-7 := by
  dsimp
  let d : Fin n → Nat := fun i => a i-1
  have hd : (fun i => d i + 1) = a := by
    funext i; dsimp [d]; have := ha i; omega
  have hw : weight d + n = weight a := by
    have he := weight_add d (fun _ => 1)
    rw [hd,weight_const,Nat.mul_one] at he
    exact he.symm
  have hi (s : FourSet n) : marked d s + 4 = marked a s := by
    have he := marked_add d (fun _ => 1) s
    rw [hd,marked_const] at he
    simpa using he.symm
  have hp : q*n = (q-1)*n+n := by
    have hqp : q = (q-1)+1 := by omega
    calc
      q*n = ((q-1)+1)*n := congrArg (fun x => x*n) hqp
      _ = (q-1)*n+n := by rw [Nat.add_mul,Nat.one_mul]
  have hlen' : weight a + rest.length = q*n-7 := by
    simpa only [List.length_append,stars,length_starsFrom,weight] using hlen
  constructor
  · constructor
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact starsFrom_intersecting _ _ _ hg
      · exact h.1 g (List.mem_append.mpr (Or.inr hg))
    · intro s
      change (4*(q-1)-3)+marked (fun _ => 0) s ≤ incidence (stars d ++ rest) s
      have horig := h.2 s
      have happ (e : Fin n → Nat) :
          incidence (stars e ++ rest) s = marked e s + incidence rest s := by
        unfold incidence
        rw [List.countP_append]
        exact congrArg (fun x => x + incidence rest s) (incidence_starsFrom (List.finRange n) e s)
      rw [happ] at horig ⊢
      have := hi s
      omega
  · change (stars d ++ rest).length = (q-1)*n-7
    simp only [List.length_append,stars,length_starsFrom]
    change weight d + rest.length = (q-1)*n-7
    have hmul : 7 ≤ (q-1)*n := by
      have hh : 1 ≤ q-1 := by omega
      calc
        7 ≤ n := by omega
        _ = 1*n := by simp
        _ ≤ (q-1)*n := Nat.mul_le_mul_right n hh
    omega

#print axioms separate_stars
#print axioms separated_cover
#print axioms remove_one_each_star
end StahlFour
