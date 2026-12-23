import Std

namespace StahlFour

abbrev Mask (n : Nat) := Fin n → Bool
def FourSet (n : Nat) := { s : Mask n // (List.finRange n).countP s = 4 }
abbrev Family (n : Nat) := FourSet n → Bool

def Intersecting (f : Family n) : Prop :=
  ∀ s t : FourSet n, f s = true → f t = true →
    ∃ i : Fin n, s.val i = true ∧ t.val i = true

def IsStar (f : Family n) (i : Fin n) : Prop :=
  ∀ s : FourSet n, f s = true → s.val i = true

def star (i : Fin n) : Family n := fun s => s.val i
def incidence (fs : List (Family n)) (s : FourSet n) : Nat :=
  fs.countP (fun f => f s)

def weight (e : Fin n → Nat) : Nat := ((List.finRange n).map e).sum
def marked (e : Fin n → Nat) (s : FourSet n) : Nat :=
  ((List.finRange n).map (fun i => if s.val i then e i else 0)).sum

def Covers (fs : List (Family n)) (base : Nat) (e : Fin n → Nat) : Prop :=
  (∀ f ∈ fs, Intersecting f) ∧
  (∀ s : FourSet n, base + marked e s ≤ incidence fs s)

def starsFrom (xs : List (Fin n)) (e : Fin n → Nat) : List (Family n) :=
  xs.flatMap (fun i => List.replicate (e i) (star i))

def stars (e : Fin n → Nat) : List (Family n) := starsFrom (List.finRange n) e

theorem star_intersecting (i : Fin n) : Intersecting (star i) := by
  intro s t hs ht
  exact ⟨i, hs, ht⟩

theorem starsFrom_intersecting (xs : List (Fin n)) (e : Fin n → Nat) :
    ∀ f ∈ starsFrom xs e, Intersecting f := by
  intro f hf
  simp only [starsFrom, List.mem_flatMap] at hf
  obtain ⟨i, _, hi⟩ := hf
  have he : f = star i := (List.mem_replicate.mp hi).2
  rw [he]
  exact star_intersecting i

theorem length_starsFrom (xs : List (Fin n)) (e : Fin n → Nat) :
    (starsFrom xs e).length = (xs.map e).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp [starsFrom]

theorem incidence_starsFrom (xs : List (Fin n)) (e : Fin n → Nat) (s : FourSet n) :
    incidence (starsFrom xs e) s = (xs.map (fun i => if s.val i then e i else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp [starsFrom, incidence, List.countP_replicate, star] at *
    rw [ih]
    rfl

theorem sum_map_add (xs : List α) (e d : α → Nat) :
    (xs.map (fun i => e i + d i)).sum = (xs.map e).sum + (xs.map d).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem marked_add (e d : Fin n → Nat) (s : FourSet n) :
    marked (fun i => e i + d i) s = marked e s + marked d s := by
  unfold marked
  have h : (fun i => if s.val i then e i + d i else 0) =
      (fun i => (if s.val i then e i else 0) + (if s.val i then d i else 0)) := by
    funext i
    cases s.val i <;> rfl
  rw [h, sum_map_add]

theorem const_sum (xs : List α) (p : α → Bool) (k : Nat) :
    (xs.map (fun i => if p i then k else 0)).sum = xs.countP p * k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases p i <;> simp [Nat.add_mul, Nat.add_comm]

theorem marked_const (p : Nat) (s : FourSet n) : marked (fun _ => p) s = 4*p := by
  unfold marked
  rw [const_sum, s.property]

theorem cover_append_stars (fs : List (Family n)) (base : Nat) (e d : Fin n → Nat)
    (h : Covers fs base e) :
    Covers (fs ++ stars d) base (fun i => e i + d i) := by
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact h.1 f hf
    · exact starsFrom_intersecting _ _ f hf
  · intro s
    rw [marked_add]
    have hi : incidence (fs ++ stars d) s = incidence fs s + marked d s := by
      simp only [incidence, List.countP_append]
      have ht := incidence_starsFrom (List.finRange n) d s
      exact congrArg (Nat.add _) ht
    rw [hi]
    have := h.2 s
    omega

def UniformLower (n base price : Nat) : Prop :=
  ∀ fs : List (Family n), Covers fs base (fun _ => 0) → price ≤ fs.length

theorem marked_lower_from_uniform (n base price p : Nat) (e : Fin n → Nat)
    (he : ∀ i, e i ≤ p)
    (h : UniformLower n (base + 4*p) (price+n*p))
    (fs : List (Family n)) (hc : Covers fs base e) :
    price + weight e ≤ fs.length := by
  let d : Fin n → Nat := fun i => p - e i
  have hsum : ∀ i, e i + d i = p := fun i => by dsimp [d]; have := he i; omega
  have hs := cover_append_stars fs base e d hc
  have ht : Covers (fs ++ stars d) (base+4*p) (fun _ => 0) := by
    constructor
    · exact hs.1
    · intro s
      have hconst : (fun i => e i + d i) = (fun _ => p) := funext hsum
      have hz := hs.2 s
      rw [hconst, marked_const] at hz
      simpa [marked_const] using hz
  have hl := h _ ht
  have hw : weight e + weight d = n*p := by
    unfold weight
    rw [← sum_map_add]
    have hconst : (fun i => e i + d i) = (fun _ => p) := funext hsum
    rw [hconst]
    have hh := const_sum (List.finRange n) (fun _ => true) p
    simpa using hh
  have hd : (fs ++ stars d).length = fs.length + weight d := by
    simp only [List.length_append, stars, length_starsFrom, weight]
  rw [hd] at hl
  omega

def StahlLower (n : Nat) : Prop :=
  ∀ q r : Nat, 1 ≤ q → r < 4 → UniformLower n (4*q-r) (q*n-2*r)

theorem mem_le_sum (a : Nat) (xs : List Nat) (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with h | h
    · omega
    · have := ih h; omega

theorem weight_bound (e : Fin n → Nat) (i : Fin n) : e i ≤ weight e := by
  apply mem_le_sum
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

theorem weight_const (p : Nat) : weight (n := n) (fun _ => p) = n*p := by
  unfold weight
  have hh := const_sum (List.finRange n) (fun _ => true) p
  simpa using hh

def MarkedLower (n : Nat) : Prop :=
  ∀ e : Fin n → Nat, ∀ fs : List (Family n),
    Covers fs 1 e → n-6 + weight e ≤ fs.length

def LastResidueLower (n : Nat) : Prop :=
  ∀ q : Nat, 1 ≤ q → UniformLower n (4*q-3) (q*n-6)

theorem marked_iff_last_residue (hn : 8 ≤ n) :
    MarkedLower n ↔ LastResidueLower n := by
  constructor
  · intro hm q hq fs hc
    have hh : Covers fs 1 (fun _ => q-1) := by
      constructor
      · exact hc.1
      · intro s
        have hs := hc.2 s
        rw [marked_const] at hs
        rw [marked_const]
        omega
    have hl := hm _ fs hh
    rw [weight_const] at hl
    have he : q*n = n*(q-1)+n := by
      have hqp : q = (q-1)+1 := by omega
      calc
        q*n = ((q-1)+1)*n := congrArg (fun x => x*n) hqp
        _ = n*(q-1)+n := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q-1)]
    omega
  · intro hu e fs hc
    let p := weight e
    apply marked_lower_from_uniform n 1 (n-6) p e (weight_bound e) _ fs hc
    have h := hu (p+1) (by omega)
    have hm : (p+1)*n-6 = n-6+n*p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p n]
      omega
    have hb : 4*(p+1)-3 = 1+4*p := by omega
    rw [hm, hb] at h
    exact h

/-- Arithmetic and incidence part of first-failure normalization, once
    all ordinary star colours have been enlarged and separated. -/
theorem residual_of_separated_stars (n q : Nat) (hn : 8 ≤ n) (hq : 1 ≤ q)
    (a : Fin n → Nat) (ha : ∀ i, a i ≤ q-1)
    (fs : List (Family n)) (hf : Covers (stars a ++ fs) (4*q-3) (fun _ => 0))
    (hlen : (stars a ++ fs).length = q*n-7) :
    let e : Fin n → Nat := fun i => q-1-a i
    Covers fs 1 e ∧ fs.length = n+weight e-7 := by
  dsimp
  let e : Fin n → Nat := fun i => q-1-a i
  have hsum : (fun i => a i + e i) = (fun _ => q-1) := by
    funext i
    dsimp [e]
    have := ha i
    omega
  have hw : weight a + weight e = n*(q-1) := by
    unfold weight
    rw [← sum_map_add, hsum]
    exact weight_const (n := n) (q-1)
  have hu : Covers fs 1 e := by
    constructor
    · intro f hm
      exact hf.1 f (List.mem_append.mpr (Or.inr hm))
    · intro s
      have hh := hf.2 s
      rw [marked_const] at hh
      have hi : incidence (stars a ++ fs) s = marked a s + incidence fs s := by
        unfold incidence
        rw [List.countP_append]
        exact congrArg (fun x => x + incidence fs s)
          (incidence_starsFrom (List.finRange n) a s)
      rw [hi] at hh
      have hm := marked_add a e s
      rw [hsum, marked_const] at hm
      omega
  have hp : q*n = n*(q-1)+n := by
    have hqp : q = (q-1)+1 := by omega
    calc
      q*n = ((q-1)+1)*n := congrArg (fun x => x*n) hqp
      _ = n*(q-1)+n := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q-1)]
  have hlen' : weight a + fs.length = q*n-7 := by
    simpa only [List.length_append, stars, length_starsFrom, weight] using hlen
  refine ⟨hu, ?_⟩
  change fs.length = n+weight e-7
  omega

#print axioms star_intersecting
#print axioms cover_append_stars
#print axioms marked_lower_from_uniform
#print axioms marked_iff_last_residue
#print axioms residual_of_separated_stars
end StahlFour
