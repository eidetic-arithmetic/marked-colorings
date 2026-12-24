import HMCoreDegrees

namespace StahlStructure
open StahlFour

theorem sum_eq_pointwise (xs : List α) (p q : α → Nat)
    (hle : ∀ a ∈ xs, p a ≤ q a) (he : (xs.map p).sum = (xs.map q).sum) :
    ∀ a ∈ xs, p a = q a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hle x (by simp)
    have ht : ∀ a ∈ xs, p a ≤ q a := fun a ha => hle a (by simp [ha])
    have hsum := sum_pointwise_le xs p q ht
    simp only [List.map_cons,List.sum_cons] at he
    have hx' : p x = q x := by omega
    have he' : (xs.map p).sum = (xs.map q).sum := by omega
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a; exact hx'
    · exact ih ht he' a ha

theorem tight_cover_exact (fs : List (Family n)) (e : Fin n → Nat) (hc : Covers fs 1 e)
    (h : (fs.map familyCard).sum = binom n 4 + weight e * binom (n-1) 3) :
    ∀ s, incidence fs s = 1 + marked e s := by
  have hh : ((hmVertices n).map fun s => 1 + marked e s).sum =
      ((hmVertices n).map (incidence fs)).sum := by
    rw [nat_sum_add,total_incidence,total_marks,h]
    have h1 : ((hmVertices n).map (fun _ => 1)).sum = (hmVertices n).length := by
      simpa using const_sum (hmVertices n) (fun _ => true) 1
    rw [h1,vertices_count]
  intro s
  exact (sum_eq_pointwise (hmVertices n) (fun s => 1+marked e s) (incidence fs)
    (fun s _ => hc.2 s) hh s (hmVertices_complete s)).symm

theorem countP_as_sum (xs : List α) (p : α → Bool) :
    (xs.map (fun a => if p a then 1 else 0)).sum = xs.countP p := by
  simpa using const_sum xs p 1

theorem equal_card_full {f g : Family n} (h : Subfamily f g)
    (he : familyCard f = familyCard g) : f = g := by
  have hh : ((hmVertices n).map fun s => if f s then 1 else 0).sum =
      ((hmVertices n).map fun s => if g s then 1 else 0).sum := by
    rwa [countP_as_sum,countP_as_sum]
  have hle : ∀ s ∈ hmVertices n, (if f s then 1 else 0 : Nat) ≤
      (if g s then 1 else 0) := by
    intro s _
    have hs := h s
    cases hf : f s <;> cases hg : g s <;> simp_all
  funext s
  have hp := sum_eq_pointwise (hmVertices n) (fun s => if f s then 1 else 0)
    (fun s => if g s then 1 else 0) hle hh s (hmVertices_complete s)
  cases hf : f s <;> cases hg : g s <;> simp_all

theorem total_degree (fs : List (Family n)) (y : Fin n) :
    ((hmVertices n).map (fun s => if s.val y then incidence fs s else 0)).sum =
      (fs.map (fun f => familyDegree f y)).sum := by
  let gs := fs.map (fun f => degreeFamily f y)
  have hi := total_incidence gs
  have h1 : incidence gs = fun s => if s.val y then incidence fs s else 0 := by
    funext s
    unfold gs incidence
    rw [List.countP_map]
    have he : (fun f => degreeFamily f y s) =
        (fun f => f s && s.val y) := rfl
    change fs.countP (fun f => degreeFamily f y s) = _
    rw [he]
    by_cases hs : s.val y = true
    · simp [hs]
    · have hs' : s.val y = false := by cases h : s.val y <;> simp_all
      simp [hs']
  rw [h1] at hi
  simpa [gs,familyDegree,List.map_map,Function.comp_def] using hi

theorem required_marked_degree_eleven (e : Fin 11 → Nat) (y : Fin 11)
    (he : weight e = 2) :
    ((hmVertices 11).map (fun s => if s.val y then 1 + marked e s else 0)).sum =
      192 + 84 * e y := by
  let xs := hmVertices 11
  have hsplit : (fun s : FourSet 11 => if s.val y then 1 + marked e s else 0) =
    fun s => (if s.val y then 1 else 0) + (if s.val y then marked e s else 0) := by
    funext s; cases s.val y <;> rfl
  rw [hsplit,nat_sum_add,const_sum]
  have hstar : xs.countP (fun s => s.val y) = 120 := by
    change familyCard (star y) = 120
    rw [star_card]
    decide
  change xs.countP (fun s => s.val y) * 1 +
    (xs.map (fun s => if s.val y then marked e s else 0)).sum = _
  rw [hstar]
  have hcomm : (fun s : FourSet 11 => if s.val y then marked e s else 0) =
      fun s => ((List.finRange 11).map
        (fun i => if s.val i && s.val y then e i else 0)).sum := by
    funext s
    unfold marked
    cases h : s.val y
    · simp
      symm
      simpa using const_sum (List.finRange 11) (fun _ => true) 0
    · simp
  rw [hcomm]
  have hswap := @sum_exchange (FourSet 11) (Fin 11) xs (List.finRange 11)
    (fun (s : FourSet 11) i => if s.val i && s.val y then e i else 0)
  rw [hswap]
  have hterm : (fun i : Fin 11 => (xs.map (fun (s : FourSet 11) =>
      if s.val i && s.val y then e i else 0)).sum) =
      fun i => e i * 36 + (if i = y then e i * 84 else 0) := by
    funext i
    rw [const_sum]
    change familyDegree (star i) y * e i = _
    by_cases hiy : i = y
    · subst i
      rw [degree_star_center,star_card]
      have h1 : binom (11-1) 3 = 120 := by decide
      rw [h1]
      simp only [ite_true]
      omega
    · rw [degree_star_formula i y hiy]
      have h1 : binom (11-2) 2 = 36 := by decide
      rw [h1]
      simp [hiy,Nat.mul_comm]
  rw [hterm,nat_sum_add,sum_map_mul_const]
  have hdelta : (fun i : Fin 11 => if i = y then e i * 84 else 0) =
      fun i => if i == y then e y * 84 else 0 := by
    funext i
    by_cases hiy : i = y
    · subst i; simp
    · simp [hiy]
  rw [hdelta,const_sum]
  have hcount := (List.nodup_finRange 11).count (a := y)
  simp only [List.mem_finRange,ite_true] at hcount
  change (List.finRange 11).countP (fun i => i == y) = 1 at hcount
  rw [hcount]
  change 120 * 1 + (weight e * 36 + 1 * (e y * 84)) = _
  rw [he]
  omega

theorem exact_degree_eleven (fs : List (Family 11)) (e : Fin 11 → Nat)
    (hc : Covers fs 1 e) (he : weight e = 2)
    (ht : (fs.map familyCard).sum = 570) (y : Fin 11) :
    (fs.map (fun f => familyDegree f y)).sum = 192 + 84 * e y := by
  have hn : binom 11 4 + weight e * binom (11-1) 3 = 570 := by rw [he]; decide
  have hex := tight_cover_exact fs e hc (ht.trans hn.symm)
  rw [← total_degree]
  have hfun : (fun s : FourSet 11 => if s.val y then incidence fs s else 0) =
      (fun s => if s.val y then 1 + marked e s else 0) := by
    funext s; rw [hex]
  rw [hfun,required_marked_degree_eleven e y he]

#print axioms tight_cover_exact
#print axioms equal_card_full
#print axioms total_degree
#print axioms required_marked_degree_eleven
#print axioms exact_degree_eleven
end StahlStructure
