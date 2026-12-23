/-
Pick the least element of each occupied nonzero residue. At
most 2d-1 intervals suffice, even for an infinite exceptional set.
-/
import FracDenom.ParityRows

open Finset
namespace FracDenom.Parity

variable {S T : AddSubmonoid ℕ} {d u : ℕ}

theorem multiples (h : d ∈ T) (n : ℕ) : d*n ∈ T := by
  simpa only [smul_eq_mul,mul_comm] using T.nsmul_mem h n

theorem residues (S : AddSubmonoid ℕ) (hd : 0 < d) :
    ∃ F : Finset ℕ, F.card ≤ d-1 ∧ (∀ r ∈ F, 0 < r ∧ r ∈ S) ∧
      ∀ s ∈ S, d ∣ s ∨ ∃ r ∈ F, ∃ n, s = r + d*n := by
  classical
  let p (i s : ℕ) := s ∈ S ∧ s%d = i
  let I := (Ico 1 d).filter fun i => ∃ s, p i s
  have pick (i : ℕ) : ∃ r, (∃ s, p i s) → p i r ∧ ∀ s, p i s → r ≤ s := by
    by_cases h : ∃ s, p i s
    · exact ⟨Nat.find h,fun _ => ⟨Nat.find_spec h,fun _ => Nat.find_min' h⟩⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose r hr using pick
  refine ⟨I.image r,card_image_le.trans ((card_filter_le ..).trans_eq (Nat.card_Ico ..)),?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hx := (hr i (mem_filter.mp hi).2).1
    have hp := (mem_Ico.mp (mem_filter.mp hi).1).1
    exact ⟨Nat.pos_of_ne_zero fun e => by have := hx.2; simp [e] at this; omega,hx.1⟩
  intro s hs
  by_cases hu : s%d = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hu)
  have hw : p (s%d) s := ⟨hs,rfl⟩
  have hi : s%d ∈ I := mem_filter.mpr ⟨mem_Ico.mpr
    ⟨Nat.pos_of_ne_zero hu,Nat.mod_lt _ hd⟩,s,hw⟩
  obtain ⟨⟨_,he⟩,hm⟩ := hr (s%d) ⟨s,hw⟩
  refine Or.inr ⟨_,mem_image_of_mem r hi,s/d-r (s%d)/d,?_⟩
  have hx := Nat.mod_add_div (r (s%d)) d
  rw [he] at hx
  rw [Nat.mul_sub]
  have := Nat.mod_add_div s d
  have := hm s hw
  omega

theorem catalog (h : T ≤ S) (hd : 0 < d) (ht : d ∈ T) :
    ∃ C : Rows S T, C.cost ≤ 2*d-1 := by
  obtain ⟨F,hf,hp,he⟩ := residues T hd
  obtain ⟨A,ha,hu,hi⟩ := residues S hd
  let K := insert d F
  have hk : AddSubmonoid.closure (K : Set ℕ) = T := by
    apply le_antisymm
    · refine AddSubmonoid.closure_le.mpr ?_
      intro t hw
      rcases mem_insert.mp hw with rfl | hx
      · exact ht
      · exact (hp t hx).2
    · intro s hs
      have hb : d ∈ AddSubmonoid.closure (K : Set ℕ) :=
        AddSubmonoid.subset_closure (mem_insert_self ..)
      rcases he s hs with ⟨n,rfl⟩|⟨r,hr,n,rfl⟩
      · exact multiples hb n
      · exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure
          (mem_insert_of_mem hr)) (multiples hb n)
  have hh : ∀ t ∈ K, 0 < t := by
    intro t hw
    rcases mem_insert.mp hw with rfl | hx
    · exact hd
    · exact (hp t hx).1
  have hs : ∀ s ∈ S, s ∉ T → ∃ r ∈ A, ∃ t ∈ T, s = r+t := by
    intro s hx hn
    rcases hi s hx with ⟨n,rfl⟩|⟨r,hr,n,rfl⟩
    · exact (hn (multiples ht n)).elim
    · exact ⟨r,hr,_,multiples ht n,rfl⟩
  refine ⟨⟨h,K,A,hk,hh,hu,hs⟩,?_⟩
  change (insert d F).card + A.card ≤ 2*d-1
  have := card_insert_le d F
  omega

end FracDenom.Parity
