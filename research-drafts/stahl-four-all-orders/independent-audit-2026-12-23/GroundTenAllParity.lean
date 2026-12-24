import StahlFour
namespace StahlFour
namespace GroundTenAll

abbrev C := Fin 4
abbrev V := Fin 512
abbrev P := V × V

def x (a : C) : Int := [0,8,-1,2][a.val]!
def y (a : C) : Int := [0,3,9,4][a.val]!
def ray (a b c d : C) : Nat :=
  let u := y a - y b
  let v := y c - y d
  let det := (x a - x b)*v - (x c - x d)*u
  if (u < 0 ∧ 0 < v ∧ 0 < det) ∨ (v < 0 ∧ 0 < u ∧ det < 0) then 1 else 0
def side (a b : C) : Nat := if y a < y b then 1 else 0
def twocol (a b c : C) : Prop := a = b ∨ a = c ∨ b = c
instance (a b c : C) : Decidable (twocol a b c) := inferInstanceAs (Decidable (a = b ∨ a = c ∨ b = c))
theorem ray_symm : ∀ a b c d : C, ray a b c d = ray c d a b := by decide
theorem ray_swap : ∀ a b c d : C, a ≠ b → c ≠ d → a = c ∨ b = d →
    (ray a b c d + ray b a d c + side a b + side c d) % 2 = 0 := by decide
theorem side_swap : ∀ a b : C, a ≠ b → side a b + side b a = 1 := by decide
theorem ray_tri : ∀ a b c d : C, a ≠ d → b ≠ d → c ≠ d → twocol a b c →
    (ray a d b d + ray b d c d + ray c d a d) % 2 = 0 := by decide
theorem ray_tri' : ∀ a b c d : C, a ≠ d → b ≠ d → c ≠ d → twocol a b c →
    (ray d a d b + ray d b d c + ray d c d a) % 2 = 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ray_hex : ∀ a b c d e f : C, a ≠ d → b ≠ d → b ≠ e → c ≠ e → c ≠ f → a ≠ f →
    twocol a b c → twocol d e f →
    (ray a d b d + ray b d b e + ray b e c e + ray c e c f + ray c f a f + ray a f a d) % 2 = 0 := by decide

def valid (v : V) : Prop := (List.finRange 9).countP (fun i => v.val.testBit i.val) = 4
def disj (a b : V) : Prop := a.val &&& b.val = 0
def smallUnion (a b c : V) : Prop :=
  (List.finRange 9).countP (fun i => (a.val ||| b.val ||| c.val).testBit i.val) ≤ 6
instance (a : V) : Decidable (valid a) := inferInstanceAs (Decidable ((List.finRange 9).countP (fun i => a.val.testBit i.val) = 4))
instance (a b : V) : Decidable (disj a b) := inferInstanceAs (Decidable (a.val &&& b.val = 0))
instance (a b c : V) : Decidable (smallUnion a b c) := inferInstanceAs (Decidable ((List.finRange 9).countP (fun i => (a.val ||| b.val ||| c.val).testBit i.val) ≤ 6))
def Proper (col : V → C) : Prop := ∀ a b, valid a → valid b → disj a b → col a ≠ col b
def Local (col : V → C) : Prop := ∀ a b c, valid a → valid b → valid c → smallUnion a b c → twocol (col a) (col b) (col c)
def edgeWeight (col : V → C) (p q : P) : Nat := ray (col p.1) (col p.2) (col q.1) (col q.2)
theorem edge_symm (col : V → C) (p q : P) : edgeWeight col p q = edgeWeight col q p :=
  ray_symm _ _ _ _
theorem evenAdd (a b : Nat) (ha : a%2=0) (hb : b%2=0) : (a+b)%2=0 := by omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_color (col : V → C) (hp : Proper col) (hl : Local col) : False := by
  have face0 : (edgeWeight col (15, 240) (15, 368) + edgeWeight col (15, 368) (15, 432) + edgeWeight col (15, 240) (15, 432)) % 2 = 0 := by
    rw [edge_symm col (15, 240) (15, 432)]
    exact ray_tri' (col 240) (col 368) (col 432) (col 15) (Ne.symm (hp 15 240 (by decide) (by decide) (by decide))) (Ne.symm (hp 15 368 (by decide) (by decide) (by decide))) (Ne.symm (hp 15 432 (by decide) (by decide) (by decide))) (hl 240 368 432 (by decide) (by decide) (by decide) (by decide))
  have face1 : (edgeWeight col (15, 240) (15, 432) + edgeWeight col (15, 432) (15, 464) + edgeWeight col (15, 240) (15, 464)) % 2 = 0 := by
    rw [edge_symm col (15, 240) (15, 464)]
    exact ray_tri' (col 240) (col 432) (col 464) (col 15) (Ne.symm (hp 15 240 (by decide) (by decide) (by decide))) (Ne.symm (hp 15 432 (by decide) (by decide) (by decide))) (Ne.symm (hp 15 464 (by decide) (by decide) (by decide))) (hl 240 432 464 (by decide) (by decide) (by decide) (by decide))
  have face2 : (edgeWeight col (15, 240) (15, 464) + edgeWeight col (15, 464) (15, 480) + edgeWeight col (15, 240) (15, 480)) % 2 = 0 := by
    rw [edge_symm col (15, 240) (15, 480)]
    exact ray_tri' (col 240) (col 464) (col 480) (col 15) (Ne.symm (hp 15 240 (by decide) (by decide) (by decide))) (Ne.symm (hp 15 464 (by decide) (by decide) (by decide))) (Ne.symm (hp 15 480 (by decide) (by decide) (by decide))) (hl 240 464 480 (by decide) (by decide) (by decide) (by decide))
  have face3 : (edgeWeight col (29, 226) (29, 450) + edgeWeight col (29, 450) (29, 480) + edgeWeight col (29, 226) (29, 480)) % 2 = 0 := by
    rw [edge_symm col (29, 226) (29, 480)]
    exact ray_tri' (col 226) (col 450) (col 480) (col 29) (Ne.symm (hp 29 226 (by decide) (by decide) (by decide))) (Ne.symm (hp 29 450 (by decide) (by decide) (by decide))) (Ne.symm (hp 29 480 (by decide) (by decide) (by decide))) (hl 226 450 480 (by decide) (by decide) (by decide) (by decide))
  have face4 : (edgeWeight col (39, 216) (39, 408) + edgeWeight col (39, 408) (39, 456) + edgeWeight col (39, 216) (39, 456)) % 2 = 0 := by
    rw [edge_symm col (39, 216) (39, 456)]
    exact ray_tri' (col 216) (col 408) (col 456) (col 39) (Ne.symm (hp 39 216 (by decide) (by decide) (by decide))) (Ne.symm (hp 39 408 (by decide) (by decide) (by decide))) (Ne.symm (hp 39 456 (by decide) (by decide) (by decide))) (hl 216 408 456 (by decide) (by decide) (by decide) (by decide))
  have face5 : (edgeWeight col (39, 216) (39, 408) + edgeWeight col (39, 408) (39, 464) + edgeWeight col (39, 216) (39, 464)) % 2 = 0 := by
    rw [edge_symm col (39, 216) (39, 464)]
    exact ray_tri' (col 216) (col 408) (col 464) (col 39) (Ne.symm (hp 39 216 (by decide) (by decide) (by decide))) (Ne.symm (hp 39 408 (by decide) (by decide) (by decide))) (Ne.symm (hp 39 464 (by decide) (by decide) (by decide))) (hl 216 408 464 (by decide) (by decide) (by decide) (by decide))
  have face6 : (edgeWeight col (39, 216) (39, 456) + edgeWeight col (39, 456) (39, 464) + edgeWeight col (39, 216) (39, 464)) % 2 = 0 := by
    rw [edge_symm col (39, 216) (39, 464)]
    exact ray_tri' (col 216) (col 456) (col 464) (col 39) (Ne.symm (hp 39 216 (by decide) (by decide) (by decide))) (Ne.symm (hp 39 456 (by decide) (by decide) (by decide))) (Ne.symm (hp 39 464 (by decide) (by decide) (by decide))) (hl 216 456 464 (by decide) (by decide) (by decide) (by decide))
  have face7 : (edgeWeight col (51, 204) (51, 396) + edgeWeight col (51, 396) (51, 452) + edgeWeight col (51, 204) (51, 452)) % 2 = 0 := by
    rw [edge_symm col (51, 204) (51, 452)]
    exact ray_tri' (col 204) (col 396) (col 452) (col 51) (Ne.symm (hp 51 204 (by decide) (by decide) (by decide))) (Ne.symm (hp 51 396 (by decide) (by decide) (by decide))) (Ne.symm (hp 51 452 (by decide) (by decide) (by decide))) (hl 204 396 452 (by decide) (by decide) (by decide) (by decide))
  have face8 : (edgeWeight col (51, 204) (51, 396) + edgeWeight col (51, 396) (51, 456) + edgeWeight col (51, 204) (51, 456)) % 2 = 0 := by
    rw [edge_symm col (51, 204) (51, 456)]
    exact ray_tri' (col 204) (col 396) (col 456) (col 51) (Ne.symm (hp 51 204 (by decide) (by decide) (by decide))) (Ne.symm (hp 51 396 (by decide) (by decide) (by decide))) (Ne.symm (hp 51 456 (by decide) (by decide) (by decide))) (hl 204 396 456 (by decide) (by decide) (by decide) (by decide))
  have face9 : (edgeWeight col (51, 204) (51, 452) + edgeWeight col (51, 452) (51, 456) + edgeWeight col (51, 204) (51, 456)) % 2 = 0 := by
    rw [edge_symm col (51, 204) (51, 456)]
    exact ray_tri' (col 204) (col 452) (col 456) (col 51) (Ne.symm (hp 51 204 (by decide) (by decide) (by decide))) (Ne.symm (hp 51 452 (by decide) (by decide) (by decide))) (Ne.symm (hp 51 456 (by decide) (by decide) (by decide))) (hl 204 452 456 (by decide) (by decide) (by decide) (by decide))
  have face10 : (edgeWeight col (57, 198) (57, 390) + edgeWeight col (57, 390) (57, 452) + edgeWeight col (57, 198) (57, 452)) % 2 = 0 := by
    rw [edge_symm col (57, 198) (57, 452)]
    exact ray_tri' (col 198) (col 390) (col 452) (col 57) (Ne.symm (hp 57 198 (by decide) (by decide) (by decide))) (Ne.symm (hp 57 390 (by decide) (by decide) (by decide))) (Ne.symm (hp 57 452 (by decide) (by decide) (by decide))) (hl 198 390 452 (by decide) (by decide) (by decide) (by decide))
  have face11 : (edgeWeight col (57, 198) (57, 450) + edgeWeight col (57, 450) (57, 452) + edgeWeight col (57, 198) (57, 452)) % 2 = 0 := by
    rw [edge_symm col (57, 198) (57, 452)]
    exact ray_tri' (col 198) (col 450) (col 452) (col 57) (Ne.symm (hp 57 198 (by decide) (by decide) (by decide))) (Ne.symm (hp 57 450 (by decide) (by decide) (by decide))) (Ne.symm (hp 57 452 (by decide) (by decide) (by decide))) (hl 198 450 452 (by decide) (by decide) (by decide) (by decide))
  have face12 : (edgeWeight col (71, 184) (71, 312) + edgeWeight col (71, 312) (71, 408) + edgeWeight col (71, 184) (71, 408)) % 2 = 0 := by
    rw [edge_symm col (71, 184) (71, 408)]
    exact ray_tri' (col 184) (col 312) (col 408) (col 71) (Ne.symm (hp 71 184 (by decide) (by decide) (by decide))) (Ne.symm (hp 71 312 (by decide) (by decide) (by decide))) (Ne.symm (hp 71 408 (by decide) (by decide) (by decide))) (hl 184 312 408 (by decide) (by decide) (by decide) (by decide))
  have face13 : (edgeWeight col (71, 184) (71, 312) + edgeWeight col (71, 312) (71, 432) + edgeWeight col (71, 184) (71, 432)) % 2 = 0 := by
    rw [edge_symm col (71, 184) (71, 432)]
    exact ray_tri' (col 184) (col 312) (col 432) (col 71) (Ne.symm (hp 71 184 (by decide) (by decide) (by decide))) (Ne.symm (hp 71 312 (by decide) (by decide) (by decide))) (Ne.symm (hp 71 432 (by decide) (by decide) (by decide))) (hl 184 312 432 (by decide) (by decide) (by decide) (by decide))
  have face14 : (edgeWeight col (71, 184) (71, 408) + edgeWeight col (71, 408) (71, 432) + edgeWeight col (71, 184) (71, 432)) % 2 = 0 := by
    rw [edge_symm col (71, 184) (71, 432)]
    exact ray_tri' (col 184) (col 408) (col 432) (col 71) (Ne.symm (hp 71 184 (by decide) (by decide) (by decide))) (Ne.symm (hp 71 408 (by decide) (by decide) (by decide))) (Ne.symm (hp 71 432 (by decide) (by decide) (by decide))) (hl 184 408 432 (by decide) (by decide) (by decide) (by decide))
  have face15 : (edgeWeight col (99, 156) (99, 284) + edgeWeight col (99, 284) (99, 396) + edgeWeight col (99, 156) (99, 396)) % 2 = 0 := by
    rw [edge_symm col (99, 156) (99, 396)]
    exact ray_tri' (col 156) (col 284) (col 396) (col 99) (Ne.symm (hp 99 156 (by decide) (by decide) (by decide))) (Ne.symm (hp 99 284 (by decide) (by decide) (by decide))) (Ne.symm (hp 99 396 (by decide) (by decide) (by decide))) (hl 156 284 396 (by decide) (by decide) (by decide) (by decide))
  have face16 : (edgeWeight col (99, 156) (99, 284) + edgeWeight col (99, 284) (99, 408) + edgeWeight col (99, 156) (99, 408)) % 2 = 0 := by
    rw [edge_symm col (99, 156) (99, 408)]
    exact ray_tri' (col 156) (col 284) (col 408) (col 99) (Ne.symm (hp 99 156 (by decide) (by decide) (by decide))) (Ne.symm (hp 99 284 (by decide) (by decide) (by decide))) (Ne.symm (hp 99 408 (by decide) (by decide) (by decide))) (hl 156 284 408 (by decide) (by decide) (by decide) (by decide))
  have face17 : (edgeWeight col (99, 156) (99, 396) + edgeWeight col (99, 396) (99, 408) + edgeWeight col (99, 156) (99, 408)) % 2 = 0 := by
    rw [edge_symm col (99, 156) (99, 408)]
    exact ray_tri' (col 156) (col 396) (col 408) (col 99) (Ne.symm (hp 99 156 (by decide) (by decide) (by decide))) (Ne.symm (hp 99 396 (by decide) (by decide) (by decide))) (Ne.symm (hp 99 408 (by decide) (by decide) (by decide))) (hl 156 396 408 (by decide) (by decide) (by decide) (by decide))
  have face18 : (edgeWeight col (113, 142) (113, 270) + edgeWeight col (113, 270) (113, 396) + edgeWeight col (113, 142) (113, 396)) % 2 = 0 := by
    rw [edge_symm col (113, 142) (113, 396)]
    exact ray_tri' (col 142) (col 270) (col 396) (col 113) (Ne.symm (hp 113 142 (by decide) (by decide) (by decide))) (Ne.symm (hp 113 270 (by decide) (by decide) (by decide))) (Ne.symm (hp 113 396 (by decide) (by decide) (by decide))) (hl 142 270 396 (by decide) (by decide) (by decide) (by decide))
  have face19 : (edgeWeight col (113, 142) (113, 390) + edgeWeight col (113, 390) (113, 396) + edgeWeight col (113, 142) (113, 396)) % 2 = 0 := by
    rw [edge_symm col (113, 142) (113, 396)]
    exact ray_tri' (col 142) (col 390) (col 396) (col 113) (Ne.symm (hp 113 142 (by decide) (by decide) (by decide))) (Ne.symm (hp 113 390 (by decide) (by decide) (by decide))) (Ne.symm (hp 113 396 (by decide) (by decide) (by decide))) (hl 142 390 396 (by decide) (by decide) (by decide) (by decide))
  have face20 : (edgeWeight col (120, 135) (312, 135) + edgeWeight col (312, 135) (368, 135) + edgeWeight col (120, 135) (368, 135)) % 2 = 0 := by
    rw [edge_symm col (120, 135) (368, 135)]
    exact ray_tri (col 120) (col 312) (col 368) (col 135) (hp 120 135 (by decide) (by decide) (by decide)) (hp 312 135 (by decide) (by decide) (by decide)) (hp 368 135 (by decide) (by decide) (by decide)) (hl 120 312 368 (by decide) (by decide) (by decide) (by decide))
  have face21 : (edgeWeight col (60, 195) (284, 195) + edgeWeight col (284, 195) (312, 195) + edgeWeight col (60, 195) (312, 195)) % 2 = 0 := by
    rw [edge_symm col (60, 195) (312, 195)]
    exact ray_tri (col 60) (col 284) (col 312) (col 195) (hp 60 195 (by decide) (by decide) (by decide)) (hp 284 195 (by decide) (by decide) (by decide)) (hp 312 195 (by decide) (by decide) (by decide)) (hl 60 284 312 (by decide) (by decide) (by decide) (by decide))
  have face22 : (edgeWeight col (30, 225) (270, 225) + edgeWeight col (270, 225) (284, 225) + edgeWeight col (30, 225) (284, 225)) % 2 = 0 := by
    rw [edge_symm col (30, 225) (284, 225)]
    exact ray_tri (col 30) (col 270) (col 284) (col 225) (hp 30 225 (by decide) (by decide) (by decide)) (hp 270 225 (by decide) (by decide) (by decide)) (hp 284 225 (by decide) (by decide) (by decide)) (hl 30 270 284 (by decide) (by decide) (by decide) (by decide))
  have face23 : (edgeWeight col (113, 270) (225, 270) + edgeWeight col (225, 270) (240, 270) + edgeWeight col (113, 270) (240, 270)) % 2 = 0 := by
    rw [edge_symm col (113, 270) (240, 270)]
    exact ray_tri (col 113) (col 225) (col 240) (col 270) (hp 113 270 (by decide) (by decide) (by decide)) (hp 225 270 (by decide) (by decide) (by decide)) (hp 240 270 (by decide) (by decide) (by decide)) (hl 113 225 240 (by decide) (by decide) (by decide) (by decide))
  have face24 : (edgeWeight col (284, 99) (284, 195) + edgeWeight col (284, 195) (284, 225) + edgeWeight col (284, 99) (284, 225)) % 2 = 0 := by
    rw [edge_symm col (284, 99) (284, 225)]
    exact ray_tri' (col 99) (col 195) (col 225) (col 284) (Ne.symm (hp 284 99 (by decide) (by decide) (by decide))) (Ne.symm (hp 284 195 (by decide) (by decide) (by decide))) (Ne.symm (hp 284 225 (by decide) (by decide) (by decide))) (hl 99 195 225 (by decide) (by decide) (by decide) (by decide))
  have face25 : (edgeWeight col (99, 284) (195, 284) + edgeWeight col (195, 284) (225, 284) + edgeWeight col (99, 284) (225, 284)) % 2 = 0 := by
    rw [edge_symm col (99, 284) (225, 284)]
    exact ray_tri (col 99) (col 195) (col 225) (col 284) (hp 99 284 (by decide) (by decide) (by decide)) (hp 195 284 (by decide) (by decide) (by decide)) (hp 225 284 (by decide) (by decide) (by decide)) (hl 99 195 225 (by decide) (by decide) (by decide) (by decide))
  have face26 : (edgeWeight col (284, 99) (284, 195) + edgeWeight col (284, 195) (284, 226) + edgeWeight col (284, 99) (284, 226)) % 2 = 0 := by
    rw [edge_symm col (284, 99) (284, 226)]
    exact ray_tri' (col 99) (col 195) (col 226) (col 284) (Ne.symm (hp 284 99 (by decide) (by decide) (by decide))) (Ne.symm (hp 284 195 (by decide) (by decide) (by decide))) (Ne.symm (hp 284 226 (by decide) (by decide) (by decide))) (hl 99 195 226 (by decide) (by decide) (by decide) (by decide))
  have face27 : (edgeWeight col (284, 99) (284, 225) + edgeWeight col (284, 225) (284, 226) + edgeWeight col (284, 99) (284, 226)) % 2 = 0 := by
    rw [edge_symm col (284, 99) (284, 226)]
    exact ray_tri' (col 99) (col 225) (col 226) (col 284) (Ne.symm (hp 284 99 (by decide) (by decide) (by decide))) (Ne.symm (hp 284 225 (by decide) (by decide) (by decide))) (Ne.symm (hp 284 226 (by decide) (by decide) (by decide))) (hl 99 225 226 (by decide) (by decide) (by decide) (by decide))
  have face28 : (edgeWeight col (312, 71) (312, 135) + edgeWeight col (312, 135) (312, 195) + edgeWeight col (312, 71) (312, 195)) % 2 = 0 := by
    rw [edge_symm col (312, 71) (312, 195)]
    exact ray_tri' (col 71) (col 135) (col 195) (col 312) (Ne.symm (hp 312 71 (by decide) (by decide) (by decide))) (Ne.symm (hp 312 135 (by decide) (by decide) (by decide))) (Ne.symm (hp 312 195 (by decide) (by decide) (by decide))) (hl 71 135 195 (by decide) (by decide) (by decide) (by decide))
  have face29 : (edgeWeight col (71, 312) (135, 312) + edgeWeight col (135, 312) (195, 312) + edgeWeight col (71, 312) (195, 312)) % 2 = 0 := by
    rw [edge_symm col (71, 312) (195, 312)]
    exact ray_tri (col 71) (col 135) (col 195) (col 312) (hp 71 312 (by decide) (by decide) (by decide)) (hp 135 312 (by decide) (by decide) (by decide)) (hp 195 312 (by decide) (by decide) (by decide)) (hl 71 135 195 (by decide) (by decide) (by decide) (by decide))
  have face30 : (edgeWeight col (312, 71) (312, 135) + edgeWeight col (312, 135) (312, 198) + edgeWeight col (312, 71) (312, 198)) % 2 = 0 := by
    rw [edge_symm col (312, 71) (312, 198)]
    exact ray_tri' (col 71) (col 135) (col 198) (col 312) (Ne.symm (hp 312 71 (by decide) (by decide) (by decide))) (Ne.symm (hp 312 135 (by decide) (by decide) (by decide))) (Ne.symm (hp 312 198 (by decide) (by decide) (by decide))) (hl 71 135 198 (by decide) (by decide) (by decide) (by decide))
  have face31 : (edgeWeight col (312, 71) (312, 195) + edgeWeight col (312, 195) (312, 198) + edgeWeight col (312, 71) (312, 198)) % 2 = 0 := by
    rw [edge_symm col (312, 71) (312, 198)]
    exact ray_tri' (col 71) (col 195) (col 198) (col 312) (Ne.symm (hp 312 71 (by decide) (by decide) (by decide))) (Ne.symm (hp 312 195 (by decide) (by decide) (by decide))) (Ne.symm (hp 312 198 (by decide) (by decide) (by decide))) (hl 71 195 198 (by decide) (by decide) (by decide) (by decide))
  have face32 : (edgeWeight col (368, 15) (368, 135) + edgeWeight col (368, 135) (368, 142) + edgeWeight col (368, 15) (368, 142)) % 2 = 0 := by
    rw [edge_symm col (368, 15) (368, 142)]
    exact ray_tri' (col 15) (col 135) (col 142) (col 368) (Ne.symm (hp 368 15 (by decide) (by decide) (by decide))) (Ne.symm (hp 368 135 (by decide) (by decide) (by decide))) (Ne.symm (hp 368 142 (by decide) (by decide) (by decide))) (hl 15 135 142 (by decide) (by decide) (by decide) (by decide))
  have face33 : (edgeWeight col (57, 390) (113, 390) + edgeWeight col (113, 390) (120, 390) + edgeWeight col (57, 390) (120, 390)) % 2 = 0 := by
    rw [edge_symm col (57, 390) (120, 390)]
    exact ray_tri (col 57) (col 113) (col 120) (col 390) (hp 57 390 (by decide) (by decide) (by decide)) (hp 113 390 (by decide) (by decide) (by decide)) (hp 120 390 (by decide) (by decide) (by decide)) (hl 57 113 120 (by decide) (by decide) (by decide) (by decide))
  have face34 : (edgeWeight col (51, 396) (99, 396) + edgeWeight col (99, 396) (113, 396) + edgeWeight col (51, 396) (113, 396)) % 2 = 0 := by
    rw [edge_symm col (51, 396) (113, 396)]
    exact ray_tri (col 51) (col 99) (col 113) (col 396) (hp 51 396 (by decide) (by decide) (by decide)) (hp 99 396 (by decide) (by decide) (by decide)) (hp 113 396 (by decide) (by decide) (by decide)) (hl 51 99 113 (by decide) (by decide) (by decide) (by decide))
  have face35 : (edgeWeight col (39, 408) (71, 408) + edgeWeight col (71, 408) (99, 408) + edgeWeight col (39, 408) (99, 408)) % 2 = 0 := by
    rw [edge_symm col (39, 408) (99, 408)]
    exact ray_tri (col 39) (col 71) (col 99) (col 408) (hp 39 408 (by decide) (by decide) (by decide)) (hp 71 408 (by decide) (by decide) (by decide)) (hp 99 408 (by decide) (by decide) (by decide)) (hl 39 71 99 (by decide) (by decide) (by decide) (by decide))
  have face36 : (edgeWeight col (29, 450) (57, 450) + edgeWeight col (57, 450) (60, 450) + edgeWeight col (29, 450) (60, 450)) % 2 = 0 := by
    rw [edge_symm col (29, 450) (60, 450)]
    exact ray_tri (col 29) (col 57) (col 60) (col 450) (hp 29 450 (by decide) (by decide) (by decide)) (hp 57 450 (by decide) (by decide) (by decide)) (hp 60 450 (by decide) (by decide) (by decide)) (hl 29 57 60 (by decide) (by decide) (by decide) (by decide))
  have face37 : (edgeWeight col (27, 452) (51, 452) + edgeWeight col (51, 452) (57, 452) + edgeWeight col (27, 452) (57, 452)) % 2 = 0 := by
    rw [edge_symm col (27, 452) (57, 452)]
    exact ray_tri (col 27) (col 51) (col 57) (col 452) (hp 27 452 (by decide) (by decide) (by decide)) (hp 51 452 (by decide) (by decide) (by decide)) (hp 57 452 (by decide) (by decide) (by decide)) (hl 27 51 57 (by decide) (by decide) (by decide) (by decide))
  have face38 : (edgeWeight col (23, 456) (39, 456) + edgeWeight col (39, 456) (51, 456) + edgeWeight col (23, 456) (51, 456)) % 2 = 0 := by
    rw [edge_symm col (23, 456) (51, 456)]
    exact ray_tri (col 23) (col 39) (col 51) (col 456) (hp 23 456 (by decide) (by decide) (by decide)) (hp 39 456 (by decide) (by decide) (by decide)) (hp 51 456 (by decide) (by decide) (by decide)) (hl 23 39 51 (by decide) (by decide) (by decide) (by decide))
  have face39 : (edgeWeight col (15, 480) (23, 480) + edgeWeight col (23, 480) (27, 480) + edgeWeight col (15, 480) (27, 480)) % 2 = 0 := by
    rw [edge_symm col (15, 480) (27, 480)]
    exact ray_tri (col 15) (col 23) (col 27) (col 480) (hp 15 480 (by decide) (by decide) (by decide)) (hp 23 480 (by decide) (by decide) (by decide)) (hp 27 480 (by decide) (by decide) (by decide)) (hl 15 23 27 (by decide) (by decide) (by decide) (by decide))
  have face40 : (edgeWeight col (15, 480) (27, 480) + edgeWeight col (27, 480) (29, 480) + edgeWeight col (15, 480) (29, 480)) % 2 = 0 := by
    rw [edge_symm col (15, 480) (29, 480)]
    exact ray_tri (col 15) (col 27) (col 29) (col 480) (hp 15 480 (by decide) (by decide) (by decide)) (hp 27 480 (by decide) (by decide) (by decide)) (hp 29 480 (by decide) (by decide) (by decide)) (hl 15 27 29 (by decide) (by decide) (by decide) (by decide))
  have face41 : (edgeWeight col (15, 480) (29, 480) + edgeWeight col (29, 480) (30, 480) + edgeWeight col (15, 480) (30, 480)) % 2 = 0 := by
    rw [edge_symm col (15, 480) (30, 480)]
    exact ray_tri (col 15) (col 29) (col 30) (col 480) (hp 15 480 (by decide) (by decide) (by decide)) (hp 29 480 (by decide) (by decide) (by decide)) (hp 30 480 (by decide) (by decide) (by decide)) (hl 15 29 30 (by decide) (by decide) (by decide) (by decide))
  have face42 : (edgeWeight col (15, 480) (23, 480) + edgeWeight col (23, 456) (23, 480) + edgeWeight col (23, 456) (39, 456) + edgeWeight col (39, 456) (39, 464) + edgeWeight col (15, 464) (39, 464) + edgeWeight col (15, 464) (15, 480)) % 2 = 0 := by
    rw [edge_symm col (23, 456) (23, 480)]
    rw [edge_symm col (15, 464) (39, 464)]
    exact ray_hex (col 15) (col 23) (col 39) (col 480) (col 456) (col 464) (hp 15 480 (by decide) (by decide) (by decide)) (hp 23 480 (by decide) (by decide) (by decide)) (hp 23 456 (by decide) (by decide) (by decide)) (hp 39 456 (by decide) (by decide) (by decide)) (hp 39 464 (by decide) (by decide) (by decide)) (hp 15 464 (by decide) (by decide) (by decide)) (hl 15 23 39 (by decide) (by decide) (by decide) (by decide)) (hl 480 456 464 (by decide) (by decide) (by decide) (by decide))
  have face43 : (edgeWeight col (15, 480) (30, 480) + edgeWeight col (30, 225) (30, 480) + edgeWeight col (30, 225) (270, 225) + edgeWeight col (270, 225) (270, 240) + edgeWeight col (15, 240) (270, 240) + edgeWeight col (15, 240) (15, 480)) % 2 = 0 := by
    rw [edge_symm col (30, 225) (30, 480)]
    rw [edge_symm col (15, 240) (270, 240)]
    exact ray_hex (col 15) (col 30) (col 270) (col 480) (col 225) (col 240) (hp 15 480 (by decide) (by decide) (by decide)) (hp 30 480 (by decide) (by decide) (by decide)) (hp 30 225 (by decide) (by decide) (by decide)) (hp 270 225 (by decide) (by decide) (by decide)) (hp 270 240 (by decide) (by decide) (by decide)) (hp 15 240 (by decide) (by decide) (by decide)) (hl 15 30 270 (by decide) (by decide) (by decide) (by decide)) (hl 480 225 240 (by decide) (by decide) (by decide) (by decide))
  have face44 : (edgeWeight col (15, 464) (39, 464) + edgeWeight col (39, 408) (39, 464) + edgeWeight col (39, 408) (71, 408) + edgeWeight col (71, 408) (71, 432) + edgeWeight col (15, 432) (71, 432) + edgeWeight col (15, 432) (15, 464)) % 2 = 0 := by
    rw [edge_symm col (39, 408) (39, 464)]
    rw [edge_symm col (15, 432) (71, 432)]
    exact ray_hex (col 15) (col 39) (col 71) (col 464) (col 408) (col 432) (hp 15 464 (by decide) (by decide) (by decide)) (hp 39 464 (by decide) (by decide) (by decide)) (hp 39 408 (by decide) (by decide) (by decide)) (hp 71 408 (by decide) (by decide) (by decide)) (hp 71 432 (by decide) (by decide) (by decide)) (hp 15 432 (by decide) (by decide) (by decide)) (hl 15 39 71 (by decide) (by decide) (by decide) (by decide)) (hl 464 408 432 (by decide) (by decide) (by decide) (by decide))
  have face45 : (edgeWeight col (15, 432) (71, 432) + edgeWeight col (71, 312) (71, 432) + edgeWeight col (71, 312) (135, 312) + edgeWeight col (135, 312) (135, 368) + edgeWeight col (15, 368) (135, 368) + edgeWeight col (15, 368) (15, 432)) % 2 = 0 := by
    rw [edge_symm col (71, 312) (71, 432)]
    rw [edge_symm col (15, 368) (135, 368)]
    exact ray_hex (col 15) (col 71) (col 135) (col 432) (col 312) (col 368) (hp 15 432 (by decide) (by decide) (by decide)) (hp 71 432 (by decide) (by decide) (by decide)) (hp 71 312 (by decide) (by decide) (by decide)) (hp 135 312 (by decide) (by decide) (by decide)) (hp 135 368 (by decide) (by decide) (by decide)) (hp 15 368 (by decide) (by decide) (by decide)) (hl 15 71 135 (by decide) (by decide) (by decide) (by decide)) (hl 432 312 368 (by decide) (by decide) (by decide) (by decide))
  have face46 : (edgeWeight col (23, 480) (27, 480) + edgeWeight col (27, 452) (27, 480) + edgeWeight col (27, 452) (51, 452) + edgeWeight col (51, 452) (51, 456) + edgeWeight col (23, 456) (51, 456) + edgeWeight col (23, 456) (23, 480)) % 2 = 0 := by
    rw [edge_symm col (27, 452) (27, 480)]
    rw [edge_symm col (23, 456) (51, 456)]
    exact ray_hex (col 23) (col 27) (col 51) (col 480) (col 452) (col 456) (hp 23 480 (by decide) (by decide) (by decide)) (hp 27 480 (by decide) (by decide) (by decide)) (hp 27 452 (by decide) (by decide) (by decide)) (hp 51 452 (by decide) (by decide) (by decide)) (hp 51 456 (by decide) (by decide) (by decide)) (hp 23 456 (by decide) (by decide) (by decide)) (hl 23 27 51 (by decide) (by decide) (by decide) (by decide)) (hl 480 452 456 (by decide) (by decide) (by decide) (by decide))
  have face47 : (edgeWeight col (27, 480) (29, 480) + edgeWeight col (29, 450) (29, 480) + edgeWeight col (29, 450) (57, 450) + edgeWeight col (57, 450) (57, 452) + edgeWeight col (27, 452) (57, 452) + edgeWeight col (27, 452) (27, 480)) % 2 = 0 := by
    rw [edge_symm col (29, 450) (29, 480)]
    rw [edge_symm col (27, 452) (57, 452)]
    exact ray_hex (col 27) (col 29) (col 57) (col 480) (col 450) (col 452) (hp 27 480 (by decide) (by decide) (by decide)) (hp 29 480 (by decide) (by decide) (by decide)) (hp 29 450 (by decide) (by decide) (by decide)) (hp 57 450 (by decide) (by decide) (by decide)) (hp 57 452 (by decide) (by decide) (by decide)) (hp 27 452 (by decide) (by decide) (by decide)) (hl 27 29 57 (by decide) (by decide) (by decide) (by decide)) (hl 480 450 452 (by decide) (by decide) (by decide) (by decide))
  have face48 : (edgeWeight col (29, 480) (30, 480) + edgeWeight col (30, 225) (30, 480) + edgeWeight col (30, 225) (284, 225) + edgeWeight col (284, 225) (284, 226) + edgeWeight col (29, 226) (284, 226) + edgeWeight col (29, 226) (29, 480)) % 2 = 0 := by
    rw [edge_symm col (30, 225) (30, 480)]
    rw [edge_symm col (29, 226) (284, 226)]
    exact ray_hex (col 29) (col 30) (col 284) (col 480) (col 225) (col 226) (hp 29 480 (by decide) (by decide) (by decide)) (hp 30 480 (by decide) (by decide) (by decide)) (hp 30 225 (by decide) (by decide) (by decide)) (hp 284 225 (by decide) (by decide) (by decide)) (hp 284 226 (by decide) (by decide) (by decide)) (hp 29 226 (by decide) (by decide) (by decide)) (hl 29 30 284 (by decide) (by decide) (by decide) (by decide)) (hl 480 225 226 (by decide) (by decide) (by decide) (by decide))
  have face49 : (edgeWeight col (29, 450) (60, 450) + edgeWeight col (60, 195) (60, 450) + edgeWeight col (60, 195) (284, 195) + edgeWeight col (284, 195) (284, 226) + edgeWeight col (29, 226) (284, 226) + edgeWeight col (29, 226) (29, 450)) % 2 = 0 := by
    rw [edge_symm col (60, 195) (60, 450)]
    rw [edge_symm col (29, 226) (284, 226)]
    exact ray_hex (col 29) (col 60) (col 284) (col 450) (col 195) (col 226) (hp 29 450 (by decide) (by decide) (by decide)) (hp 60 450 (by decide) (by decide) (by decide)) (hp 60 195 (by decide) (by decide) (by decide)) (hp 284 195 (by decide) (by decide) (by decide)) (hp 284 226 (by decide) (by decide) (by decide)) (hp 29 226 (by decide) (by decide) (by decide)) (hl 29 60 284 (by decide) (by decide) (by decide) (by decide)) (hl 450 195 226 (by decide) (by decide) (by decide) (by decide))
  have face50 : (edgeWeight col (39, 456) (51, 456) + edgeWeight col (51, 396) (51, 456) + edgeWeight col (51, 396) (99, 396) + edgeWeight col (99, 396) (99, 408) + edgeWeight col (39, 408) (99, 408) + edgeWeight col (39, 408) (39, 456)) % 2 = 0 := by
    rw [edge_symm col (51, 396) (51, 456)]
    rw [edge_symm col (39, 408) (99, 408)]
    exact ray_hex (col 39) (col 51) (col 99) (col 456) (col 396) (col 408) (hp 39 456 (by decide) (by decide) (by decide)) (hp 51 456 (by decide) (by decide) (by decide)) (hp 51 396 (by decide) (by decide) (by decide)) (hp 99 396 (by decide) (by decide) (by decide)) (hp 99 408 (by decide) (by decide) (by decide)) (hp 39 408 (by decide) (by decide) (by decide)) (hl 39 51 99 (by decide) (by decide) (by decide) (by decide)) (hl 456 396 408 (by decide) (by decide) (by decide) (by decide))
  have face51 : (edgeWeight col (51, 452) (57, 452) + edgeWeight col (57, 390) (57, 452) + edgeWeight col (57, 390) (113, 390) + edgeWeight col (113, 390) (113, 396) + edgeWeight col (51, 396) (113, 396) + edgeWeight col (51, 396) (51, 452)) % 2 = 0 := by
    rw [edge_symm col (57, 390) (57, 452)]
    rw [edge_symm col (51, 396) (113, 396)]
    exact ray_hex (col 51) (col 57) (col 113) (col 452) (col 390) (col 396) (hp 51 452 (by decide) (by decide) (by decide)) (hp 57 452 (by decide) (by decide) (by decide)) (hp 57 390 (by decide) (by decide) (by decide)) (hp 113 390 (by decide) (by decide) (by decide)) (hp 113 396 (by decide) (by decide) (by decide)) (hp 51 396 (by decide) (by decide) (by decide)) (hl 51 57 113 (by decide) (by decide) (by decide) (by decide)) (hl 452 390 396 (by decide) (by decide) (by decide) (by decide))
  have face52 : (edgeWeight col (57, 450) (60, 450) + edgeWeight col (60, 195) (60, 450) + edgeWeight col (60, 195) (312, 195) + edgeWeight col (312, 195) (312, 198) + edgeWeight col (57, 198) (312, 198) + edgeWeight col (57, 198) (57, 450)) % 2 = 0 := by
    rw [edge_symm col (60, 195) (60, 450)]
    rw [edge_symm col (57, 198) (312, 198)]
    exact ray_hex (col 57) (col 60) (col 312) (col 450) (col 195) (col 198) (hp 57 450 (by decide) (by decide) (by decide)) (hp 60 450 (by decide) (by decide) (by decide)) (hp 60 195 (by decide) (by decide) (by decide)) (hp 312 195 (by decide) (by decide) (by decide)) (hp 312 198 (by decide) (by decide) (by decide)) (hp 57 198 (by decide) (by decide) (by decide)) (hl 57 60 312 (by decide) (by decide) (by decide) (by decide)) (hl 450 195 198 (by decide) (by decide) (by decide) (by decide))
  have face53 : (edgeWeight col (57, 390) (120, 390) + edgeWeight col (120, 135) (120, 390) + edgeWeight col (120, 135) (312, 135) + edgeWeight col (312, 135) (312, 198) + edgeWeight col (57, 198) (312, 198) + edgeWeight col (57, 198) (57, 390)) % 2 = 0 := by
    rw [edge_symm col (120, 135) (120, 390)]
    rw [edge_symm col (57, 198) (312, 198)]
    exact ray_hex (col 57) (col 120) (col 312) (col 390) (col 135) (col 198) (hp 57 390 (by decide) (by decide) (by decide)) (hp 120 390 (by decide) (by decide) (by decide)) (hp 120 135 (by decide) (by decide) (by decide)) (hp 312 135 (by decide) (by decide) (by decide)) (hp 312 198 (by decide) (by decide) (by decide)) (hp 57 198 (by decide) (by decide) (by decide)) (hl 57 120 312 (by decide) (by decide) (by decide) (by decide)) (hl 390 135 198 (by decide) (by decide) (by decide) (by decide))
  have face54 : (edgeWeight col (71, 408) (99, 408) + edgeWeight col (99, 284) (99, 408) + edgeWeight col (99, 284) (195, 284) + edgeWeight col (195, 284) (195, 312) + edgeWeight col (71, 312) (195, 312) + edgeWeight col (71, 312) (71, 408)) % 2 = 0 := by
    rw [edge_symm col (99, 284) (99, 408)]
    rw [edge_symm col (71, 312) (195, 312)]
    exact ray_hex (col 71) (col 99) (col 195) (col 408) (col 284) (col 312) (hp 71 408 (by decide) (by decide) (by decide)) (hp 99 408 (by decide) (by decide) (by decide)) (hp 99 284 (by decide) (by decide) (by decide)) (hp 195 284 (by decide) (by decide) (by decide)) (hp 195 312 (by decide) (by decide) (by decide)) (hp 71 312 (by decide) (by decide) (by decide)) (hl 71 99 195 (by decide) (by decide) (by decide) (by decide)) (hl 408 284 312 (by decide) (by decide) (by decide) (by decide))
  have face55 : (edgeWeight col (99, 396) (113, 396) + edgeWeight col (113, 270) (113, 396) + edgeWeight col (113, 270) (225, 270) + edgeWeight col (225, 270) (225, 284) + edgeWeight col (99, 284) (225, 284) + edgeWeight col (99, 284) (99, 396)) % 2 = 0 := by
    rw [edge_symm col (113, 270) (113, 396)]
    rw [edge_symm col (99, 284) (225, 284)]
    exact ray_hex (col 99) (col 113) (col 225) (col 396) (col 270) (col 284) (hp 99 396 (by decide) (by decide) (by decide)) (hp 113 396 (by decide) (by decide) (by decide)) (hp 113 270 (by decide) (by decide) (by decide)) (hp 225 270 (by decide) (by decide) (by decide)) (hp 225 284 (by decide) (by decide) (by decide)) (hp 99 284 (by decide) (by decide) (by decide)) (hl 99 113 225 (by decide) (by decide) (by decide) (by decide)) (hl 396 270 284 (by decide) (by decide) (by decide) (by decide))
  have face56 : (edgeWeight col (113, 390) (120, 390) + edgeWeight col (120, 135) (120, 390) + edgeWeight col (120, 135) (368, 135) + edgeWeight col (368, 135) (368, 142) + edgeWeight col (113, 142) (368, 142) + edgeWeight col (113, 142) (113, 390)) % 2 = 0 := by
    rw [edge_symm col (120, 135) (120, 390)]
    rw [edge_symm col (113, 142) (368, 142)]
    exact ray_hex (col 113) (col 120) (col 368) (col 390) (col 135) (col 142) (hp 113 390 (by decide) (by decide) (by decide)) (hp 120 390 (by decide) (by decide) (by decide)) (hp 120 135 (by decide) (by decide) (by decide)) (hp 368 135 (by decide) (by decide) (by decide)) (hp 368 142 (by decide) (by decide) (by decide)) (hp 113 142 (by decide) (by decide) (by decide)) (hl 113 120 368 (by decide) (by decide) (by decide) (by decide)) (hl 390 135 142 (by decide) (by decide) (by decide) (by decide))
  have face57 : (edgeWeight col (113, 270) (240, 270) + edgeWeight col (240, 15) (240, 270) + edgeWeight col (240, 15) (368, 15) + edgeWeight col (368, 15) (368, 142) + edgeWeight col (113, 142) (368, 142) + edgeWeight col (113, 142) (113, 270)) % 2 = 0 := by
    rw [edge_symm col (240, 15) (240, 270)]
    rw [edge_symm col (113, 142) (368, 142)]
    exact ray_hex (col 113) (col 240) (col 368) (col 270) (col 15) (col 142) (hp 113 270 (by decide) (by decide) (by decide)) (hp 240 270 (by decide) (by decide) (by decide)) (hp 240 15 (by decide) (by decide) (by decide)) (hp 368 15 (by decide) (by decide) (by decide)) (hp 368 142 (by decide) (by decide) (by decide)) (hp 113 142 (by decide) (by decide) (by decide)) (hl 113 240 368 (by decide) (by decide) (by decide) (by decide)) (hl 270 15 142 (by decide) (by decide) (by decide) (by decide))
  have swap0 : (edgeWeight col (15, 240) (15, 368) + edgeWeight col (240, 15) (368, 15) + side (col 15) (col 240) + side (col 15) (col 368)) % 2 = 0 := by
    exact ray_swap _ _ _ _ (hp 15 240 (by decide) (by decide) (by decide)) (hp 15 368 (by decide) (by decide) (by decide)) (Or.inl rfl)
  have swap1 : (edgeWeight col (15, 368) (135, 368) + edgeWeight col (368, 15) (368, 135) + side (col 15) (col 368) + side (col 135) (col 368)) % 2 = 0 := by
    exact ray_swap _ _ _ _ (hp 15 368 (by decide) (by decide) (by decide)) (hp 135 368 (by decide) (by decide) (by decide)) (Or.inr rfl)
  have swap2 : (edgeWeight col (135, 312) (135, 368) + edgeWeight col (312, 135) (368, 135) + side (col 135) (col 368) + side (col 135) (col 312)) % 2 = 0 := by
    rw [edge_symm col (135, 312) (135, 368)]
    rw [edge_symm col (312, 135) (368, 135)]
    exact ray_swap _ _ _ _ (hp 135 368 (by decide) (by decide) (by decide)) (hp 135 312 (by decide) (by decide) (by decide)) (Or.inl rfl)
  have swap3 : (edgeWeight col (135, 312) (195, 312) + edgeWeight col (312, 135) (312, 195) + side (col 135) (col 312) + side (col 195) (col 312)) % 2 = 0 := by
    exact ray_swap _ _ _ _ (hp 135 312 (by decide) (by decide) (by decide)) (hp 195 312 (by decide) (by decide) (by decide)) (Or.inr rfl)
  have swap4 : (edgeWeight col (195, 284) (195, 312) + edgeWeight col (284, 195) (312, 195) + side (col 195) (col 312) + side (col 195) (col 284)) % 2 = 0 := by
    rw [edge_symm col (195, 284) (195, 312)]
    rw [edge_symm col (284, 195) (312, 195)]
    exact ray_swap _ _ _ _ (hp 195 312 (by decide) (by decide) (by decide)) (hp 195 284 (by decide) (by decide) (by decide)) (Or.inl rfl)
  have swap5 : (edgeWeight col (195, 284) (225, 284) + edgeWeight col (284, 195) (284, 225) + side (col 195) (col 284) + side (col 225) (col 284)) % 2 = 0 := by
    exact ray_swap _ _ _ _ (hp 195 284 (by decide) (by decide) (by decide)) (hp 225 284 (by decide) (by decide) (by decide)) (Or.inr rfl)
  have swap6 : (edgeWeight col (225, 270) (225, 284) + edgeWeight col (270, 225) (284, 225) + side (col 225) (col 284) + side (col 225) (col 270)) % 2 = 0 := by
    rw [edge_symm col (225, 270) (225, 284)]
    rw [edge_symm col (270, 225) (284, 225)]
    exact ray_swap _ _ _ _ (hp 225 284 (by decide) (by decide) (by decide)) (hp 225 270 (by decide) (by decide) (by decide)) (Or.inl rfl)
  have swap7 : (edgeWeight col (225, 270) (240, 270) + edgeWeight col (270, 225) (270, 240) + side (col 225) (col 270) + side (col 240) (col 270)) % 2 = 0 := by
    exact ray_swap _ _ _ _ (hp 225 270 (by decide) (by decide) (by decide)) (hp 240 270 (by decide) (by decide) (by decide)) (Or.inr rfl)
  have swap8 : (edgeWeight col (240, 15) (240, 270) + edgeWeight col (15, 240) (270, 240) + side (col 240) (col 270) + side (col 240) (col 15)) % 2 = 0 := by
    rw [edge_symm col (240, 15) (240, 270)]
    rw [edge_symm col (15, 240) (270, 240)]
    exact ray_swap _ _ _ _ (hp 240 270 (by decide) (by decide) (by decide)) (hp 240 15 (by decide) (by decide) (by decide)) (Or.inl rfl)
  have hswap := side_swap (col 15) (col 240) (hp 15 240 (by decide) (by decide) (by decide))
  have hFaces := (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ face0 face1) face2) face3) face4) face5) face6) face7) face8) face9) face10) face11) face12) face13) face14) face15) face16) face17) face18) face19) face20) face21) face22) face23) face24) face25) face26) face27) face28) face29) face30) face31) face32) face33) face34) face35) face36) face37) face38) face39) face40) face41) face42) face43) face44) face45) face46) face47) face48) face49) face50) face51) face52) face53) face54) face55) face56) face57)
  have hSwaps := (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ (evenAdd _ _ swap0 swap1) swap2) swap3) swap4) swap5) swap6) swap7) swap8)
  clear face0 face1 face2 face3 face4 face5 face6 face7 face8 face9 face10 face11 face12 face13 face14 face15 face16 face17 face18 face19 face20 face21 face22 face23 face24 face25 face26 face27 face28 face29 face30 face31 face32 face33 face34 face35 face36 face37 face38 face39 face40 face41 face42 face43 face44 face45 face46 face47 face48 face49 face50 face51 face52 face53 face54 face55 face56 face57 swap0 swap1 swap2 swap3 swap4 swap5 swap6 swap7 swap8
  omega

#print axioms no_color
end GroundTenAll
end StahlFour

