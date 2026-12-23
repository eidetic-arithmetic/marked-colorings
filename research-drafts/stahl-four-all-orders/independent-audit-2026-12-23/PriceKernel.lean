import PriceKernelRowBase
import PriceKernelFloors01
import PriceKernelFloors02
import PriceKernelFloors03
import PriceKernelFloors04
import PriceKernelFloors05
import PriceKernelFloors06
import PriceKernelFloors07
import PriceKernelFloors08

namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rowKernel01 : verifies ⟨14,3,1,64,2624,116⟩ = true := by
  apply verifies_of_floor_eq _ 50160
  · change floorPrice 13 2624 = 50160
    exact floor_13_2624
  · decide
#print axioms rowKernel01

theorem rowKernel02 : verifies ⟨15,3,1,60,3030,2660⟩ = true := by
  apply verifies_of_floor_eq _ 68940
  · change floorPrice 14 3030 = 68940
    exact floor_14_3030
  · decide
#print axioms rowKernel02

theorem rowKernel03 : verifies ⟨16,3,1,56,3416,6676⟩ = true := by
  apply verifies_of_floor_eq _ 90936
  · change floorPrice 15 3416 = 90936
    exact floor_15_3416
  · decide
#print axioms rowKernel03

theorem rowKernel04 : verifies ⟨16,3,2,56,2828,1428⟩ = true := by
  apply verifies_of_floor_eq _ 65304
  · change floorPrice 14 2828 = 65304
    exact floor_14_2828
  · decide
#print axioms rowKernel04

theorem rowKernel05 : verifies ⟨16,4,1,58,3538,15938⟩ = true := by
  apply verifies_of_floor_eq _ 93498
  · change floorPrice 15 3538 = 93498
    exact floor_15_3538
  · decide
#print axioms rowKernel05

theorem rowKernel06 : verifies ⟨16,4,2,60,3030,10780⟩ = true := by
  apply verifies_of_floor_eq _ 68940
  · change floorPrice 14 3030 = 68940
    exact floor_14_3030
  · decide
#print axioms rowKernel06

theorem rowKernel07 : verifies ⟨16,4,3,66,2706,6946⟩ = true := by
  apply verifies_of_floor_eq _ 51366
  · change floorPrice 13 2706 = 51366
    exact floor_13_2706
  · decide
#print axioms rowKernel07

theorem rowKernel08 : verifies ⟨16,4,4,77,2502,4368⟩ = true := by
  apply verifies_of_floor_eq _ 38118
  · change floorPrice 12 2502 = 38118
    exact floor_12_2502
  · decide
#print axioms rowKernel08

theorem rowKernel09 : verifies ⟨17,2,1,52,3770,1180⟩ = true := by
  apply verifies_of_floor_eq _ 116080
  · change floorPrice 16 3770 = 116080
    exact floor_16_3770
  · decide
#print axioms rowKernel09

theorem rowKernel10 : verifies ⟨17,3,1,52,3770,12520⟩ = true := by
  apply verifies_of_floor_eq _ 116080
  · change floorPrice 16 3770 = 116080
    exact floor_16_3770
  · decide
#print axioms rowKernel10

theorem rowKernel11 : verifies ⟨17,3,2,52,3172,5912⟩ = true := by
  apply verifies_of_floor_eq _ 85812
  · change floorPrice 15 3172 = 85812
    exact floor_15_3172
  · decide
#print axioms rowKernel11

theorem rowKernel12 : verifies ⟨17,3,3,52,2626,696⟩ = true := by
  apply verifies_of_floor_eq _ 61668
  · change floorPrice 14 2626 = 61668
    exact floor_14_2626
  · decide
#print axioms rowKernel12

theorem rowKernel13 : verifies ⟨18,2,1,49,4165,8912⟩ = true := by
  apply verifies_of_floor_eq _ 148620
  · change floorPrice 17 4165 = 148620
    exact floor_17_4165
  · decide
#print axioms rowKernel13

theorem rowKernel14 : verifies ⟨18,3,1,49,4165,22826⟩ = true := by
  apply verifies_of_floor_eq _ 148620
  · change floorPrice 17 4165 = 148620
    exact floor_17_4165
  · decide
#print axioms rowKernel14

theorem rowKernel15 : verifies ⟨18,3,2,49,3553,12500⟩ = true := by
  apply verifies_of_floor_eq _ 110872
  · change floorPrice 16 3553 = 110872
    exact floor_16_3553
  · decide
#print axioms rowKernel15

theorem rowKernel16 : verifies ⟨18,3,3,49,2989,5910⟩ = true := by
  apply verifies_of_floor_eq _ 81969
  · change floorPrice 15 2989 = 81969
    exact floor_15_2989
  · decide
#print axioms rowKernel16

theorem rowKernel17 : verifies ⟨19,1,1,46,4531,2148⟩ = true := by
  apply verifies_of_floor_eq _ 184992
  · change floorPrice 18 4531 = 184992
    exact floor_18_4531
  · decide
#print axioms rowKernel17

theorem rowKernel18 : verifies ⟨19,2,1,46,4531,18792⟩ = true := by
  apply verifies_of_floor_eq _ 184992
  · change floorPrice 18 4531 = 184992
    exact floor_18_4531
  · decide
#print axioms rowKernel18

theorem rowKernel19 : verifies ⟨19,2,2,46,3910,6560⟩ = true := by
  apply verifies_of_floor_eq _ 141480
  · change floorPrice 17 3910 = 141480
    exact floor_17_3910
  · decide
#print axioms rowKernel19

theorem rowKernel20 : verifies ⟨19,3,1,47,4630,30015⟩ = true := by
  apply verifies_of_floor_eq _ 188160
  · change floorPrice 18 4630 = 188160
    exact floor_18_4630
  · decide
#print axioms rowKernel20

theorem rowKernel21 : verifies ⟨19,3,2,46,3910,17732⟩ = true := by
  apply verifies_of_floor_eq _ 141480
  · change floorPrice 17 3910 = 141480
    exact floor_17_3910
  · decide
#print axioms rowKernel21

theorem rowKernel22 : verifies ⟨19,3,3,46,3335,7652⟩ = true := by
  apply verifies_of_floor_eq _ 105640
  · change floorPrice 16 3335 = 105640
    exact floor_16_3335
  · decide
#print axioms rowKernel22

theorem rowKernel23 : verifies ⟨20,1,1,41,4633,10180⟩ = true := by
  apply verifies_of_floor_eq _ 216788
  · change floorPrice 19 4633 = 216788
    exact floor_19_4633
  · decide
#print axioms rowKernel23

theorem rowKernel24 : verifies ⟨20,2,1,44,4972,25520⟩ = true := by
  apply verifies_of_floor_eq _ 228992
  · change floorPrice 19 4972 = 228992
    exact floor_19_4972
  · decide
#print axioms rowKernel24

theorem rowKernel25 : verifies ⟨20,2,2,44,4334,11120⟩ = true := by
  apply verifies_of_floor_eq _ 178688
  · change floorPrice 18 4334 = 178688
    exact floor_18_4334
  · decide
#print axioms rowKernel25

theorem rowKernel26 : verifies ⟨20,3,1,51,5763,45685⟩ = true := by
  apply verifies_of_floor_eq _ 257468
  · change floorPrice 19 5763 = 257468
    exact floor_19_5763
  · decide
#print axioms rowKernel26

theorem rowKernel27 : verifies ⟨20,3,2,44,4334,31040⟩ = true := by
  apply verifies_of_floor_eq _ 178688
  · change floorPrice 18 4334 = 178688
    exact floor_18_4334
  · decide
#print axioms rowKernel27

theorem rowKernel28 : verifies ⟨20,3,3,44,3740,18992⟩ = true := by
  apply verifies_of_floor_eq _ 136720
  · change floorPrice 17 3740 = 136720
    exact floor_17_3740
  · decide
#print axioms rowKernel28

theorem rowKernel29 : verifies ⟨21,1,1,40,5140,18080⟩ = true := by
  apply verifies_of_floor_eq _ 268100
  · change floorPrice 20 5140 = 268100
    exact floor_20_5140
  · decide
#print axioms rowKernel29

theorem rowKernel30 : verifies ⟨21,2,1,42,5397,40980⟩ = true := by
  apply verifies_of_floor_eq _ 278380
  · change floorPrice 20 5397 = 278380
    exact floor_20_5397
  · decide
#print axioms rowKernel30

theorem rowKernel31 : verifies ⟨21,2,2,41,4633,24164⟩ = true := by
  apply verifies_of_floor_eq _ 216788
  · change floorPrice 19 4633 = 216788
    exact floor_19_4633
  · decide
#print axioms rowKernel31

theorem rowKernel32 : verifies ⟨21,3,1,51,6554,66152⟩ = true := by
  apply verifies_of_floor_eq _ 324620
  · change floorPrice 20 6554 = 324620
    exact floor_20_6554
  · decide
#print axioms rowKernel32

theorem rowKernel33 : verifies ⟨21,3,2,51,5763,48447⟩ = true := by
  apply verifies_of_floor_eq _ 257468
  · change floorPrice 19 5763 = 257468
    exact floor_19_5763
  · decide
#print axioms rowKernel33

theorem rowKernel34 : verifies ⟨21,3,3,42,4137,33374⟩ = true := by
  apply verifies_of_floor_eq _ 172384
  · change floorPrice 18 4137 = 172384
    exact floor_18_4137
  · decide
#print axioms rowKernel34

theorem rowKernel35 : verifies ⟨22,1,1,39,5655,36335⟩ = true := by
  apply verifies_of_floor_eq _ 329475
  · change floorPrice 21 5655 = 329475
    exact floor_21_5655
  · decide
#print axioms rowKernel35

theorem rowKernel36 : verifies ⟨22,2,1,40,5800,63120⟩ = true := by
  apply verifies_of_floor_eq _ 336000
  · change floorPrice 21 5800 = 336000
    exact floor_21_5800
  · decide
#print axioms rowKernel36

theorem rowKernel37 : verifies ⟨22,2,2,40,5140,40820⟩ = true := by
  apply verifies_of_floor_eq _ 268100
  · change floorPrice 20 5140 = 268100
    exact floor_20_5140
  · decide
#print axioms rowKernel37

theorem rowKernel38 : verifies ⟨22,3,1,49,7105,95197⟩ = true := by
  apply verifies_of_floor_eq _ 394725
  · change floorPrice 21 7105 = 394725
    exact floor_21_7105
  · decide
#print axioms rowKernel38

theorem rowKernel39 : verifies ⟨22,3,2,51,6553,71258⟩ = true := by
  apply verifies_of_floor_eq _ 324590
  · change floorPrice 20 6553 = 324590
    exact floor_20_6553
  · decide
#print axioms rowKernel39

theorem rowKernel40 : verifies ⟨22,3,3,51,5763,53555⟩ = true := by
  apply verifies_of_floor_eq _ 257468
  · change floorPrice 19 5763 = 257468
    exact floor_19_5763
  · decide
#print axioms rowKernel40

theorem rowKernel41 : verifies ⟨23,1,1,38,6175,58428⟩ = true := by
  apply verifies_of_floor_eq _ 398750
  · change floorPrice 22 6175 = 398750
    exact floor_22_6175
  · decide
#print axioms rowKernel41

theorem rowKernel42 : verifies ⟨23,2,1,48,7800,91056⟩ = true := by
  apply verifies_of_floor_eq _ 480000
  · change floorPrice 22 7800 = 480000
    exact floor_22_7800
  · decide
#print axioms rowKernel42

theorem rowKernel43 : verifies ⟨23,2,2,38,5510,64076⟩ = true := by
  apply verifies_of_floor_eq _ 322950
  · change floorPrice 21 5510 = 322950
    exact floor_21_5510
  · decide
#print axioms rowKernel43

theorem rowKernel44 : verifies ⟨24,1,1,36,6516,85164⟩ = true := by
  apply verifies_of_floor_eq _ 466380
  · change floorPrice 23 6516 = 466380
    exact floor_23_6516
  · decide
#print axioms rowKernel44

theorem rowKernel45 : verifies ⟨24,2,1,47,8507,125921⟩ = true := by
  apply verifies_of_floor_eq _ 575885
  · change floorPrice 23 8507 = 575885
    exact floor_23_8507
  · decide
#print axioms rowKernel45

theorem rowKernel46 : verifies ⟨24,2,2,48,7800,94544⟩ = true := by
  apply verifies_of_floor_eq _ 480000
  · change floorPrice 22 7800 = 480000
    exact floor_22_7800
  · decide
#print axioms rowKernel46

theorem rowKernel47 : verifies ⟨25,1,1,35,7018,116518⟩ = true := by
  apply verifies_of_floor_eq _ 550680
  · change floorPrice 24 7018 = 550680
    exact floor_24_7018
  · decide
#print axioms rowKernel47

theorem rowKernel48 : verifies ⟨25,2,1,47,9424,168220⟩ = true := by
  apply verifies_of_floor_eq _ 695040
  · change floorPrice 24 9424 = 695040
    exact floor_24_9424
  · decide
#print axioms rowKernel48

theorem rowKernel49 : verifies ⟨25,2,2,47,8507,132336⟩ = true := by
  apply verifies_of_floor_eq _ 575885
  · change floorPrice 23 8507 = 575885
    exact floor_23_8507
  · decide
#print axioms rowKernel49

theorem rowKernel50 : verifies ⟨26,1,1,45,9945,161620⟩ = true := by
  apply verifies_of_floor_eq _ 807570
  · change floorPrice 25 9945 = 807570
    exact floor_25_9945
  · decide
#print axioms rowKernel50

theorem rowKernel51 : verifies ⟨26,2,1,46,10166,221760⟩ = true := by
  apply verifies_of_floor_eq _ 820800
  · change floorPrice 25 10166 = 820800
    exact floor_25_10166
  · decide
#print axioms rowKernel51

theorem rowKernel52 : verifies ⟨26,2,2,47,9424,178252⟩ = true := by
  apply verifies_of_floor_eq _ 695040
  · change floorPrice 24 9424 = 695040
    exact floor_24_9424
  · decide
#print axioms rowKernel52

theorem rowKernel53 : verifies ⟨27,1,1,45,10913,216885⟩ = true := by
  apply verifies_of_floor_eq _ 962136
  · change floorPrice 26 10913 = 962136
    exact floor_26_10913
  · decide
#print axioms rowKernel53

theorem rowKernel54 : verifies ⟨28,1,1,45,11925,281345⟩ = true := by
  apply verifies_of_floor_eq _ 1135500
  · change floorPrice 27 11925 = 1135500
    exact floor_27_11925
  · decide
#print axioms rowKernel54

theorem rowKernel55 : verifies ⟨29,1,1,45,12983,356635⟩ = true := by
  apply verifies_of_floor_eq _ 1329895
  · change floorPrice 28 12983 = 1329895
    exact floor_28_12983
  · decide
#print axioms rowKernel55

theorem rowKernel56 : verifies ⟨30,1,1,44,13772,447068⟩ = true := by
  apply verifies_of_floor_eq _ 1525640
  · change floorPrice 29 13772 = 1525640
    exact floor_29_13772
  · decide
#print axioms rowKernel56

theorem rowKernel57 : verifies ⟨31,1,1,43,14556,550941⟩ = true := by
  apply verifies_of_floor_eq _ 1739700
  · change floorPrice 30 14556 = 1739700
    exact floor_30_14556
  · decide
#print axioms rowKernel57

/-- Every one of the 57 original rows, not an independently redefined list. -/
theorem all_margins_kernel : rows.all verifies = true := by
  unfold rows
  simp only [List.all_cons, rowKernel01, rowKernel02, rowKernel03, rowKernel04, rowKernel05, rowKernel06, rowKernel07, rowKernel08, rowKernel09, rowKernel10, rowKernel11, rowKernel12, rowKernel13, rowKernel14, rowKernel15, rowKernel16, rowKernel17, rowKernel18, rowKernel19, rowKernel20, rowKernel21, rowKernel22, rowKernel23, rowKernel24, rowKernel25, rowKernel26, rowKernel27, rowKernel28, rowKernel29, rowKernel30, rowKernel31, rowKernel32, rowKernel33, rowKernel34, rowKernel35, rowKernel36, rowKernel37, rowKernel38, rowKernel39, rowKernel40, rowKernel41, rowKernel42, rowKernel43, rowKernel44, rowKernel45, rowKernel46, rowKernel47, rowKernel48, rowKernel49, rowKernel50, rowKernel51, rowKernel52, rowKernel53, rowKernel54, rowKernel55, rowKernel56, rowKernel57, List.all_nil, Bool.true_and]
#print axioms all_margins_kernel
/-- The actual numerical inequality attached to an original row. -/
theorem row_margin_of_verifies (r : Row) (hv : verifies r = true) :
    0 < r.margin ∧ (sides r).1 = (sides r).2 + r.margin := by
  cases hs : sides r with
  | mk l h =>
    simp only [verifies, hs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    exact hv

/-- Every archived row has its exact, strictly positive signed margin. -/
theorem all_margins_exact (r : Row) (hr : r ∈ rows) :
    0 < r.margin ∧ (sides r).1 = (sides r).2 + r.margin :=
  row_margin_of_verifies r (List.all_eq_true.mp all_margins_kernel r hr)

theorem all_margins_positive_gap (r : Row) (hr : r ∈ rows) :
    (sides r).2 < (sides r).1 := by
  obtain ⟨hp, he⟩ := all_margins_exact r hr
  omega

#print axioms all_margins_exact
#print axioms all_margins_positive_gap
end StahlPrices
