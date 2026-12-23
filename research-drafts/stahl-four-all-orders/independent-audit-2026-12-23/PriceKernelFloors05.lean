import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_26_10913 : floorPrice 26 10913 = 962136 := by
  rw [floorPrice_split 26 10913 (by decide)]
  change List.foldl min (100*c4 26) [branchPrice 25 25 1 (({} : Profile).add 1) 10913 (100*c4 26), branchPrice 25 24 2 (({} : Profile).add 2) 10913 (100*c4 26), branchPrice 25 23 3 (({} : Profile).add 3) 10913 (100*c4 26), branchPrice 25 22 4 (({} : Profile).add 4) 10913 (100*c4 26), branchPrice 25 21 5 (({} : Profile).add 5) 10913 (100*c4 26), branchPrice 25 20 6 (({} : Profile).add 6) 10913 (100*c4 26), branchPrice 25 19 7 (({} : Profile).add 7) 10913 (100*c4 26), branchPrice 25 18 8 (({} : Profile).add 8) 10913 (100*c4 26), branchPrice 25 17 9 (({} : Profile).add 9) 10913 (100*c4 26), branchPrice 25 16 10 (({} : Profile).add 10) 10913 (100*c4 26), branchPrice 25 15 11 (({} : Profile).add 11) 10913 (100*c4 26), branchPrice 25 14 12 (({} : Profile).add 12) 10913 (100*c4 26), branchPrice 25 13 13 (({} : Profile).add 13) 10913 (100*c4 26), branchPrice 25 12 14 (({} : Profile).add 14) 10913 (100*c4 26), branchPrice 25 11 15 (({} : Profile).add 15) 10913 (100*c4 26), branchPrice 25 10 16 (({} : Profile).add 16) 10913 (100*c4 26), branchPrice 25 9 17 (({} : Profile).add 17) 10913 (100*c4 26), branchPrice 25 8 18 (({} : Profile).add 18) 10913 (100*c4 26), branchPrice 25 7 19 (({} : Profile).add 19) 10913 (100*c4 26), branchPrice 25 6 20 (({} : Profile).add 20) 10913 (100*c4 26), branchPrice 25 5 21 (({} : Profile).add 21) 10913 (100*c4 26), branchPrice 25 4 22 (({} : Profile).add 22) 10913 (100*c4 26), branchPrice 25 3 23 (({} : Profile).add 23) 10913 (100*c4 26), branchPrice 25 2 24 (({} : Profile).add 24) 10913 (100*c4 26), branchPrice 25 1 25 (({} : Profile).add 25) 10913 (100*c4 26), branchPrice 25 0 26 (({} : Profile).add 26) 10913 (100*c4 26)] = 962136
  have b1 : branchPrice 25 25 1 (({} : Profile).add 1) 10913 (100*c4 26) = 1495000 := by decide
  have b2 : branchPrice 25 24 2 (({} : Profile).add 2) 10913 (100*c4 26) = 1285869 := by decide
  have b3 : branchPrice 25 23 3 (({} : Profile).add 3) 10913 (100*c4 26) = 1142225 := by decide
  have b4 : branchPrice 25 22 4 (({} : Profile).add 4) 10913 (100*c4 26) = 1043781 := by decide
  have b5 : branchPrice 25 21 5 (({} : Profile).add 5) 10913 (100*c4 26) = 983150 := by decide
  have b6 : branchPrice 25 20 6 (({} : Profile).add 6) 10913 (100*c4 26) = 962715 := by decide
  have b7 : branchPrice 25 19 7 (({} : Profile).add 7) 10913 (100*c4 26) = 962136 := by decide
  have b8 : branchPrice 25 18 8 (({} : Profile).add 8) 10913 (100*c4 26) = 969449 := by decide
  have b9 : branchPrice 25 17 9 (({} : Profile).add 9) 10913 (100*c4 26) = 991388 := by decide
  have b10 : branchPrice 25 16 10 (({} : Profile).add 10) 10913 (100*c4 26) = 1023040 := by decide
  have b11 : branchPrice 25 15 11 (({} : Profile).add 11) 10913 (100*c4 26) = 1065105 := by decide
  have b12 : branchPrice 25 14 12 (({} : Profile).add 12) 10913 (100*c4 26) = 1123996 := by decide
  have b13 : branchPrice 25 13 13 (({} : Profile).add 13) 10913 (100*c4 26) = 1195300 := by decide
  have b14 : branchPrice 25 12 14 (({} : Profile).add 14) 10913 (100*c4 26) = 1279117 := by decide
  have b15 : branchPrice 25 11 15 (({} : Profile).add 15) 10913 (100*c4 26) = 1381560 := by decide
  have b16 : branchPrice 25 10 16 (({} : Profile).add 16) 10913 (100*c4 26) = 1495000 := by decide
  have b17 : branchPrice 25 9 17 (({} : Profile).add 17) 10913 (100*c4 26) = 1495000 := by decide
  have b18 : branchPrice 25 8 18 (({} : Profile).add 18) 10913 (100*c4 26) = 1495000 := by decide
  have b19 : branchPrice 25 7 19 (({} : Profile).add 19) 10913 (100*c4 26) = 1495000 := by decide
  have b20 : branchPrice 25 6 20 (({} : Profile).add 20) 10913 (100*c4 26) = 1495000 := by decide
  have b21 : branchPrice 25 5 21 (({} : Profile).add 21) 10913 (100*c4 26) = 1495000 := by decide
  have b22 : branchPrice 25 4 22 (({} : Profile).add 22) 10913 (100*c4 26) = 1495000 := by decide
  have b23 : branchPrice 25 3 23 (({} : Profile).add 23) 10913 (100*c4 26) = 1495000 := by decide
  have b24 : branchPrice 25 2 24 (({} : Profile).add 24) 10913 (100*c4 26) = 1495000 := by decide
  have b25 : branchPrice 25 1 25 (({} : Profile).add 25) 10913 (100*c4 26) = 1495000 := by decide
  have b26 : branchPrice 25 0 26 (({} : Profile).add 26) 10913 (100*c4 26) = 1495000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26]
  decide

#print axioms floor_26_10913

theorem floor_22_7800 : floorPrice 22 7800 = 480000 := by
  rw [floorPrice_split 22 7800 (by decide)]
  change List.foldl min (100*c4 22) [branchPrice 21 21 1 (({} : Profile).add 1) 7800 (100*c4 22), branchPrice 21 20 2 (({} : Profile).add 2) 7800 (100*c4 22), branchPrice 21 19 3 (({} : Profile).add 3) 7800 (100*c4 22), branchPrice 21 18 4 (({} : Profile).add 4) 7800 (100*c4 22), branchPrice 21 17 5 (({} : Profile).add 5) 7800 (100*c4 22), branchPrice 21 16 6 (({} : Profile).add 6) 7800 (100*c4 22), branchPrice 21 15 7 (({} : Profile).add 7) 7800 (100*c4 22), branchPrice 21 14 8 (({} : Profile).add 8) 7800 (100*c4 22), branchPrice 21 13 9 (({} : Profile).add 9) 7800 (100*c4 22), branchPrice 21 12 10 (({} : Profile).add 10) 7800 (100*c4 22), branchPrice 21 11 11 (({} : Profile).add 11) 7800 (100*c4 22), branchPrice 21 10 12 (({} : Profile).add 12) 7800 (100*c4 22), branchPrice 21 9 13 (({} : Profile).add 13) 7800 (100*c4 22), branchPrice 21 8 14 (({} : Profile).add 14) 7800 (100*c4 22), branchPrice 21 7 15 (({} : Profile).add 15) 7800 (100*c4 22), branchPrice 21 6 16 (({} : Profile).add 16) 7800 (100*c4 22), branchPrice 21 5 17 (({} : Profile).add 17) 7800 (100*c4 22), branchPrice 21 4 18 (({} : Profile).add 18) 7800 (100*c4 22), branchPrice 21 3 19 (({} : Profile).add 19) 7800 (100*c4 22), branchPrice 21 2 20 (({} : Profile).add 20) 7800 (100*c4 22), branchPrice 21 1 21 (({} : Profile).add 21) 7800 (100*c4 22), branchPrice 21 0 22 (({} : Profile).add 22) 7800 (100*c4 22)] = 480000
  have b1 : branchPrice 21 21 1 (({} : Profile).add 1) 7800 (100*c4 22) = 731500 := by decide
  have b2 : branchPrice 21 20 2 (({} : Profile).add 2) 7800 (100*c4 22) = 613800 := by decide
  have b3 : branchPrice 21 19 3 (({} : Profile).add 3) 7800 (100*c4 22) = 541800 := by decide
  have b4 : branchPrice 21 18 4 (({} : Profile).add 4) 7800 (100*c4 22) = 497800 := by decide
  have b5 : branchPrice 21 17 5 (({} : Profile).add 5) 7800 (100*c4 22) = 480400 := by decide
  have b6 : branchPrice 21 16 6 (({} : Profile).add 6) 7800 (100*c4 22) = 480000 := by decide
  have b7 : branchPrice 21 15 7 (({} : Profile).add 7) 7800 (100*c4 22) = 485300 := by decide
  have b8 : branchPrice 21 14 8 (({} : Profile).add 8) 7800 (100*c4 22) = 501200 := by decide
  have b9 : branchPrice 21 13 9 (({} : Profile).add 9) 7800 (100*c4 22) = 524400 := by decide
  have b10 : branchPrice 21 12 10 (({} : Profile).add 10) 7800 (100*c4 22) = 555400 := by decide
  have b11 : branchPrice 21 11 11 (({} : Profile).add 11) 7800 (100*c4 22) = 598800 := by decide
  have b12 : branchPrice 21 10 12 (({} : Profile).add 12) 7800 (100*c4 22) = 651600 := by decide
  have b13 : branchPrice 21 9 13 (({} : Profile).add 13) 7800 (100*c4 22) = 713700 := by decide
  have b14 : branchPrice 21 8 14 (({} : Profile).add 14) 7800 (100*c4 22) = 731500 := by decide
  have b15 : branchPrice 21 7 15 (({} : Profile).add 15) 7800 (100*c4 22) = 731500 := by decide
  have b16 : branchPrice 21 6 16 (({} : Profile).add 16) 7800 (100*c4 22) = 731500 := by decide
  have b17 : branchPrice 21 5 17 (({} : Profile).add 17) 7800 (100*c4 22) = 731500 := by decide
  have b18 : branchPrice 21 4 18 (({} : Profile).add 18) 7800 (100*c4 22) = 731500 := by decide
  have b19 : branchPrice 21 3 19 (({} : Profile).add 19) 7800 (100*c4 22) = 731500 := by decide
  have b20 : branchPrice 21 2 20 (({} : Profile).add 20) 7800 (100*c4 22) = 731500 := by decide
  have b21 : branchPrice 21 1 21 (({} : Profile).add 21) 7800 (100*c4 22) = 731500 := by decide
  have b22 : branchPrice 21 0 22 (({} : Profile).add 22) 7800 (100*c4 22) = 731500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22]
  decide

#print axioms floor_22_7800

theorem floor_21_5655 : floorPrice 21 5655 = 329475 := by
  rw [floorPrice_split 21 5655 (by decide)]
  change List.foldl min (100*c4 21) [branchPrice 20 20 1 (({} : Profile).add 1) 5655 (100*c4 21), branchPrice 20 19 2 (({} : Profile).add 2) 5655 (100*c4 21), branchPrice 20 18 3 (({} : Profile).add 3) 5655 (100*c4 21), branchPrice 20 17 4 (({} : Profile).add 4) 5655 (100*c4 21), branchPrice 20 16 5 (({} : Profile).add 5) 5655 (100*c4 21), branchPrice 20 15 6 (({} : Profile).add 6) 5655 (100*c4 21), branchPrice 20 14 7 (({} : Profile).add 7) 5655 (100*c4 21), branchPrice 20 13 8 (({} : Profile).add 8) 5655 (100*c4 21), branchPrice 20 12 9 (({} : Profile).add 9) 5655 (100*c4 21), branchPrice 20 11 10 (({} : Profile).add 10) 5655 (100*c4 21), branchPrice 20 10 11 (({} : Profile).add 11) 5655 (100*c4 21), branchPrice 20 9 12 (({} : Profile).add 12) 5655 (100*c4 21), branchPrice 20 8 13 (({} : Profile).add 13) 5655 (100*c4 21), branchPrice 20 7 14 (({} : Profile).add 14) 5655 (100*c4 21), branchPrice 20 6 15 (({} : Profile).add 15) 5655 (100*c4 21), branchPrice 20 5 16 (({} : Profile).add 16) 5655 (100*c4 21), branchPrice 20 4 17 (({} : Profile).add 17) 5655 (100*c4 21), branchPrice 20 3 18 (({} : Profile).add 18) 5655 (100*c4 21), branchPrice 20 2 19 (({} : Profile).add 19) 5655 (100*c4 21), branchPrice 20 1 20 (({} : Profile).add 20) 5655 (100*c4 21), branchPrice 20 0 21 (({} : Profile).add 21) 5655 (100*c4 21)] = 329475
  have b1 : branchPrice 20 20 1 (({} : Profile).add 1) 5655 (100*c4 21) = 598500 := by decide
  have b2 : branchPrice 20 19 2 (({} : Profile).add 2) 5655 (100*c4 21) = 488550 := by decide
  have b3 : branchPrice 20 18 3 (({} : Profile).add 3) 5655 (100*c4 21) = 402255 := by decide
  have b4 : branchPrice 20 17 4 (({} : Profile).add 4) 5655 (100*c4 21) = 361650 := by decide
  have b5 : branchPrice 20 16 5 (({} : Profile).add 5) 5655 (100*c4 21) = 338700 := by decide
  have b6 : branchPrice 20 15 6 (({} : Profile).add 6) 5655 (100*c4 21) = 329475 := by decide
  have b7 : branchPrice 20 14 7 (({} : Profile).add 7) 5655 (100*c4 21) = 335785 := by decide
  have b8 : branchPrice 20 13 8 (({} : Profile).add 8) 5655 (100*c4 21) = 346750 := by decide
  have b9 : branchPrice 20 12 9 (({} : Profile).add 9) 5655 (100*c4 21) = 362970 := by decide
  have b10 : branchPrice 20 11 10 (({} : Profile).add 10) 5655 (100*c4 21) = 387300 := by decide
  have b11 : branchPrice 20 10 11 (({} : Profile).add 11) 5655 (100*c4 21) = 418485 := by decide
  have b12 : branchPrice 20 9 12 (({} : Profile).add 12) 5655 (100*c4 21) = 456525 := by decide
  have b13 : branchPrice 20 8 13 (({} : Profile).add 13) 5655 (100*c4 21) = 504075 := by decide
  have b14 : branchPrice 20 7 14 (({} : Profile).add 14) 5655 (100*c4 21) = 559680 := by decide
  have b15 : branchPrice 20 6 15 (({} : Profile).add 15) 5655 (100*c4 21) = 598500 := by decide
  have b16 : branchPrice 20 5 16 (({} : Profile).add 16) 5655 (100*c4 21) = 598500 := by decide
  have b17 : branchPrice 20 4 17 (({} : Profile).add 17) 5655 (100*c4 21) = 598500 := by decide
  have b18 : branchPrice 20 3 18 (({} : Profile).add 18) 5655 (100*c4 21) = 598500 := by decide
  have b19 : branchPrice 20 2 19 (({} : Profile).add 19) 5655 (100*c4 21) = 598500 := by decide
  have b20 : branchPrice 20 1 20 (({} : Profile).add 20) 5655 (100*c4 21) = 598500 := by decide
  have b21 : branchPrice 20 0 21 (({} : Profile).add 21) 5655 (100*c4 21) = 598500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]
  decide

#print axioms floor_21_5655

theorem floor_19_4972 : floorPrice 19 4972 = 228992 := by
  rw [floorPrice_split 19 4972 (by decide)]
  change List.foldl min (100*c4 19) [branchPrice 18 18 1 (({} : Profile).add 1) 4972 (100*c4 19), branchPrice 18 17 2 (({} : Profile).add 2) 4972 (100*c4 19), branchPrice 18 16 3 (({} : Profile).add 3) 4972 (100*c4 19), branchPrice 18 15 4 (({} : Profile).add 4) 4972 (100*c4 19), branchPrice 18 14 5 (({} : Profile).add 5) 4972 (100*c4 19), branchPrice 18 13 6 (({} : Profile).add 6) 4972 (100*c4 19), branchPrice 18 12 7 (({} : Profile).add 7) 4972 (100*c4 19), branchPrice 18 11 8 (({} : Profile).add 8) 4972 (100*c4 19), branchPrice 18 10 9 (({} : Profile).add 9) 4972 (100*c4 19), branchPrice 18 9 10 (({} : Profile).add 10) 4972 (100*c4 19), branchPrice 18 8 11 (({} : Profile).add 11) 4972 (100*c4 19), branchPrice 18 7 12 (({} : Profile).add 12) 4972 (100*c4 19), branchPrice 18 6 13 (({} : Profile).add 13) 4972 (100*c4 19), branchPrice 18 5 14 (({} : Profile).add 14) 4972 (100*c4 19), branchPrice 18 4 15 (({} : Profile).add 15) 4972 (100*c4 19), branchPrice 18 3 16 (({} : Profile).add 16) 4972 (100*c4 19), branchPrice 18 2 17 (({} : Profile).add 17) 4972 (100*c4 19), branchPrice 18 1 18 (({} : Profile).add 18) 4972 (100*c4 19), branchPrice 18 0 19 (({} : Profile).add 19) 4972 (100*c4 19)] = 228992
  have b1 : branchPrice 18 18 1 (({} : Profile).add 1) 4972 (100*c4 19) = 387600 := by decide
  have b2 : branchPrice 18 17 2 (({} : Profile).add 2) 4972 (100*c4 19) = 313548 := by decide
  have b3 : branchPrice 18 16 3 (({} : Profile).add 3) 4972 (100*c4 19) = 264996 := by decide
  have b4 : branchPrice 18 15 4 (({} : Profile).add 4) 4972 (100*c4 19) = 236644 := by decide
  have b5 : branchPrice 18 14 5 (({} : Profile).add 5) 4972 (100*c4 19) = 228992 := by decide
  have b6 : branchPrice 18 13 6 (({} : Profile).add 6) 4972 (100*c4 19) = 231964 := by decide
  have b7 : branchPrice 18 12 7 (({} : Profile).add 7) 4972 (100*c4 19) = 238708 := by decide
  have b8 : branchPrice 18 11 8 (({} : Profile).add 8) 4972 (100*c4 19) = 252196 := by decide
  have b9 : branchPrice 18 10 9 (({} : Profile).add 9) 4972 (100*c4 19) = 271056 := by decide
  have b10 : branchPrice 18 9 10 (({} : Profile).add 10) 4972 (100*c4 19) = 295488 := by decide
  have b11 : branchPrice 18 8 11 (({} : Profile).add 11) 4972 (100*c4 19) = 328064 := by decide
  have b12 : branchPrice 18 7 12 (({} : Profile).add 12) 4972 (100*c4 19) = 367412 := by decide
  have b13 : branchPrice 18 6 13 (({} : Profile).add 13) 4972 (100*c4 19) = 387600 := by decide
  have b14 : branchPrice 18 5 14 (({} : Profile).add 14) 4972 (100*c4 19) = 387600 := by decide
  have b15 : branchPrice 18 4 15 (({} : Profile).add 15) 4972 (100*c4 19) = 387600 := by decide
  have b16 : branchPrice 18 3 16 (({} : Profile).add 16) 4972 (100*c4 19) = 387600 := by decide
  have b17 : branchPrice 18 2 17 (({} : Profile).add 17) 4972 (100*c4 19) = 387600 := by decide
  have b18 : branchPrice 18 1 18 (({} : Profile).add 18) 4972 (100*c4 19) = 387600 := by decide
  have b19 : branchPrice 18 0 19 (({} : Profile).add 19) 4972 (100*c4 19) = 387600 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19]
  decide

#print axioms floor_19_4972

theorem floor_17_3910 : floorPrice 17 3910 = 141480 := by
  rw [floorPrice_split 17 3910 (by decide)]
  change List.foldl min (100*c4 17) [branchPrice 16 16 1 (({} : Profile).add 1) 3910 (100*c4 17), branchPrice 16 15 2 (({} : Profile).add 2) 3910 (100*c4 17), branchPrice 16 14 3 (({} : Profile).add 3) 3910 (100*c4 17), branchPrice 16 13 4 (({} : Profile).add 4) 3910 (100*c4 17), branchPrice 16 12 5 (({} : Profile).add 5) 3910 (100*c4 17), branchPrice 16 11 6 (({} : Profile).add 6) 3910 (100*c4 17), branchPrice 16 10 7 (({} : Profile).add 7) 3910 (100*c4 17), branchPrice 16 9 8 (({} : Profile).add 8) 3910 (100*c4 17), branchPrice 16 8 9 (({} : Profile).add 9) 3910 (100*c4 17), branchPrice 16 7 10 (({} : Profile).add 10) 3910 (100*c4 17), branchPrice 16 6 11 (({} : Profile).add 11) 3910 (100*c4 17), branchPrice 16 5 12 (({} : Profile).add 12) 3910 (100*c4 17), branchPrice 16 4 13 (({} : Profile).add 13) 3910 (100*c4 17), branchPrice 16 3 14 (({} : Profile).add 14) 3910 (100*c4 17), branchPrice 16 2 15 (({} : Profile).add 15) 3910 (100*c4 17), branchPrice 16 1 16 (({} : Profile).add 16) 3910 (100*c4 17), branchPrice 16 0 17 (({} : Profile).add 17) 3910 (100*c4 17)] = 141480
  have b1 : branchPrice 16 16 1 (({} : Profile).add 1) 3910 (100*c4 17) = 238000 := by decide
  have b2 : branchPrice 16 15 2 (({} : Profile).add 2) 3910 (100*c4 17) = 188080 := by decide
  have b3 : branchPrice 16 14 3 (({} : Profile).add 3) 3910 (100*c4 17) = 157060 := by decide
  have b4 : branchPrice 16 13 4 (({} : Profile).add 4) 3910 (100*c4 17) = 145040 := by decide
  have b5 : branchPrice 16 12 5 (({} : Profile).add 5) 3910 (100*c4 17) = 141480 := by decide
  have b6 : branchPrice 16 11 6 (({} : Profile).add 6) 3910 (100*c4 17) = 146100 := by decide
  have b7 : branchPrice 16 10 7 (({} : Profile).add 7) 3910 (100*c4 17) = 154230 := by decide
  have b8 : branchPrice 16 9 8 (({} : Profile).add 8) 3910 (100*c4 17) = 166270 := by decide
  have b9 : branchPrice 16 8 9 (({} : Profile).add 9) 3910 (100*c4 17) = 184330 := by decide
  have b10 : branchPrice 16 7 10 (({} : Profile).add 10) 3910 (100*c4 17) = 207500 := by decide
  have b11 : branchPrice 16 6 11 (({} : Profile).add 11) 3910 (100*c4 17) = 235580 := by decide
  have b12 : branchPrice 16 5 12 (({} : Profile).add 12) 3910 (100*c4 17) = 238000 := by decide
  have b13 : branchPrice 16 4 13 (({} : Profile).add 13) 3910 (100*c4 17) = 238000 := by decide
  have b14 : branchPrice 16 3 14 (({} : Profile).add 14) 3910 (100*c4 17) = 238000 := by decide
  have b15 : branchPrice 16 2 15 (({} : Profile).add 15) 3910 (100*c4 17) = 238000 := by decide
  have b16 : branchPrice 16 1 16 (({} : Profile).add 16) 3910 (100*c4 17) = 238000 := by decide
  have b17 : branchPrice 16 0 17 (({} : Profile).add 17) 3910 (100*c4 17) = 238000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17]
  decide

#print axioms floor_17_3910

theorem floor_15_3172 : floorPrice 15 3172 = 85812 := by decide
#print axioms floor_15_3172

theorem floor_13_2706 : floorPrice 13 2706 = 51366 := by decide
#print axioms floor_13_2706
end StahlPrices
