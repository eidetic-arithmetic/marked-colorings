import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_27_11925 : floorPrice 27 11925 = 1135500 := by
  rw [floorPrice_split 27 11925 (by decide)]
  change List.foldl min (100*c4 27) [branchPrice 26 26 1 (({} : Profile).add 1) 11925 (100*c4 27), branchPrice 26 25 2 (({} : Profile).add 2) 11925 (100*c4 27), branchPrice 26 24 3 (({} : Profile).add 3) 11925 (100*c4 27), branchPrice 26 23 4 (({} : Profile).add 4) 11925 (100*c4 27), branchPrice 26 22 5 (({} : Profile).add 5) 11925 (100*c4 27), branchPrice 26 21 6 (({} : Profile).add 6) 11925 (100*c4 27), branchPrice 26 20 7 (({} : Profile).add 7) 11925 (100*c4 27), branchPrice 26 19 8 (({} : Profile).add 8) 11925 (100*c4 27), branchPrice 26 18 9 (({} : Profile).add 9) 11925 (100*c4 27), branchPrice 26 17 10 (({} : Profile).add 10) 11925 (100*c4 27), branchPrice 26 16 11 (({} : Profile).add 11) 11925 (100*c4 27), branchPrice 26 15 12 (({} : Profile).add 12) 11925 (100*c4 27), branchPrice 26 14 13 (({} : Profile).add 13) 11925 (100*c4 27), branchPrice 26 13 14 (({} : Profile).add 14) 11925 (100*c4 27), branchPrice 26 12 15 (({} : Profile).add 15) 11925 (100*c4 27), branchPrice 26 11 16 (({} : Profile).add 16) 11925 (100*c4 27), branchPrice 26 10 17 (({} : Profile).add 17) 11925 (100*c4 27), branchPrice 26 9 18 (({} : Profile).add 18) 11925 (100*c4 27), branchPrice 26 8 19 (({} : Profile).add 19) 11925 (100*c4 27), branchPrice 26 7 20 (({} : Profile).add 20) 11925 (100*c4 27), branchPrice 26 6 21 (({} : Profile).add 21) 11925 (100*c4 27), branchPrice 26 5 22 (({} : Profile).add 22) 11925 (100*c4 27), branchPrice 26 4 23 (({} : Profile).add 23) 11925 (100*c4 27), branchPrice 26 3 24 (({} : Profile).add 24) 11925 (100*c4 27), branchPrice 26 2 25 (({} : Profile).add 25) 11925 (100*c4 27), branchPrice 26 1 26 (({} : Profile).add 26) 11925 (100*c4 27), branchPrice 26 0 27 (({} : Profile).add 27) 11925 (100*c4 27)] = 1135500
  have b1 : branchPrice 26 26 1 (({} : Profile).add 1) 11925 (100*c4 27) = 1755000 := by decide
  have b2 : branchPrice 26 25 2 (({} : Profile).add 2) 11925 (100*c4 27) = 1527825 := by decide
  have b3 : branchPrice 26 24 3 (({} : Profile).add 3) 11925 (100*c4 27) = 1342575 := by decide
  have b4 : branchPrice 26 23 4 (({} : Profile).add 4) 11925 (100*c4 27) = 1233075 := by decide
  have b5 : branchPrice 26 22 5 (({} : Profile).add 5) 11925 (100*c4 27) = 1170675 := by decide
  have b6 : branchPrice 26 21 6 (({} : Profile).add 6) 11925 (100*c4 27) = 1135500 := by decide
  have b7 : branchPrice 26 20 7 (({} : Profile).add 7) 11925 (100*c4 27) = 1135950 := by decide
  have b8 : branchPrice 26 19 8 (({} : Profile).add 8) 11925 (100*c4 27) = 1143675 := by decide
  have b9 : branchPrice 26 18 9 (({} : Profile).add 9) 11925 (100*c4 27) = 1160325 := by decide
  have b10 : branchPrice 26 17 10 (({} : Profile).add 10) 11925 (100*c4 27) = 1193625 := by decide
  have b11 : branchPrice 26 16 11 (({} : Profile).add 11) 11925 (100*c4 27) = 1238250 := by decide
  have b12 : branchPrice 26 15 12 (({} : Profile).add 12) 11925 (100*c4 27) = 1294800 := by decide
  have b13 : branchPrice 26 14 13 (({} : Profile).add 13) 11925 (100*c4 27) = 1370200 := by decide
  have b14 : branchPrice 26 13 14 (({} : Profile).add 14) 11925 (100*c4 27) = 1459525 := by decide
  have b15 : branchPrice 26 12 15 (({} : Profile).add 15) 11925 (100*c4 27) = 1562775 := by decide
  have b16 : branchPrice 26 11 16 (({} : Profile).add 16) 11925 (100*c4 27) = 1685250 := by decide
  have b17 : branchPrice 26 10 17 (({} : Profile).add 17) 11925 (100*c4 27) = 1755000 := by decide
  have b18 : branchPrice 26 9 18 (({} : Profile).add 18) 11925 (100*c4 27) = 1755000 := by decide
  have b19 : branchPrice 26 8 19 (({} : Profile).add 19) 11925 (100*c4 27) = 1755000 := by decide
  have b20 : branchPrice 26 7 20 (({} : Profile).add 20) 11925 (100*c4 27) = 1755000 := by decide
  have b21 : branchPrice 26 6 21 (({} : Profile).add 21) 11925 (100*c4 27) = 1755000 := by decide
  have b22 : branchPrice 26 5 22 (({} : Profile).add 22) 11925 (100*c4 27) = 1755000 := by decide
  have b23 : branchPrice 26 4 23 (({} : Profile).add 23) 11925 (100*c4 27) = 1755000 := by decide
  have b24 : branchPrice 26 3 24 (({} : Profile).add 24) 11925 (100*c4 27) = 1755000 := by decide
  have b25 : branchPrice 26 2 25 (({} : Profile).add 25) 11925 (100*c4 27) = 1755000 := by decide
  have b26 : branchPrice 26 1 26 (({} : Profile).add 26) 11925 (100*c4 27) = 1755000 := by decide
  have b27 : branchPrice 26 0 27 (({} : Profile).add 27) 11925 (100*c4 27) = 1755000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27]
  decide

#print axioms floor_27_11925

theorem floor_22_6175 : floorPrice 22 6175 = 398750 := by
  rw [floorPrice_split 22 6175 (by decide)]
  change List.foldl min (100*c4 22) [branchPrice 21 21 1 (({} : Profile).add 1) 6175 (100*c4 22), branchPrice 21 20 2 (({} : Profile).add 2) 6175 (100*c4 22), branchPrice 21 19 3 (({} : Profile).add 3) 6175 (100*c4 22), branchPrice 21 18 4 (({} : Profile).add 4) 6175 (100*c4 22), branchPrice 21 17 5 (({} : Profile).add 5) 6175 (100*c4 22), branchPrice 21 16 6 (({} : Profile).add 6) 6175 (100*c4 22), branchPrice 21 15 7 (({} : Profile).add 7) 6175 (100*c4 22), branchPrice 21 14 8 (({} : Profile).add 8) 6175 (100*c4 22), branchPrice 21 13 9 (({} : Profile).add 9) 6175 (100*c4 22), branchPrice 21 12 10 (({} : Profile).add 10) 6175 (100*c4 22), branchPrice 21 11 11 (({} : Profile).add 11) 6175 (100*c4 22), branchPrice 21 10 12 (({} : Profile).add 12) 6175 (100*c4 22), branchPrice 21 9 13 (({} : Profile).add 13) 6175 (100*c4 22), branchPrice 21 8 14 (({} : Profile).add 14) 6175 (100*c4 22), branchPrice 21 7 15 (({} : Profile).add 15) 6175 (100*c4 22), branchPrice 21 6 16 (({} : Profile).add 16) 6175 (100*c4 22), branchPrice 21 5 17 (({} : Profile).add 17) 6175 (100*c4 22), branchPrice 21 4 18 (({} : Profile).add 18) 6175 (100*c4 22), branchPrice 21 3 19 (({} : Profile).add 19) 6175 (100*c4 22), branchPrice 21 2 20 (({} : Profile).add 20) 6175 (100*c4 22), branchPrice 21 1 21 (({} : Profile).add 21) 6175 (100*c4 22), branchPrice 21 0 22 (({} : Profile).add 22) 6175 (100*c4 22)] = 398750
  have b1 : branchPrice 21 21 1 (({} : Profile).add 1) 6175 (100*c4 22) = 731500 := by decide
  have b2 : branchPrice 21 20 2 (({} : Profile).add 2) 6175 (100*c4 22) = 595925 := by decide
  have b3 : branchPrice 21 19 3 (({} : Profile).add 3) 6175 (100*c4 22) = 507675 := by decide
  have b4 : branchPrice 21 18 4 (({} : Profile).add 4) 6175 (100*c4 22) = 447425 := by decide
  have b5 : branchPrice 21 17 5 (({} : Profile).add 5) 6175 (100*c4 22) = 415675 := by decide
  have b6 : branchPrice 21 16 6 (({} : Profile).add 6) 6175 (100*c4 22) = 398750 := by decide
  have b7 : branchPrice 21 15 7 (({} : Profile).add 7) 6175 (100*c4 22) = 402425 := by decide
  have b8 : branchPrice 21 14 8 (({} : Profile).add 8) 6175 (100*c4 22) = 413450 := by decide
  have b9 : branchPrice 21 13 9 (({} : Profile).add 9) 6175 (100*c4 22) = 430150 := by decide
  have b10 : branchPrice 21 12 10 (({} : Profile).add 10) 6175 (100*c4 22) = 453025 := by decide
  have b11 : branchPrice 21 11 11 (({} : Profile).add 11) 6175 (100*c4 22) = 485050 := by decide
  have b12 : branchPrice 21 10 12 (({} : Profile).add 12) 6175 (100*c4 22) = 524850 := by decide
  have b13 : branchPrice 21 9 13 (({} : Profile).add 13) 6175 (100*c4 22) = 572325 := by decide
  have b14 : branchPrice 21 8 14 (({} : Profile).add 14) 6175 (100*c4 22) = 630350 := by decide
  have b15 : branchPrice 21 7 15 (({} : Profile).add 15) 6175 (100*c4 22) = 697250 := by decide
  have b16 : branchPrice 21 6 16 (({} : Profile).add 16) 6175 (100*c4 22) = 731500 := by decide
  have b17 : branchPrice 21 5 17 (({} : Profile).add 17) 6175 (100*c4 22) = 731500 := by decide
  have b18 : branchPrice 21 4 18 (({} : Profile).add 18) 6175 (100*c4 22) = 731500 := by decide
  have b19 : branchPrice 21 3 19 (({} : Profile).add 19) 6175 (100*c4 22) = 731500 := by decide
  have b20 : branchPrice 21 2 20 (({} : Profile).add 20) 6175 (100*c4 22) = 731500 := by decide
  have b21 : branchPrice 21 1 21 (({} : Profile).add 21) 6175 (100*c4 22) = 731500 := by decide
  have b22 : branchPrice 21 0 22 (({} : Profile).add 22) 6175 (100*c4 22) = 731500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22]
  decide

#print axioms floor_22_6175

theorem floor_19_5763 : floorPrice 19 5763 = 257468 := by
  rw [floorPrice_split 19 5763 (by decide)]
  change List.foldl min (100*c4 19) [branchPrice 18 18 1 (({} : Profile).add 1) 5763 (100*c4 19), branchPrice 18 17 2 (({} : Profile).add 2) 5763 (100*c4 19), branchPrice 18 16 3 (({} : Profile).add 3) 5763 (100*c4 19), branchPrice 18 15 4 (({} : Profile).add 4) 5763 (100*c4 19), branchPrice 18 14 5 (({} : Profile).add 5) 5763 (100*c4 19), branchPrice 18 13 6 (({} : Profile).add 6) 5763 (100*c4 19), branchPrice 18 12 7 (({} : Profile).add 7) 5763 (100*c4 19), branchPrice 18 11 8 (({} : Profile).add 8) 5763 (100*c4 19), branchPrice 18 10 9 (({} : Profile).add 9) 5763 (100*c4 19), branchPrice 18 9 10 (({} : Profile).add 10) 5763 (100*c4 19), branchPrice 18 8 11 (({} : Profile).add 11) 5763 (100*c4 19), branchPrice 18 7 12 (({} : Profile).add 12) 5763 (100*c4 19), branchPrice 18 6 13 (({} : Profile).add 13) 5763 (100*c4 19), branchPrice 18 5 14 (({} : Profile).add 14) 5763 (100*c4 19), branchPrice 18 4 15 (({} : Profile).add 15) 5763 (100*c4 19), branchPrice 18 3 16 (({} : Profile).add 16) 5763 (100*c4 19), branchPrice 18 2 17 (({} : Profile).add 17) 5763 (100*c4 19), branchPrice 18 1 18 (({} : Profile).add 18) 5763 (100*c4 19), branchPrice 18 0 19 (({} : Profile).add 19) 5763 (100*c4 19)] = 257468
  have b1 : branchPrice 18 18 1 (({} : Profile).add 1) 5763 (100*c4 19) = 387600 := by decide
  have b2 : branchPrice 18 17 2 (({} : Profile).add 2) 5763 (100*c4 19) = 320667 := by decide
  have b3 : branchPrice 18 16 3 (({} : Profile).add 3) 5763 (100*c4 19) = 279234 := by decide
  have b4 : branchPrice 18 15 4 (({} : Profile).add 4) 5763 (100*c4 19) = 258001 := by decide
  have b5 : branchPrice 18 14 5 (({} : Profile).add 5) 5763 (100*c4 19) = 257468 := by decide
  have b6 : branchPrice 18 13 6 (({} : Profile).add 6) 5763 (100*c4 19) = 261231 := by decide
  have b7 : branchPrice 18 12 7 (({} : Profile).add 7) 5763 (100*c4 19) = 269557 := by decide
  have b8 : branchPrice 18 11 8 (({} : Profile).add 8) 5763 (100*c4 19) = 286209 := by decide
  have b9 : branchPrice 18 10 9 (({} : Profile).add 9) 5763 (100*c4 19) = 309024 := by decide
  have b10 : branchPrice 18 9 10 (({} : Profile).add 10) 5763 (100*c4 19) = 338202 := by decide
  have b11 : branchPrice 18 8 11 (({} : Profile).add 11) 5763 (100*c4 19) = 376817 := by decide
  have b12 : branchPrice 18 7 12 (({} : Profile).add 12) 5763 (100*c4 19) = 387600 := by decide
  have b13 : branchPrice 18 6 13 (({} : Profile).add 13) 5763 (100*c4 19) = 387600 := by decide
  have b14 : branchPrice 18 5 14 (({} : Profile).add 14) 5763 (100*c4 19) = 387600 := by decide
  have b15 : branchPrice 18 4 15 (({} : Profile).add 15) 5763 (100*c4 19) = 387600 := by decide
  have b16 : branchPrice 18 3 16 (({} : Profile).add 16) 5763 (100*c4 19) = 387600 := by decide
  have b17 : branchPrice 18 2 17 (({} : Profile).add 17) 5763 (100*c4 19) = 387600 := by decide
  have b18 : branchPrice 18 1 18 (({} : Profile).add 18) 5763 (100*c4 19) = 387600 := by decide
  have b19 : branchPrice 18 0 19 (({} : Profile).add 19) 5763 (100*c4 19) = 387600 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19]
  decide

#print axioms floor_19_5763

theorem floor_18_4531 : floorPrice 18 4531 = 184992 := by
  rw [floorPrice_split 18 4531 (by decide)]
  change List.foldl min (100*c4 18) [branchPrice 17 17 1 (({} : Profile).add 1) 4531 (100*c4 18), branchPrice 17 16 2 (({} : Profile).add 2) 4531 (100*c4 18), branchPrice 17 15 3 (({} : Profile).add 3) 4531 (100*c4 18), branchPrice 17 14 4 (({} : Profile).add 4) 4531 (100*c4 18), branchPrice 17 13 5 (({} : Profile).add 5) 4531 (100*c4 18), branchPrice 17 12 6 (({} : Profile).add 6) 4531 (100*c4 18), branchPrice 17 11 7 (({} : Profile).add 7) 4531 (100*c4 18), branchPrice 17 10 8 (({} : Profile).add 8) 4531 (100*c4 18), branchPrice 17 9 9 (({} : Profile).add 9) 4531 (100*c4 18), branchPrice 17 8 10 (({} : Profile).add 10) 4531 (100*c4 18), branchPrice 17 7 11 (({} : Profile).add 11) 4531 (100*c4 18), branchPrice 17 6 12 (({} : Profile).add 12) 4531 (100*c4 18), branchPrice 17 5 13 (({} : Profile).add 13) 4531 (100*c4 18), branchPrice 17 4 14 (({} : Profile).add 14) 4531 (100*c4 18), branchPrice 17 3 15 (({} : Profile).add 15) 4531 (100*c4 18), branchPrice 17 2 16 (({} : Profile).add 16) 4531 (100*c4 18), branchPrice 17 1 17 (({} : Profile).add 17) 4531 (100*c4 18), branchPrice 17 0 18 (({} : Profile).add 18) 4531 (100*c4 18)] = 184992
  have b1 : branchPrice 17 17 1 (({} : Profile).add 1) 4531 (100*c4 18) = 306000 := by decide
  have b2 : branchPrice 17 16 2 (({} : Profile).add 2) 4531 (100*c4 18) = 242379 := by decide
  have b3 : branchPrice 17 15 3 (({} : Profile).add 3) 4531 (100*c4 18) = 203058 := by decide
  have b4 : branchPrice 17 14 4 (({} : Profile).add 4) 4531 (100*c4 18) = 190075 := by decide
  have b5 : branchPrice 17 13 5 (({} : Profile).add 5) 4531 (100*c4 18) = 184992 := by decide
  have b6 : branchPrice 17 12 6 (({} : Profile).add 6) 4531 (100*c4 18) = 187923 := by decide
  have b7 : branchPrice 17 11 7 (({} : Profile).add 7) 4531 (100*c4 18) = 196716 := by decide
  have b8 : branchPrice 17 10 8 (({} : Profile).add 8) 4531 (100*c4 18) = 210040 := by decide
  have b9 : branchPrice 17 9 9 (({} : Profile).add 9) 4531 (100*c4 18) = 228195 := by decide
  have b10 : branchPrice 17 8 10 (({} : Profile).add 10) 4531 (100*c4 18) = 253612 := by decide
  have b11 : branchPrice 17 7 11 (({} : Profile).add 11) 4531 (100*c4 18) = 285060 := by decide
  have b12 : branchPrice 17 6 12 (({} : Profile).add 12) 4531 (100*c4 18) = 306000 := by decide
  have b13 : branchPrice 17 5 13 (({} : Profile).add 13) 4531 (100*c4 18) = 306000 := by decide
  have b14 : branchPrice 17 4 14 (({} : Profile).add 14) 4531 (100*c4 18) = 306000 := by decide
  have b15 : branchPrice 17 3 15 (({} : Profile).add 15) 4531 (100*c4 18) = 306000 := by decide
  have b16 : branchPrice 17 2 16 (({} : Profile).add 16) 4531 (100*c4 18) = 306000 := by decide
  have b17 : branchPrice 17 1 17 (({} : Profile).add 17) 4531 (100*c4 18) = 306000 := by decide
  have b18 : branchPrice 17 0 18 (({} : Profile).add 18) 4531 (100*c4 18) = 306000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18]
  decide

#print axioms floor_18_4531

theorem floor_16_3335 : floorPrice 16 3335 = 105640 := by
  rw [floorPrice_split 16 3335 (by decide)]
  change List.foldl min (100*c4 16) [branchPrice 15 15 1 (({} : Profile).add 1) 3335 (100*c4 16), branchPrice 15 14 2 (({} : Profile).add 2) 3335 (100*c4 16), branchPrice 15 13 3 (({} : Profile).add 3) 3335 (100*c4 16), branchPrice 15 12 4 (({} : Profile).add 4) 3335 (100*c4 16), branchPrice 15 11 5 (({} : Profile).add 5) 3335 (100*c4 16), branchPrice 15 10 6 (({} : Profile).add 6) 3335 (100*c4 16), branchPrice 15 9 7 (({} : Profile).add 7) 3335 (100*c4 16), branchPrice 15 8 8 (({} : Profile).add 8) 3335 (100*c4 16), branchPrice 15 7 9 (({} : Profile).add 9) 3335 (100*c4 16), branchPrice 15 6 10 (({} : Profile).add 10) 3335 (100*c4 16), branchPrice 15 5 11 (({} : Profile).add 11) 3335 (100*c4 16), branchPrice 15 4 12 (({} : Profile).add 12) 3335 (100*c4 16), branchPrice 15 3 13 (({} : Profile).add 13) 3335 (100*c4 16), branchPrice 15 2 14 (({} : Profile).add 14) 3335 (100*c4 16), branchPrice 15 1 15 (({} : Profile).add 15) 3335 (100*c4 16), branchPrice 15 0 16 (({} : Profile).add 16) 3335 (100*c4 16)] = 105640
  have b1 : branchPrice 15 15 1 (({} : Profile).add 1) 3335 (100*c4 16) = 182000 := by decide
  have b2 : branchPrice 15 14 2 (({} : Profile).add 2) 3335 (100*c4 16) = 138680 := by decide
  have b3 : branchPrice 15 13 3 (({} : Profile).add 3) 3335 (100*c4 16) = 117525 := by decide
  have b4 : branchPrice 15 12 4 (({} : Profile).add 4) 3335 (100*c4 16) = 105640 := by decide
  have b5 : branchPrice 15 11 5 (({} : Profile).add 5) 3335 (100*c4 16) = 107375 := by decide
  have b6 : branchPrice 15 10 6 (({} : Profile).add 6) 3335 (100*c4 16) = 111645 := by decide
  have b7 : branchPrice 15 9 7 (({} : Profile).add 7) 3335 (100*c4 16) = 118950 := by decide
  have b8 : branchPrice 15 8 8 (({} : Profile).add 8) 3335 (100*c4 16) = 131125 := by decide
  have b9 : branchPrice 15 7 9 (({} : Profile).add 9) 3335 (100*c4 16) = 147535 := by decide
  have b10 : branchPrice 15 6 10 (({} : Profile).add 10) 3335 (100*c4 16) = 168080 := by decide
  have b11 : branchPrice 15 5 11 (({} : Profile).add 11) 3335 (100*c4 16) = 182000 := by decide
  have b12 : branchPrice 15 4 12 (({} : Profile).add 12) 3335 (100*c4 16) = 182000 := by decide
  have b13 : branchPrice 15 3 13 (({} : Profile).add 13) 3335 (100*c4 16) = 182000 := by decide
  have b14 : branchPrice 15 2 14 (({} : Profile).add 14) 3335 (100*c4 16) = 182000 := by decide
  have b15 : branchPrice 15 1 15 (({} : Profile).add 15) 3335 (100*c4 16) = 182000 := by decide
  have b16 : branchPrice 15 0 16 (({} : Profile).add 16) 3335 (100*c4 16) = 182000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16]
  decide

#print axioms floor_16_3335

theorem floor_15_3416 : floorPrice 15 3416 = 90936 := by decide
#print axioms floor_15_3416
end StahlPrices
