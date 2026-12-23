import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_28_12983 : floorPrice 28 12983 = 1329895 := by
  rw [floorPrice_split 28 12983 (by decide)]
  change List.foldl min (100*c4 28) [branchPrice 27 27 1 (({} : Profile).add 1) 12983 (100*c4 28), branchPrice 27 26 2 (({} : Profile).add 2) 12983 (100*c4 28), branchPrice 27 25 3 (({} : Profile).add 3) 12983 (100*c4 28), branchPrice 27 24 4 (({} : Profile).add 4) 12983 (100*c4 28), branchPrice 27 23 5 (({} : Profile).add 5) 12983 (100*c4 28), branchPrice 27 22 6 (({} : Profile).add 6) 12983 (100*c4 28), branchPrice 27 21 7 (({} : Profile).add 7) 12983 (100*c4 28), branchPrice 27 20 8 (({} : Profile).add 8) 12983 (100*c4 28), branchPrice 27 19 9 (({} : Profile).add 9) 12983 (100*c4 28), branchPrice 27 18 10 (({} : Profile).add 10) 12983 (100*c4 28), branchPrice 27 17 11 (({} : Profile).add 11) 12983 (100*c4 28), branchPrice 27 16 12 (({} : Profile).add 12) 12983 (100*c4 28), branchPrice 27 15 13 (({} : Profile).add 13) 12983 (100*c4 28), branchPrice 27 14 14 (({} : Profile).add 14) 12983 (100*c4 28), branchPrice 27 13 15 (({} : Profile).add 15) 12983 (100*c4 28), branchPrice 27 12 16 (({} : Profile).add 16) 12983 (100*c4 28), branchPrice 27 11 17 (({} : Profile).add 17) 12983 (100*c4 28), branchPrice 27 10 18 (({} : Profile).add 18) 12983 (100*c4 28), branchPrice 27 9 19 (({} : Profile).add 19) 12983 (100*c4 28), branchPrice 27 8 20 (({} : Profile).add 20) 12983 (100*c4 28), branchPrice 27 7 21 (({} : Profile).add 21) 12983 (100*c4 28), branchPrice 27 6 22 (({} : Profile).add 22) 12983 (100*c4 28), branchPrice 27 5 23 (({} : Profile).add 23) 12983 (100*c4 28), branchPrice 27 4 24 (({} : Profile).add 24) 12983 (100*c4 28), branchPrice 27 3 25 (({} : Profile).add 25) 12983 (100*c4 28), branchPrice 27 2 26 (({} : Profile).add 26) 12983 (100*c4 28), branchPrice 27 1 27 (({} : Profile).add 27) 12983 (100*c4 28), branchPrice 27 0 28 (({} : Profile).add 28) 12983 (100*c4 28)] = 1329895
  have b1 : branchPrice 27 27 1 (({} : Profile).add 1) 12983 (100*c4 28) = 2047500 := by decide
  have b2 : branchPrice 27 26 2 (({} : Profile).add 2) 12983 (100*c4 28) = 1783362 := by decide
  have b3 : branchPrice 27 25 3 (({} : Profile).add 3) 12983 (100*c4 28) = 1597941 := by decide
  have b4 : branchPrice 27 24 4 (({} : Profile).add 4) 12983 (100*c4 28) = 1441286 := by decide
  have b5 : branchPrice 27 23 5 (({} : Profile).add 5) 12983 (100*c4 28) = 1375599 := by decide
  have b6 : branchPrice 27 22 6 (({} : Profile).add 6) 12983 (100*c4 28) = 1329895 := by decide
  have b7 : branchPrice 27 21 7 (({} : Profile).add 7) 12983 (100*c4 28) = 1330672 := by decide
  have b8 : branchPrice 27 20 8 (({} : Profile).add 8) 12983 (100*c4 28) = 1338755 := by decide
  have b9 : branchPrice 27 19 9 (({} : Profile).add 9) 12983 (100*c4 28) = 1356321 := by decide
  have b10 : branchPrice 27 18 10 (({} : Profile).add 10) 12983 (100*c4 28) = 1384470 := by decide
  have b11 : branchPrice 27 17 11 (({} : Profile).add 11) 12983 (100*c4 28) = 1431385 := by decide
  have b12 : branchPrice 27 16 12 (({} : Profile).add 12) 12983 (100*c4 28) = 1491283 := by decide
  have b13 : branchPrice 27 15 13 (({} : Profile).add 13) 12983 (100*c4 28) = 1564664 := by decide
  have b14 : branchPrice 27 14 14 (({} : Profile).add 14) 12983 (100*c4 28) = 1659011 := by decide
  have b15 : branchPrice 27 13 15 (({} : Profile).add 15) 12983 (100*c4 28) = 1768841 := by decide
  have b16 : branchPrice 27 12 16 (({} : Profile).add 16) 12983 (100*c4 28) = 1894054 := by decide
  have b17 : branchPrice 27 11 17 (({} : Profile).add 17) 12983 (100*c4 28) = 2038618 := by decide
  have b18 : branchPrice 27 10 18 (({} : Profile).add 18) 12983 (100*c4 28) = 2047500 := by decide
  have b19 : branchPrice 27 9 19 (({} : Profile).add 19) 12983 (100*c4 28) = 2047500 := by decide
  have b20 : branchPrice 27 8 20 (({} : Profile).add 20) 12983 (100*c4 28) = 2047500 := by decide
  have b21 : branchPrice 27 7 21 (({} : Profile).add 21) 12983 (100*c4 28) = 2047500 := by decide
  have b22 : branchPrice 27 6 22 (({} : Profile).add 22) 12983 (100*c4 28) = 2047500 := by decide
  have b23 : branchPrice 27 5 23 (({} : Profile).add 23) 12983 (100*c4 28) = 2047500 := by decide
  have b24 : branchPrice 27 4 24 (({} : Profile).add 24) 12983 (100*c4 28) = 2047500 := by decide
  have b25 : branchPrice 27 3 25 (({} : Profile).add 25) 12983 (100*c4 28) = 2047500 := by decide
  have b26 : branchPrice 27 2 26 (({} : Profile).add 26) 12983 (100*c4 28) = 2047500 := by decide
  have b27 : branchPrice 27 1 27 (({} : Profile).add 27) 12983 (100*c4 28) = 2047500 := by decide
  have b28 : branchPrice 27 0 28 (({} : Profile).add 28) 12983 (100*c4 28) = 2047500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28]
  decide

#print axioms floor_28_12983

theorem floor_20_6554 : floorPrice 20 6554 = 324620 := by
  rw [floorPrice_split 20 6554 (by decide)]
  change List.foldl min (100*c4 20) [branchPrice 19 19 1 (({} : Profile).add 1) 6554 (100*c4 20), branchPrice 19 18 2 (({} : Profile).add 2) 6554 (100*c4 20), branchPrice 19 17 3 (({} : Profile).add 3) 6554 (100*c4 20), branchPrice 19 16 4 (({} : Profile).add 4) 6554 (100*c4 20), branchPrice 19 15 5 (({} : Profile).add 5) 6554 (100*c4 20), branchPrice 19 14 6 (({} : Profile).add 6) 6554 (100*c4 20), branchPrice 19 13 7 (({} : Profile).add 7) 6554 (100*c4 20), branchPrice 19 12 8 (({} : Profile).add 8) 6554 (100*c4 20), branchPrice 19 11 9 (({} : Profile).add 9) 6554 (100*c4 20), branchPrice 19 10 10 (({} : Profile).add 10) 6554 (100*c4 20), branchPrice 19 9 11 (({} : Profile).add 11) 6554 (100*c4 20), branchPrice 19 8 12 (({} : Profile).add 12) 6554 (100*c4 20), branchPrice 19 7 13 (({} : Profile).add 13) 6554 (100*c4 20), branchPrice 19 6 14 (({} : Profile).add 14) 6554 (100*c4 20), branchPrice 19 5 15 (({} : Profile).add 15) 6554 (100*c4 20), branchPrice 19 4 16 (({} : Profile).add 16) 6554 (100*c4 20), branchPrice 19 3 17 (({} : Profile).add 17) 6554 (100*c4 20), branchPrice 19 2 18 (({} : Profile).add 18) 6554 (100*c4 20), branchPrice 19 1 19 (({} : Profile).add 19) 6554 (100*c4 20), branchPrice 19 0 20 (({} : Profile).add 20) 6554 (100*c4 20)] = 324620
  have b1 : branchPrice 19 19 1 (({} : Profile).add 1) 6554 (100*c4 20) = 484500 := by decide
  have b2 : branchPrice 19 18 2 (({} : Profile).add 2) 6554 (100*c4 20) = 401540 := by decide
  have b3 : branchPrice 19 17 3 (({} : Profile).add 3) 6554 (100*c4 20) = 354026 := by decide
  have b4 : branchPrice 19 16 4 (({} : Profile).add 4) 6554 (100*c4 20) = 324620 := by decide
  have b5 : branchPrice 19 15 5 (({} : Profile).add 5) 6554 (100*c4 20) = 324660 := by decide
  have b6 : branchPrice 19 14 6 (({} : Profile).add 6) 6554 (100*c4 20) = 328714 := by decide
  have b7 : branchPrice 19 13 7 (({} : Profile).add 7) 6554 (100*c4 20) = 337822 := by decide
  have b8 : branchPrice 19 12 8 (({} : Profile).add 8) 6554 (100*c4 20) = 352684 := by decide
  have b9 : branchPrice 19 11 9 (({} : Profile).add 9) 6554 (100*c4 20) = 377454 := by decide
  have b10 : branchPrice 19 10 10 (({} : Profile).add 10) 6554 (100*c4 20) = 409578 := by decide
  have b11 : branchPrice 19 9 11 (({} : Profile).add 11) 6554 (100*c4 20) = 449156 := by decide
  have b12 : branchPrice 19 8 12 (({} : Profile).add 12) 6554 (100*c4 20) = 484500 := by decide
  have b13 : branchPrice 19 7 13 (({} : Profile).add 13) 6554 (100*c4 20) = 484500 := by decide
  have b14 : branchPrice 19 6 14 (({} : Profile).add 14) 6554 (100*c4 20) = 484500 := by decide
  have b15 : branchPrice 19 5 15 (({} : Profile).add 15) 6554 (100*c4 20) = 484500 := by decide
  have b16 : branchPrice 19 4 16 (({} : Profile).add 16) 6554 (100*c4 20) = 484500 := by decide
  have b17 : branchPrice 19 3 17 (({} : Profile).add 17) 6554 (100*c4 20) = 484500 := by decide
  have b18 : branchPrice 19 2 18 (({} : Profile).add 18) 6554 (100*c4 20) = 484500 := by decide
  have b19 : branchPrice 19 1 19 (({} : Profile).add 19) 6554 (100*c4 20) = 484500 := by decide
  have b20 : branchPrice 19 0 20 (({} : Profile).add 20) 6554 (100*c4 20) = 484500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20]
  decide

#print axioms floor_20_6554

theorem floor_19_4633 : floorPrice 19 4633 = 216788 := by
  rw [floorPrice_split 19 4633 (by decide)]
  change List.foldl min (100*c4 19) [branchPrice 18 18 1 (({} : Profile).add 1) 4633 (100*c4 19), branchPrice 18 17 2 (({} : Profile).add 2) 4633 (100*c4 19), branchPrice 18 16 3 (({} : Profile).add 3) 4633 (100*c4 19), branchPrice 18 15 4 (({} : Profile).add 4) 4633 (100*c4 19), branchPrice 18 14 5 (({} : Profile).add 5) 4633 (100*c4 19), branchPrice 18 13 6 (({} : Profile).add 6) 4633 (100*c4 19), branchPrice 18 12 7 (({} : Profile).add 7) 4633 (100*c4 19), branchPrice 18 11 8 (({} : Profile).add 8) 4633 (100*c4 19), branchPrice 18 10 9 (({} : Profile).add 9) 4633 (100*c4 19), branchPrice 18 9 10 (({} : Profile).add 10) 4633 (100*c4 19), branchPrice 18 8 11 (({} : Profile).add 11) 4633 (100*c4 19), branchPrice 18 7 12 (({} : Profile).add 12) 4633 (100*c4 19), branchPrice 18 6 13 (({} : Profile).add 13) 4633 (100*c4 19), branchPrice 18 5 14 (({} : Profile).add 14) 4633 (100*c4 19), branchPrice 18 4 15 (({} : Profile).add 15) 4633 (100*c4 19), branchPrice 18 3 16 (({} : Profile).add 16) 4633 (100*c4 19), branchPrice 18 2 17 (({} : Profile).add 17) 4633 (100*c4 19), branchPrice 18 1 18 (({} : Profile).add 18) 4633 (100*c4 19), branchPrice 18 0 19 (({} : Profile).add 19) 4633 (100*c4 19)] = 216788
  have b1 : branchPrice 18 18 1 (({} : Profile).add 1) 4633 (100*c4 19) = 387600 := by decide
  have b2 : branchPrice 18 17 2 (({} : Profile).add 2) 4633 (100*c4 19) = 310497 := by decide
  have b3 : branchPrice 18 16 3 (({} : Profile).add 3) 4633 (100*c4 19) = 258894 := by decide
  have b4 : branchPrice 18 15 4 (({} : Profile).add 4) 4633 (100*c4 19) = 227491 := by decide
  have b5 : branchPrice 18 14 5 (({} : Profile).add 5) 4633 (100*c4 19) = 216788 := by decide
  have b6 : branchPrice 18 13 6 (({} : Profile).add 6) 4633 (100*c4 19) = 219421 := by decide
  have b7 : branchPrice 18 12 7 (({} : Profile).add 7) 4633 (100*c4 19) = 225487 := by decide
  have b8 : branchPrice 18 11 8 (({} : Profile).add 8) 4633 (100*c4 19) = 237619 := by decide
  have b9 : branchPrice 18 10 9 (({} : Profile).add 9) 4633 (100*c4 19) = 254784 := by decide
  have b10 : branchPrice 18 9 10 (({} : Profile).add 10) 4633 (100*c4 19) = 277182 := by decide
  have b11 : branchPrice 18 8 11 (({} : Profile).add 11) 4633 (100*c4 19) = 307046 := by decide
  have b12 : branchPrice 18 7 12 (({} : Profile).add 12) 4633 (100*c4 19) = 343343 := by decide
  have b13 : branchPrice 18 6 13 (({} : Profile).add 13) 4633 (100*c4 19) = 385673 := by decide
  have b14 : branchPrice 18 5 14 (({} : Profile).add 14) 4633 (100*c4 19) = 387600 := by decide
  have b15 : branchPrice 18 4 15 (({} : Profile).add 15) 4633 (100*c4 19) = 387600 := by decide
  have b16 : branchPrice 18 3 16 (({} : Profile).add 16) 4633 (100*c4 19) = 387600 := by decide
  have b17 : branchPrice 18 2 17 (({} : Profile).add 17) 4633 (100*c4 19) = 387600 := by decide
  have b18 : branchPrice 18 1 18 (({} : Profile).add 18) 4633 (100*c4 19) = 387600 := by decide
  have b19 : branchPrice 18 0 19 (({} : Profile).add 19) 4633 (100*c4 19) = 387600 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19]
  decide

#print axioms floor_19_4633

theorem floor_17_4165 : floorPrice 17 4165 = 148620 := by
  rw [floorPrice_split 17 4165 (by decide)]
  change List.foldl min (100*c4 17) [branchPrice 16 16 1 (({} : Profile).add 1) 4165 (100*c4 17), branchPrice 16 15 2 (({} : Profile).add 2) 4165 (100*c4 17), branchPrice 16 14 3 (({} : Profile).add 3) 4165 (100*c4 17), branchPrice 16 13 4 (({} : Profile).add 4) 4165 (100*c4 17), branchPrice 16 12 5 (({} : Profile).add 5) 4165 (100*c4 17), branchPrice 16 11 6 (({} : Profile).add 6) 4165 (100*c4 17), branchPrice 16 10 7 (({} : Profile).add 7) 4165 (100*c4 17), branchPrice 16 9 8 (({} : Profile).add 8) 4165 (100*c4 17), branchPrice 16 8 9 (({} : Profile).add 9) 4165 (100*c4 17), branchPrice 16 7 10 (({} : Profile).add 10) 4165 (100*c4 17), branchPrice 16 6 11 (({} : Profile).add 11) 4165 (100*c4 17), branchPrice 16 5 12 (({} : Profile).add 12) 4165 (100*c4 17), branchPrice 16 4 13 (({} : Profile).add 13) 4165 (100*c4 17), branchPrice 16 3 14 (({} : Profile).add 14) 4165 (100*c4 17), branchPrice 16 2 15 (({} : Profile).add 15) 4165 (100*c4 17), branchPrice 16 1 16 (({} : Profile).add 16) 4165 (100*c4 17), branchPrice 16 0 17 (({} : Profile).add 17) 4165 (100*c4 17)] = 148620
  have b1 : branchPrice 16 16 1 (({} : Profile).add 1) 4165 (100*c4 17) = 238000 := by decide
  have b2 : branchPrice 16 15 2 (({} : Profile).add 2) 4165 (100*c4 17) = 190120 := by decide
  have b3 : branchPrice 16 14 3 (({} : Profile).add 3) 4165 (100*c4 17) = 161140 := by decide
  have b4 : branchPrice 16 13 4 (({} : Profile).add 4) 4165 (100*c4 17) = 151160 := by decide
  have b5 : branchPrice 16 12 5 (({} : Profile).add 5) 4165 (100*c4 17) = 148620 := by decide
  have b6 : branchPrice 16 11 6 (({} : Profile).add 6) 4165 (100*c4 17) = 153750 := by decide
  have b7 : branchPrice 16 10 7 (({} : Profile).add 7) 4165 (100*c4 17) = 162645 := by decide
  have b8 : branchPrice 16 9 8 (({} : Profile).add 8) 4165 (100*c4 17) = 175705 := by decide
  have b9 : branchPrice 16 8 9 (({} : Profile).add 9) 4165 (100*c4 17) = 195295 := by decide
  have b10 : branchPrice 16 7 10 (({} : Profile).add 10) 4165 (100*c4 17) = 220250 := by decide
  have b11 : branchPrice 16 6 11 (({} : Profile).add 11) 4165 (100*c4 17) = 238000 := by decide
  have b12 : branchPrice 16 5 12 (({} : Profile).add 12) 4165 (100*c4 17) = 238000 := by decide
  have b13 : branchPrice 16 4 13 (({} : Profile).add 13) 4165 (100*c4 17) = 238000 := by decide
  have b14 : branchPrice 16 3 14 (({} : Profile).add 14) 4165 (100*c4 17) = 238000 := by decide
  have b15 : branchPrice 16 2 15 (({} : Profile).add 15) 4165 (100*c4 17) = 238000 := by decide
  have b16 : branchPrice 16 1 16 (({} : Profile).add 16) 4165 (100*c4 17) = 238000 := by decide
  have b17 : branchPrice 16 0 17 (({} : Profile).add 17) 4165 (100*c4 17) = 238000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17]
  decide

#print axioms floor_17_4165

theorem floor_14_2828 : floorPrice 14 2828 = 65304 := by decide
#print axioms floor_14_2828
end StahlPrices
