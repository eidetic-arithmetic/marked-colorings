import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_25_10166 : floorPrice 25 10166 = 820800 := by
  rw [floorPrice_split 25 10166 (by decide)]
  change List.foldl min (100*c4 25) [branchPrice 24 24 1 (({} : Profile).add 1) 10166 (100*c4 25), branchPrice 24 23 2 (({} : Profile).add 2) 10166 (100*c4 25), branchPrice 24 22 3 (({} : Profile).add 3) 10166 (100*c4 25), branchPrice 24 21 4 (({} : Profile).add 4) 10166 (100*c4 25), branchPrice 24 20 5 (({} : Profile).add 5) 10166 (100*c4 25), branchPrice 24 19 6 (({} : Profile).add 6) 10166 (100*c4 25), branchPrice 24 18 7 (({} : Profile).add 7) 10166 (100*c4 25), branchPrice 24 17 8 (({} : Profile).add 8) 10166 (100*c4 25), branchPrice 24 16 9 (({} : Profile).add 9) 10166 (100*c4 25), branchPrice 24 15 10 (({} : Profile).add 10) 10166 (100*c4 25), branchPrice 24 14 11 (({} : Profile).add 11) 10166 (100*c4 25), branchPrice 24 13 12 (({} : Profile).add 12) 10166 (100*c4 25), branchPrice 24 12 13 (({} : Profile).add 13) 10166 (100*c4 25), branchPrice 24 11 14 (({} : Profile).add 14) 10166 (100*c4 25), branchPrice 24 10 15 (({} : Profile).add 15) 10166 (100*c4 25), branchPrice 24 9 16 (({} : Profile).add 16) 10166 (100*c4 25), branchPrice 24 8 17 (({} : Profile).add 17) 10166 (100*c4 25), branchPrice 24 7 18 (({} : Profile).add 18) 10166 (100*c4 25), branchPrice 24 6 19 (({} : Profile).add 19) 10166 (100*c4 25), branchPrice 24 5 20 (({} : Profile).add 20) 10166 (100*c4 25), branchPrice 24 4 21 (({} : Profile).add 21) 10166 (100*c4 25), branchPrice 24 3 22 (({} : Profile).add 22) 10166 (100*c4 25), branchPrice 24 2 23 (({} : Profile).add 23) 10166 (100*c4 25), branchPrice 24 1 24 (({} : Profile).add 24) 10166 (100*c4 25), branchPrice 24 0 25 (({} : Profile).add 25) 10166 (100*c4 25)] = 820800
  have b1 : branchPrice 24 24 1 (({} : Profile).add 1) 10166 (100*c4 25) = 1265000 := by decide
  have b2 : branchPrice 24 23 2 (({} : Profile).add 2) 10166 (100*c4 25) = 1089992 := by decide
  have b3 : branchPrice 24 22 3 (({} : Profile).add 3) 10166 (100*c4 25) = 962184 := by decide
  have b4 : branchPrice 24 21 4 (({} : Profile).add 4) 10166 (100*c4 25) = 877976 := by decide
  have b5 : branchPrice 24 20 5 (({} : Profile).add 5) 10166 (100*c4 25) = 820800 := by decide
  have b6 : branchPrice 24 19 6 (({} : Profile).add 6) 10166 (100*c4 25) = 823466 := by decide
  have b7 : branchPrice 24 18 7 (({} : Profile).add 7) 10166 (100*c4 25) = 822156 := by decide
  have b8 : branchPrice 24 17 8 (({} : Profile).add 8) 10166 (100*c4 25) = 835288 := by decide
  have b9 : branchPrice 24 16 9 (({} : Profile).add 9) 10166 (100*c4 25) = 856786 := by decide
  have b10 : branchPrice 24 15 10 (({} : Profile).add 10) 10166 (100*c4 25) = 887450 := by decide
  have b11 : branchPrice 24 14 11 (({} : Profile).add 11) 10166 (100*c4 25) = 933446 := by decide
  have b12 : branchPrice 24 13 12 (({} : Profile).add 12) 10166 (100*c4 25) = 990608 := by decide
  have b13 : branchPrice 24 12 13 (({} : Profile).add 13) 10166 (100*c4 25) = 1059136 := by decide
  have b14 : branchPrice 24 11 14 (({} : Profile).add 14) 10166 (100*c4 25) = 1144796 := by decide
  have b15 : branchPrice 24 10 15 (({} : Profile).add 15) 10166 (100*c4 25) = 1242358 := by decide
  have b16 : branchPrice 24 9 16 (({} : Profile).add 16) 10166 (100*c4 25) = 1265000 := by decide
  have b17 : branchPrice 24 8 17 (({} : Profile).add 17) 10166 (100*c4 25) = 1265000 := by decide
  have b18 : branchPrice 24 7 18 (({} : Profile).add 18) 10166 (100*c4 25) = 1265000 := by decide
  have b19 : branchPrice 24 6 19 (({} : Profile).add 19) 10166 (100*c4 25) = 1265000 := by decide
  have b20 : branchPrice 24 5 20 (({} : Profile).add 20) 10166 (100*c4 25) = 1265000 := by decide
  have b21 : branchPrice 24 4 21 (({} : Profile).add 21) 10166 (100*c4 25) = 1265000 := by decide
  have b22 : branchPrice 24 3 22 (({} : Profile).add 22) 10166 (100*c4 25) = 1265000 := by decide
  have b23 : branchPrice 24 2 23 (({} : Profile).add 23) 10166 (100*c4 25) = 1265000 := by decide
  have b24 : branchPrice 24 1 24 (({} : Profile).add 24) 10166 (100*c4 25) = 1265000 := by decide
  have b25 : branchPrice 24 0 25 (({} : Profile).add 25) 10166 (100*c4 25) = 1265000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25]
  decide

#print axioms floor_25_10166

theorem floor_23_6516 : floorPrice 23 6516 = 466380 := by
  rw [floorPrice_split 23 6516 (by decide)]
  change List.foldl min (100*c4 23) [branchPrice 22 22 1 (({} : Profile).add 1) 6516 (100*c4 23), branchPrice 22 21 2 (({} : Profile).add 2) 6516 (100*c4 23), branchPrice 22 20 3 (({} : Profile).add 3) 6516 (100*c4 23), branchPrice 22 19 4 (({} : Profile).add 4) 6516 (100*c4 23), branchPrice 22 18 5 (({} : Profile).add 5) 6516 (100*c4 23), branchPrice 22 17 6 (({} : Profile).add 6) 6516 (100*c4 23), branchPrice 22 16 7 (({} : Profile).add 7) 6516 (100*c4 23), branchPrice 22 15 8 (({} : Profile).add 8) 6516 (100*c4 23), branchPrice 22 14 9 (({} : Profile).add 9) 6516 (100*c4 23), branchPrice 22 13 10 (({} : Profile).add 10) 6516 (100*c4 23), branchPrice 22 12 11 (({} : Profile).add 11) 6516 (100*c4 23), branchPrice 22 11 12 (({} : Profile).add 12) 6516 (100*c4 23), branchPrice 22 10 13 (({} : Profile).add 13) 6516 (100*c4 23), branchPrice 22 9 14 (({} : Profile).add 14) 6516 (100*c4 23), branchPrice 22 8 15 (({} : Profile).add 15) 6516 (100*c4 23), branchPrice 22 7 16 (({} : Profile).add 16) 6516 (100*c4 23), branchPrice 22 6 17 (({} : Profile).add 17) 6516 (100*c4 23), branchPrice 22 5 18 (({} : Profile).add 18) 6516 (100*c4 23), branchPrice 22 4 19 (({} : Profile).add 19) 6516 (100*c4 23), branchPrice 22 3 20 (({} : Profile).add 20) 6516 (100*c4 23), branchPrice 22 2 21 (({} : Profile).add 21) 6516 (100*c4 23), branchPrice 22 1 22 (({} : Profile).add 22) 6516 (100*c4 23), branchPrice 22 0 23 (({} : Profile).add 23) 6516 (100*c4 23)] = 466380
  have b1 : branchPrice 22 22 1 (({} : Profile).add 1) 6516 (100*c4 23) = 885500 := by decide
  have b2 : branchPrice 22 21 2 (({} : Profile).add 2) 6516 (100*c4 23) = 731676 := by decide
  have b3 : branchPrice 22 20 3 (({} : Profile).add 3) 6516 (100*c4 23) = 615852 := by decide
  have b4 : branchPrice 22 19 4 (({} : Profile).add 4) 6516 (100*c4 23) = 535028 := by decide
  have b5 : branchPrice 22 18 5 (({} : Profile).add 5) 6516 (100*c4 23) = 492688 := by decide
  have b6 : branchPrice 22 17 6 (({} : Profile).add 6) 6516 (100*c4 23) = 466380 := by decide
  have b7 : branchPrice 22 16 7 (({} : Profile).add 7) 6516 (100*c4 23) = 469896 := by decide
  have b8 : branchPrice 22 15 8 (({} : Profile).add 8) 6516 (100*c4 23) = 477928 := by decide
  have b9 : branchPrice 22 14 9 (({} : Profile).add 9) 6516 (100*c4 23) = 493992 := by decide
  have b10 : branchPrice 22 13 10 (({} : Profile).add 10) 6516 (100*c4 23) = 516572 := by decide
  have b11 : branchPrice 22 12 11 (({} : Profile).add 11) 6516 (100*c4 23) = 546068 := by decide
  have b12 : branchPrice 22 11 12 (({} : Profile).add 12) 6516 (100*c4 23) = 585396 := by decide
  have b13 : branchPrice 22 10 13 (({} : Profile).add 13) 6516 (100*c4 23) = 633240 := by decide
  have b14 : branchPrice 22 9 14 (({} : Profile).add 14) 6516 (100*c4 23) = 689400 := by decide
  have b15 : branchPrice 22 8 15 (({} : Profile).add 15) 6516 (100*c4 23) = 756792 := by decide
  have b16 : branchPrice 22 7 16 (({} : Profile).add 16) 6516 (100*c4 23) = 833700 := by decide
  have b17 : branchPrice 22 6 17 (({} : Profile).add 17) 6516 (100*c4 23) = 885500 := by decide
  have b18 : branchPrice 22 5 18 (({} : Profile).add 18) 6516 (100*c4 23) = 885500 := by decide
  have b19 : branchPrice 22 4 19 (({} : Profile).add 19) 6516 (100*c4 23) = 885500 := by decide
  have b20 : branchPrice 22 3 20 (({} : Profile).add 20) 6516 (100*c4 23) = 885500 := by decide
  have b21 : branchPrice 22 2 21 (({} : Profile).add 21) 6516 (100*c4 23) = 885500 := by decide
  have b22 : branchPrice 22 1 22 (({} : Profile).add 22) 6516 (100*c4 23) = 885500 := by decide
  have b23 : branchPrice 22 0 23 (({} : Profile).add 23) 6516 (100*c4 23) = 885500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]
  decide

#print axioms floor_23_6516

theorem floor_21_5510 : floorPrice 21 5510 = 322950 := by
  rw [floorPrice_split 21 5510 (by decide)]
  change List.foldl min (100*c4 21) [branchPrice 20 20 1 (({} : Profile).add 1) 5510 (100*c4 21), branchPrice 20 19 2 (({} : Profile).add 2) 5510 (100*c4 21), branchPrice 20 18 3 (({} : Profile).add 3) 5510 (100*c4 21), branchPrice 20 17 4 (({} : Profile).add 4) 5510 (100*c4 21), branchPrice 20 16 5 (({} : Profile).add 5) 5510 (100*c4 21), branchPrice 20 15 6 (({} : Profile).add 6) 5510 (100*c4 21), branchPrice 20 14 7 (({} : Profile).add 7) 5510 (100*c4 21), branchPrice 20 13 8 (({} : Profile).add 8) 5510 (100*c4 21), branchPrice 20 12 9 (({} : Profile).add 9) 5510 (100*c4 21), branchPrice 20 11 10 (({} : Profile).add 10) 5510 (100*c4 21), branchPrice 20 10 11 (({} : Profile).add 11) 5510 (100*c4 21), branchPrice 20 9 12 (({} : Profile).add 12) 5510 (100*c4 21), branchPrice 20 8 13 (({} : Profile).add 13) 5510 (100*c4 21), branchPrice 20 7 14 (({} : Profile).add 14) 5510 (100*c4 21), branchPrice 20 6 15 (({} : Profile).add 15) 5510 (100*c4 21), branchPrice 20 5 16 (({} : Profile).add 16) 5510 (100*c4 21), branchPrice 20 4 17 (({} : Profile).add 17) 5510 (100*c4 21), branchPrice 20 3 18 (({} : Profile).add 18) 5510 (100*c4 21), branchPrice 20 2 19 (({} : Profile).add 19) 5510 (100*c4 21), branchPrice 20 1 20 (({} : Profile).add 20) 5510 (100*c4 21), branchPrice 20 0 21 (({} : Profile).add 21) 5510 (100*c4 21)] = 322950
  have b1 : branchPrice 20 20 1 (({} : Profile).add 1) 5510 (100*c4 21) = 598500 := by decide
  have b2 : branchPrice 20 19 2 (({} : Profile).add 2) 5510 (100*c4 21) = 487100 := by decide
  have b3 : branchPrice 20 18 3 (({} : Profile).add 3) 5510 (100*c4 21) = 399210 := by decide
  have b4 : branchPrice 20 17 4 (({} : Profile).add 4) 5510 (100*c4 21) = 357300 := by decide
  have b5 : branchPrice 20 16 5 (({} : Profile).add 5) 5510 (100*c4 21) = 332900 := by decide
  have b6 : branchPrice 20 15 6 (({} : Profile).add 6) 5510 (100*c4 21) = 322950 := by decide
  have b7 : branchPrice 20 14 7 (({} : Profile).add 7) 5510 (100*c4 21) = 328970 := by decide
  have b8 : branchPrice 20 13 8 (({} : Profile).add 8) 5510 (100*c4 21) = 339500 := by decide
  have b9 : branchPrice 20 12 9 (({} : Profile).add 9) 5510 (100*c4 21) = 355140 := by decide
  have b10 : branchPrice 20 11 10 (({} : Profile).add 10) 5510 (100*c4 21) = 378600 := by decide
  have b11 : branchPrice 20 10 11 (({} : Profile).add 11) 5510 (100*c4 21) = 408770 := by decide
  have b12 : branchPrice 20 9 12 (({} : Profile).add 12) 5510 (100*c4 21) = 445650 := by decide
  have b13 : branchPrice 20 8 13 (({} : Profile).add 13) 5510 (100*c4 21) = 491750 := by decide
  have b14 : branchPrice 20 7 14 (({} : Profile).add 14) 5510 (100*c4 21) = 545760 := by decide
  have b15 : branchPrice 20 6 15 (({} : Profile).add 15) 5510 (100*c4 21) = 598500 := by decide
  have b16 : branchPrice 20 5 16 (({} : Profile).add 16) 5510 (100*c4 21) = 598500 := by decide
  have b17 : branchPrice 20 4 17 (({} : Profile).add 17) 5510 (100*c4 21) = 598500 := by decide
  have b18 : branchPrice 20 3 18 (({} : Profile).add 18) 5510 (100*c4 21) = 598500 := by decide
  have b19 : branchPrice 20 2 19 (({} : Profile).add 19) 5510 (100*c4 21) = 598500 := by decide
  have b20 : branchPrice 20 1 20 (({} : Profile).add 20) 5510 (100*c4 21) = 598500 := by decide
  have b21 : branchPrice 20 0 21 (({} : Profile).add 21) 5510 (100*c4 21) = 598500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]
  decide

#print axioms floor_21_5510

theorem floor_20_6553 : floorPrice 20 6553 = 324590 := by
  rw [floorPrice_split 20 6553 (by decide)]
  change List.foldl min (100*c4 20) [branchPrice 19 19 1 (({} : Profile).add 1) 6553 (100*c4 20), branchPrice 19 18 2 (({} : Profile).add 2) 6553 (100*c4 20), branchPrice 19 17 3 (({} : Profile).add 3) 6553 (100*c4 20), branchPrice 19 16 4 (({} : Profile).add 4) 6553 (100*c4 20), branchPrice 19 15 5 (({} : Profile).add 5) 6553 (100*c4 20), branchPrice 19 14 6 (({} : Profile).add 6) 6553 (100*c4 20), branchPrice 19 13 7 (({} : Profile).add 7) 6553 (100*c4 20), branchPrice 19 12 8 (({} : Profile).add 8) 6553 (100*c4 20), branchPrice 19 11 9 (({} : Profile).add 9) 6553 (100*c4 20), branchPrice 19 10 10 (({} : Profile).add 10) 6553 (100*c4 20), branchPrice 19 9 11 (({} : Profile).add 11) 6553 (100*c4 20), branchPrice 19 8 12 (({} : Profile).add 12) 6553 (100*c4 20), branchPrice 19 7 13 (({} : Profile).add 13) 6553 (100*c4 20), branchPrice 19 6 14 (({} : Profile).add 14) 6553 (100*c4 20), branchPrice 19 5 15 (({} : Profile).add 15) 6553 (100*c4 20), branchPrice 19 4 16 (({} : Profile).add 16) 6553 (100*c4 20), branchPrice 19 3 17 (({} : Profile).add 17) 6553 (100*c4 20), branchPrice 19 2 18 (({} : Profile).add 18) 6553 (100*c4 20), branchPrice 19 1 19 (({} : Profile).add 19) 6553 (100*c4 20), branchPrice 19 0 20 (({} : Profile).add 20) 6553 (100*c4 20)] = 324590
  have b1 : branchPrice 19 19 1 (({} : Profile).add 1) 6553 (100*c4 20) = 484500 := by decide
  have b2 : branchPrice 19 18 2 (({} : Profile).add 2) 6553 (100*c4 20) = 401530 := by decide
  have b3 : branchPrice 19 17 3 (({} : Profile).add 3) 6553 (100*c4 20) = 354007 := by decide
  have b4 : branchPrice 19 16 4 (({} : Profile).add 4) 6553 (100*c4 20) = 324590 := by decide
  have b5 : branchPrice 19 15 5 (({} : Profile).add 5) 6553 (100*c4 20) = 324620 := by decide
  have b6 : branchPrice 19 14 6 (({} : Profile).add 6) 6553 (100*c4 20) = 328673 := by decide
  have b7 : branchPrice 19 13 7 (({} : Profile).add 7) 6553 (100*c4 20) = 337779 := by decide
  have b8 : branchPrice 19 12 8 (({} : Profile).add 8) 6553 (100*c4 20) = 352638 := by decide
  have b9 : branchPrice 19 11 9 (({} : Profile).add 9) 6553 (100*c4 20) = 377403 := by decide
  have b10 : branchPrice 19 10 10 (({} : Profile).add 10) 6553 (100*c4 20) = 409521 := by decide
  have b11 : branchPrice 19 9 11 (({} : Profile).add 11) 6553 (100*c4 20) = 449092 := by decide
  have b12 : branchPrice 19 8 12 (({} : Profile).add 12) 6553 (100*c4 20) = 484500 := by decide
  have b13 : branchPrice 19 7 13 (({} : Profile).add 13) 6553 (100*c4 20) = 484500 := by decide
  have b14 : branchPrice 19 6 14 (({} : Profile).add 14) 6553 (100*c4 20) = 484500 := by decide
  have b15 : branchPrice 19 5 15 (({} : Profile).add 15) 6553 (100*c4 20) = 484500 := by decide
  have b16 : branchPrice 19 4 16 (({} : Profile).add 16) 6553 (100*c4 20) = 484500 := by decide
  have b17 : branchPrice 19 3 17 (({} : Profile).add 17) 6553 (100*c4 20) = 484500 := by decide
  have b18 : branchPrice 19 2 18 (({} : Profile).add 18) 6553 (100*c4 20) = 484500 := by decide
  have b19 : branchPrice 19 1 19 (({} : Profile).add 19) 6553 (100*c4 20) = 484500 := by decide
  have b20 : branchPrice 19 0 20 (({} : Profile).add 20) 6553 (100*c4 20) = 484500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20]
  decide

#print axioms floor_20_6553

theorem floor_18_4334 : floorPrice 18 4334 = 178688 := by
  rw [floorPrice_split 18 4334 (by decide)]
  change List.foldl min (100*c4 18) [branchPrice 17 17 1 (({} : Profile).add 1) 4334 (100*c4 18), branchPrice 17 16 2 (({} : Profile).add 2) 4334 (100*c4 18), branchPrice 17 15 3 (({} : Profile).add 3) 4334 (100*c4 18), branchPrice 17 14 4 (({} : Profile).add 4) 4334 (100*c4 18), branchPrice 17 13 5 (({} : Profile).add 5) 4334 (100*c4 18), branchPrice 17 12 6 (({} : Profile).add 6) 4334 (100*c4 18), branchPrice 17 11 7 (({} : Profile).add 7) 4334 (100*c4 18), branchPrice 17 10 8 (({} : Profile).add 8) 4334 (100*c4 18), branchPrice 17 9 9 (({} : Profile).add 9) 4334 (100*c4 18), branchPrice 17 8 10 (({} : Profile).add 10) 4334 (100*c4 18), branchPrice 17 7 11 (({} : Profile).add 11) 4334 (100*c4 18), branchPrice 17 6 12 (({} : Profile).add 12) 4334 (100*c4 18), branchPrice 17 5 13 (({} : Profile).add 13) 4334 (100*c4 18), branchPrice 17 4 14 (({} : Profile).add 14) 4334 (100*c4 18), branchPrice 17 3 15 (({} : Profile).add 15) 4334 (100*c4 18), branchPrice 17 2 16 (({} : Profile).add 16) 4334 (100*c4 18), branchPrice 17 1 17 (({} : Profile).add 17) 4334 (100*c4 18), branchPrice 17 0 18 (({} : Profile).add 18) 4334 (100*c4 18)] = 178688
  have b1 : branchPrice 17 17 1 (({} : Profile).add 1) 4334 (100*c4 18) = 306000 := by decide
  have b2 : branchPrice 17 16 2 (({} : Profile).add 2) 4334 (100*c4 18) = 240606 := by decide
  have b3 : branchPrice 17 15 3 (({} : Profile).add 3) 4334 (100*c4 18) = 199512 := by decide
  have b4 : branchPrice 17 14 4 (({} : Profile).add 4) 4334 (100*c4 18) = 185150 := by decide
  have b5 : branchPrice 17 13 5 (({} : Profile).add 5) 4334 (100*c4 18) = 178688 := by decide
  have b6 : branchPrice 17 12 6 (({} : Profile).add 6) 4334 (100*c4 18) = 181422 := by decide
  have b7 : branchPrice 17 11 7 (({} : Profile).add 7) 4334 (100*c4 18) = 189624 := by decide
  have b8 : branchPrice 17 10 8 (({} : Profile).add 8) 4334 (100*c4 18) = 202160 := by decide
  have b9 : branchPrice 17 9 9 (({} : Profile).add 9) 4334 (100*c4 18) = 219330 := by decide
  have b10 : branchPrice 17 8 10 (({} : Profile).add 10) 4334 (100*c4 18) = 243368 := by decide
  have b11 : branchPrice 17 7 11 (({} : Profile).add 11) 4334 (100*c4 18) = 273240 := by decide
  have b12 : branchPrice 17 6 12 (({} : Profile).add 12) 4334 (100*c4 18) = 306000 := by decide
  have b13 : branchPrice 17 5 13 (({} : Profile).add 13) 4334 (100*c4 18) = 306000 := by decide
  have b14 : branchPrice 17 4 14 (({} : Profile).add 14) 4334 (100*c4 18) = 306000 := by decide
  have b15 : branchPrice 17 3 15 (({} : Profile).add 15) 4334 (100*c4 18) = 306000 := by decide
  have b16 : branchPrice 17 2 16 (({} : Profile).add 16) 4334 (100*c4 18) = 306000 := by decide
  have b17 : branchPrice 17 1 17 (({} : Profile).add 17) 4334 (100*c4 18) = 306000 := by decide
  have b18 : branchPrice 17 0 18 (({} : Profile).add 18) 4334 (100*c4 18) = 306000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18]
  decide

#print axioms floor_18_4334

theorem floor_15_3538 : floorPrice 15 3538 = 93498 := by decide
#print axioms floor_15_3538

theorem floor_12_2502 : floorPrice 12 2502 = 38118 := by decide
#print axioms floor_12_2502
end StahlPrices
