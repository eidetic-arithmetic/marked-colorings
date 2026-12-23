import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_25_9945 : floorPrice 25 9945 = 807570 := by
  rw [floorPrice_split 25 9945 (by decide)]
  change List.foldl min (100*c4 25) [branchPrice 24 24 1 (({} : Profile).add 1) 9945 (100*c4 25), branchPrice 24 23 2 (({} : Profile).add 2) 9945 (100*c4 25), branchPrice 24 22 3 (({} : Profile).add 3) 9945 (100*c4 25), branchPrice 24 21 4 (({} : Profile).add 4) 9945 (100*c4 25), branchPrice 24 20 5 (({} : Profile).add 5) 9945 (100*c4 25), branchPrice 24 19 6 (({} : Profile).add 6) 9945 (100*c4 25), branchPrice 24 18 7 (({} : Profile).add 7) 9945 (100*c4 25), branchPrice 24 17 8 (({} : Profile).add 8) 9945 (100*c4 25), branchPrice 24 16 9 (({} : Profile).add 9) 9945 (100*c4 25), branchPrice 24 15 10 (({} : Profile).add 10) 9945 (100*c4 25), branchPrice 24 14 11 (({} : Profile).add 11) 9945 (100*c4 25), branchPrice 24 13 12 (({} : Profile).add 12) 9945 (100*c4 25), branchPrice 24 12 13 (({} : Profile).add 13) 9945 (100*c4 25), branchPrice 24 11 14 (({} : Profile).add 14) 9945 (100*c4 25), branchPrice 24 10 15 (({} : Profile).add 15) 9945 (100*c4 25), branchPrice 24 9 16 (({} : Profile).add 16) 9945 (100*c4 25), branchPrice 24 8 17 (({} : Profile).add 17) 9945 (100*c4 25), branchPrice 24 7 18 (({} : Profile).add 18) 9945 (100*c4 25), branchPrice 24 6 19 (({} : Profile).add 19) 9945 (100*c4 25), branchPrice 24 5 20 (({} : Profile).add 20) 9945 (100*c4 25), branchPrice 24 4 21 (({} : Profile).add 21) 9945 (100*c4 25), branchPrice 24 3 22 (({} : Profile).add 22) 9945 (100*c4 25), branchPrice 24 2 23 (({} : Profile).add 23) 9945 (100*c4 25), branchPrice 24 1 24 (({} : Profile).add 24) 9945 (100*c4 25), branchPrice 24 0 25 (({} : Profile).add 25) 9945 (100*c4 25)] = 807570
  have b1 : branchPrice 24 24 1 (({} : Profile).add 1) 9945 (100*c4 25) = 1265000 := by decide
  have b2 : branchPrice 24 23 2 (({} : Profile).add 2) 9945 (100*c4 25) = 1087340 := by decide
  have b3 : branchPrice 24 22 3 (({} : Profile).add 3) 9945 (100*c4 25) = 956880 := by decide
  have b4 : branchPrice 24 21 4 (({} : Profile).add 4) 9945 (100*c4 25) = 870020 := by decide
  have b5 : branchPrice 24 20 5 (({} : Profile).add 5) 9945 (100*c4 25) = 809750 := by decide
  have b6 : branchPrice 24 19 6 (({} : Profile).add 6) 9945 (100*c4 25) = 812195 := by decide
  have b7 : branchPrice 24 18 7 (({} : Profile).add 7) 9945 (100*c4 25) = 807570 := by decide
  have b8 : branchPrice 24 17 8 (({} : Profile).add 8) 9945 (100*c4 25) = 820260 := by decide
  have b9 : branchPrice 24 16 9 (({} : Profile).add 9) 9945 (100*c4 25) = 841095 := by decide
  have b10 : branchPrice 24 15 10 (({} : Profile).add 10) 9945 (100*c4 25) = 870875 := by decide
  have b11 : branchPrice 24 14 11 (({} : Profile).add 11) 9945 (100*c4 25) = 915545 := by decide
  have b12 : branchPrice 24 13 12 (({} : Profile).add 12) 9945 (100*c4 25) = 971160 := by decide
  have b13 : branchPrice 24 12 13 (({} : Profile).add 13) 9945 (100*c4 25) = 1037920 := by decide
  have b14 : branchPrice 24 11 14 (({} : Profile).add 14) 9945 (100*c4 25) = 1121370 := by decide
  have b15 : branchPrice 24 10 15 (({} : Profile).add 15) 9945 (100*c4 25) = 1217385 := by decide
  have b16 : branchPrice 24 9 16 (({} : Profile).add 16) 9945 (100*c4 25) = 1265000 := by decide
  have b17 : branchPrice 24 8 17 (({} : Profile).add 17) 9945 (100*c4 25) = 1265000 := by decide
  have b18 : branchPrice 24 7 18 (({} : Profile).add 18) 9945 (100*c4 25) = 1265000 := by decide
  have b19 : branchPrice 24 6 19 (({} : Profile).add 19) 9945 (100*c4 25) = 1265000 := by decide
  have b20 : branchPrice 24 5 20 (({} : Profile).add 20) 9945 (100*c4 25) = 1265000 := by decide
  have b21 : branchPrice 24 4 21 (({} : Profile).add 21) 9945 (100*c4 25) = 1265000 := by decide
  have b22 : branchPrice 24 3 22 (({} : Profile).add 22) 9945 (100*c4 25) = 1265000 := by decide
  have b23 : branchPrice 24 2 23 (({} : Profile).add 23) 9945 (100*c4 25) = 1265000 := by decide
  have b24 : branchPrice 24 1 24 (({} : Profile).add 24) 9945 (100*c4 25) = 1265000 := by decide
  have b25 : branchPrice 24 0 25 (({} : Profile).add 25) 9945 (100*c4 25) = 1265000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25]
  decide

#print axioms floor_25_9945

theorem floor_23_8507 : floorPrice 23 8507 = 575885 := by
  rw [floorPrice_split 23 8507 (by decide)]
  change List.foldl min (100*c4 23) [branchPrice 22 22 1 (({} : Profile).add 1) 8507 (100*c4 23), branchPrice 22 21 2 (({} : Profile).add 2) 8507 (100*c4 23), branchPrice 22 20 3 (({} : Profile).add 3) 8507 (100*c4 23), branchPrice 22 19 4 (({} : Profile).add 4) 8507 (100*c4 23), branchPrice 22 18 5 (({} : Profile).add 5) 8507 (100*c4 23), branchPrice 22 17 6 (({} : Profile).add 6) 8507 (100*c4 23), branchPrice 22 16 7 (({} : Profile).add 7) 8507 (100*c4 23), branchPrice 22 15 8 (({} : Profile).add 8) 8507 (100*c4 23), branchPrice 22 14 9 (({} : Profile).add 9) 8507 (100*c4 23), branchPrice 22 13 10 (({} : Profile).add 10) 8507 (100*c4 23), branchPrice 22 12 11 (({} : Profile).add 11) 8507 (100*c4 23), branchPrice 22 11 12 (({} : Profile).add 12) 8507 (100*c4 23), branchPrice 22 10 13 (({} : Profile).add 13) 8507 (100*c4 23), branchPrice 22 9 14 (({} : Profile).add 14) 8507 (100*c4 23), branchPrice 22 8 15 (({} : Profile).add 15) 8507 (100*c4 23), branchPrice 22 7 16 (({} : Profile).add 16) 8507 (100*c4 23), branchPrice 22 6 17 (({} : Profile).add 17) 8507 (100*c4 23), branchPrice 22 5 18 (({} : Profile).add 18) 8507 (100*c4 23), branchPrice 22 4 19 (({} : Profile).add 19) 8507 (100*c4 23), branchPrice 22 3 20 (({} : Profile).add 20) 8507 (100*c4 23), branchPrice 22 2 21 (({} : Profile).add 21) 8507 (100*c4 23), branchPrice 22 1 22 (({} : Profile).add 22) 8507 (100*c4 23), branchPrice 22 0 23 (({} : Profile).add 23) 8507 (100*c4 23)] = 575885
  have b1 : branchPrice 22 22 1 (({} : Profile).add 1) 8507 (100*c4 23) = 885500 := by decide
  have b2 : branchPrice 22 21 2 (({} : Profile).add 2) 8507 (100*c4 23) = 753577 := by decide
  have b3 : branchPrice 22 20 3 (({} : Profile).add 3) 8507 (100*c4 23) = 659654 := by decide
  have b4 : branchPrice 22 19 4 (({} : Profile).add 4) 8507 (100*c4 23) = 600731 := by decide
  have b5 : branchPrice 22 18 5 (({} : Profile).add 5) 8507 (100*c4 23) = 577294 := by decide
  have b6 : branchPrice 22 17 6 (({} : Profile).add 6) 8507 (100*c4 23) = 575885 := by decide
  have b7 : branchPrice 22 16 7 (({} : Profile).add 7) 8507 (100*c4 23) = 581392 := by decide
  have b8 : branchPrice 22 15 8 (({} : Profile).add 8) 8507 (100*c4 23) = 593406 := by decide
  have b9 : branchPrice 22 14 9 (({} : Profile).add 9) 8507 (100*c4 23) = 617434 := by decide
  have b10 : branchPrice 22 13 10 (({} : Profile).add 10) 8507 (100*c4 23) = 649969 := by decide
  have b11 : branchPrice 22 12 11 (({} : Profile).add 11) 8507 (100*c4 23) = 691411 := by decide
  have b12 : branchPrice 22 11 12 (({} : Profile).add 12) 8507 (100*c4 23) = 746667 := by decide
  have b13 : branchPrice 22 10 13 (({} : Profile).add 13) 8507 (100*c4 23) = 812430 := by decide
  have b14 : branchPrice 22 9 14 (({} : Profile).add 14) 8507 (100*c4 23) = 885500 := by decide
  have b15 : branchPrice 22 8 15 (({} : Profile).add 15) 8507 (100*c4 23) = 885500 := by decide
  have b16 : branchPrice 22 7 16 (({} : Profile).add 16) 8507 (100*c4 23) = 885500 := by decide
  have b17 : branchPrice 22 6 17 (({} : Profile).add 17) 8507 (100*c4 23) = 885500 := by decide
  have b18 : branchPrice 22 5 18 (({} : Profile).add 18) 8507 (100*c4 23) = 885500 := by decide
  have b19 : branchPrice 22 4 19 (({} : Profile).add 19) 8507 (100*c4 23) = 885500 := by decide
  have b20 : branchPrice 22 3 20 (({} : Profile).add 20) 8507 (100*c4 23) = 885500 := by decide
  have b21 : branchPrice 22 2 21 (({} : Profile).add 21) 8507 (100*c4 23) = 885500 := by decide
  have b22 : branchPrice 22 1 22 (({} : Profile).add 22) 8507 (100*c4 23) = 885500 := by decide
  have b23 : branchPrice 22 0 23 (({} : Profile).add 23) 8507 (100*c4 23) = 885500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]
  decide

#print axioms floor_23_8507

theorem floor_21_7105 : floorPrice 21 7105 = 394725 := by
  rw [floorPrice_split 21 7105 (by decide)]
  change List.foldl min (100*c4 21) [branchPrice 20 20 1 (({} : Profile).add 1) 7105 (100*c4 21), branchPrice 20 19 2 (({} : Profile).add 2) 7105 (100*c4 21), branchPrice 20 18 3 (({} : Profile).add 3) 7105 (100*c4 21), branchPrice 20 17 4 (({} : Profile).add 4) 7105 (100*c4 21), branchPrice 20 16 5 (({} : Profile).add 5) 7105 (100*c4 21), branchPrice 20 15 6 (({} : Profile).add 6) 7105 (100*c4 21), branchPrice 20 14 7 (({} : Profile).add 7) 7105 (100*c4 21), branchPrice 20 13 8 (({} : Profile).add 8) 7105 (100*c4 21), branchPrice 20 12 9 (({} : Profile).add 9) 7105 (100*c4 21), branchPrice 20 11 10 (({} : Profile).add 10) 7105 (100*c4 21), branchPrice 20 10 11 (({} : Profile).add 11) 7105 (100*c4 21), branchPrice 20 9 12 (({} : Profile).add 12) 7105 (100*c4 21), branchPrice 20 8 13 (({} : Profile).add 13) 7105 (100*c4 21), branchPrice 20 7 14 (({} : Profile).add 14) 7105 (100*c4 21), branchPrice 20 6 15 (({} : Profile).add 15) 7105 (100*c4 21), branchPrice 20 5 16 (({} : Profile).add 16) 7105 (100*c4 21), branchPrice 20 4 17 (({} : Profile).add 17) 7105 (100*c4 21), branchPrice 20 3 18 (({} : Profile).add 18) 7105 (100*c4 21), branchPrice 20 2 19 (({} : Profile).add 19) 7105 (100*c4 21), branchPrice 20 1 20 (({} : Profile).add 20) 7105 (100*c4 21), branchPrice 20 0 21 (({} : Profile).add 21) 7105 (100*c4 21)] = 394725
  have b1 : branchPrice 20 20 1 (({} : Profile).add 1) 7105 (100*c4 21) = 598500 := by decide
  have b2 : branchPrice 20 19 2 (({} : Profile).add 2) 7105 (100*c4 21) = 503050 := by decide
  have b3 : branchPrice 20 18 3 (({} : Profile).add 3) 7105 (100*c4 21) = 432705 := by decide
  have b4 : branchPrice 20 17 4 (({} : Profile).add 4) 7105 (100*c4 21) = 405150 := by decide
  have b5 : branchPrice 20 16 5 (({} : Profile).add 5) 7105 (100*c4 21) = 395170 := by decide
  have b6 : branchPrice 20 15 6 (({} : Profile).add 6) 7105 (100*c4 21) = 394725 := by decide
  have b7 : branchPrice 20 14 7 (({} : Profile).add 7) 7105 (100*c4 21) = 403935 := by decide
  have b8 : branchPrice 20 13 8 (({} : Profile).add 8) 7105 (100*c4 21) = 419250 := by decide
  have b9 : branchPrice 20 12 9 (({} : Profile).add 9) 7105 (100*c4 21) = 441270 := by decide
  have b10 : branchPrice 20 11 10 (({} : Profile).add 10) 7105 (100*c4 21) = 474300 := by decide
  have b11 : branchPrice 20 10 11 (({} : Profile).add 11) 7105 (100*c4 21) = 515635 := by decide
  have b12 : branchPrice 20 9 12 (({} : Profile).add 12) 7105 (100*c4 21) = 565275 := by decide
  have b13 : branchPrice 20 8 13 (({} : Profile).add 13) 7105 (100*c4 21) = 598500 := by decide
  have b14 : branchPrice 20 7 14 (({} : Profile).add 14) 7105 (100*c4 21) = 598500 := by decide
  have b15 : branchPrice 20 6 15 (({} : Profile).add 15) 7105 (100*c4 21) = 598500 := by decide
  have b16 : branchPrice 20 5 16 (({} : Profile).add 16) 7105 (100*c4 21) = 598500 := by decide
  have b17 : branchPrice 20 4 17 (({} : Profile).add 17) 7105 (100*c4 21) = 598500 := by decide
  have b18 : branchPrice 20 3 18 (({} : Profile).add 18) 7105 (100*c4 21) = 598500 := by decide
  have b19 : branchPrice 20 2 19 (({} : Profile).add 19) 7105 (100*c4 21) = 598500 := by decide
  have b20 : branchPrice 20 1 20 (({} : Profile).add 20) 7105 (100*c4 21) = 598500 := by decide
  have b21 : branchPrice 20 0 21 (({} : Profile).add 21) 7105 (100*c4 21) = 598500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]
  decide

#print axioms floor_21_7105

theorem floor_20_5140 : floorPrice 20 5140 = 268100 := by
  rw [floorPrice_split 20 5140 (by decide)]
  change List.foldl min (100*c4 20) [branchPrice 19 19 1 (({} : Profile).add 1) 5140 (100*c4 20), branchPrice 19 18 2 (({} : Profile).add 2) 5140 (100*c4 20), branchPrice 19 17 3 (({} : Profile).add 3) 5140 (100*c4 20), branchPrice 19 16 4 (({} : Profile).add 4) 5140 (100*c4 20), branchPrice 19 15 5 (({} : Profile).add 5) 5140 (100*c4 20), branchPrice 19 14 6 (({} : Profile).add 6) 5140 (100*c4 20), branchPrice 19 13 7 (({} : Profile).add 7) 5140 (100*c4 20), branchPrice 19 12 8 (({} : Profile).add 8) 5140 (100*c4 20), branchPrice 19 11 9 (({} : Profile).add 9) 5140 (100*c4 20), branchPrice 19 10 10 (({} : Profile).add 10) 5140 (100*c4 20), branchPrice 19 9 11 (({} : Profile).add 11) 5140 (100*c4 20), branchPrice 19 8 12 (({} : Profile).add 12) 5140 (100*c4 20), branchPrice 19 7 13 (({} : Profile).add 13) 5140 (100*c4 20), branchPrice 19 6 14 (({} : Profile).add 14) 5140 (100*c4 20), branchPrice 19 5 15 (({} : Profile).add 15) 5140 (100*c4 20), branchPrice 19 4 16 (({} : Profile).add 16) 5140 (100*c4 20), branchPrice 19 3 17 (({} : Profile).add 17) 5140 (100*c4 20), branchPrice 19 2 18 (({} : Profile).add 18) 5140 (100*c4 20), branchPrice 19 1 19 (({} : Profile).add 19) 5140 (100*c4 20), branchPrice 19 0 20 (({} : Profile).add 20) 5140 (100*c4 20)] = 268100
  have b1 : branchPrice 19 19 1 (({} : Profile).add 1) 5140 (100*c4 20) = 484500 := by decide
  have b2 : branchPrice 19 18 2 (({} : Profile).add 2) 5140 (100*c4 20) = 387400 := by decide
  have b3 : branchPrice 19 17 3 (({} : Profile).add 3) 5140 (100*c4 20) = 327160 := by decide
  have b4 : branchPrice 19 16 4 (({} : Profile).add 4) 5140 (100*c4 20) = 282200 := by decide
  have b5 : branchPrice 19 15 5 (({} : Profile).add 5) 5140 (100*c4 20) = 268100 := by decide
  have b6 : branchPrice 19 14 6 (({} : Profile).add 6) 5140 (100*c4 20) = 270740 := by decide
  have b7 : branchPrice 19 13 7 (({} : Profile).add 7) 5140 (100*c4 20) = 277020 := by decide
  have b8 : branchPrice 19 12 8 (({} : Profile).add 8) 5140 (100*c4 20) = 287640 := by decide
  have b9 : branchPrice 19 11 9 (({} : Profile).add 9) 5140 (100*c4 20) = 305340 := by decide
  have b10 : branchPrice 19 10 10 (({} : Profile).add 10) 5140 (100*c4 20) = 328980 := by decide
  have b11 : branchPrice 19 9 11 (({} : Profile).add 11) 5140 (100*c4 20) = 358660 := by decide
  have b12 : branchPrice 19 8 12 (({} : Profile).add 12) 5140 (100*c4 20) = 396820 := by decide
  have b13 : branchPrice 19 7 13 (({} : Profile).add 13) 5140 (100*c4 20) = 442220 := by decide
  have b14 : branchPrice 19 6 14 (({} : Profile).add 14) 5140 (100*c4 20) = 484500 := by decide
  have b15 : branchPrice 19 5 15 (({} : Profile).add 15) 5140 (100*c4 20) = 484500 := by decide
  have b16 : branchPrice 19 4 16 (({} : Profile).add 16) 5140 (100*c4 20) = 484500 := by decide
  have b17 : branchPrice 19 3 17 (({} : Profile).add 17) 5140 (100*c4 20) = 484500 := by decide
  have b18 : branchPrice 19 2 18 (({} : Profile).add 18) 5140 (100*c4 20) = 484500 := by decide
  have b19 : branchPrice 19 1 19 (({} : Profile).add 19) 5140 (100*c4 20) = 484500 := by decide
  have b20 : branchPrice 19 0 20 (({} : Profile).add 20) 5140 (100*c4 20) = 484500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20]
  decide

#print axioms floor_20_5140

theorem floor_17_3740 : floorPrice 17 3740 = 136720 := by
  rw [floorPrice_split 17 3740 (by decide)]
  change List.foldl min (100*c4 17) [branchPrice 16 16 1 (({} : Profile).add 1) 3740 (100*c4 17), branchPrice 16 15 2 (({} : Profile).add 2) 3740 (100*c4 17), branchPrice 16 14 3 (({} : Profile).add 3) 3740 (100*c4 17), branchPrice 16 13 4 (({} : Profile).add 4) 3740 (100*c4 17), branchPrice 16 12 5 (({} : Profile).add 5) 3740 (100*c4 17), branchPrice 16 11 6 (({} : Profile).add 6) 3740 (100*c4 17), branchPrice 16 10 7 (({} : Profile).add 7) 3740 (100*c4 17), branchPrice 16 9 8 (({} : Profile).add 8) 3740 (100*c4 17), branchPrice 16 8 9 (({} : Profile).add 9) 3740 (100*c4 17), branchPrice 16 7 10 (({} : Profile).add 10) 3740 (100*c4 17), branchPrice 16 6 11 (({} : Profile).add 11) 3740 (100*c4 17), branchPrice 16 5 12 (({} : Profile).add 12) 3740 (100*c4 17), branchPrice 16 4 13 (({} : Profile).add 13) 3740 (100*c4 17), branchPrice 16 3 14 (({} : Profile).add 14) 3740 (100*c4 17), branchPrice 16 2 15 (({} : Profile).add 15) 3740 (100*c4 17), branchPrice 16 1 16 (({} : Profile).add 16) 3740 (100*c4 17), branchPrice 16 0 17 (({} : Profile).add 17) 3740 (100*c4 17)] = 136720
  have b1 : branchPrice 16 16 1 (({} : Profile).add 1) 3740 (100*c4 17) = 238000 := by decide
  have b2 : branchPrice 16 15 2 (({} : Profile).add 2) 3740 (100*c4 17) = 186720 := by decide
  have b3 : branchPrice 16 14 3 (({} : Profile).add 3) 3740 (100*c4 17) = 154340 := by decide
  have b4 : branchPrice 16 13 4 (({} : Profile).add 4) 3740 (100*c4 17) = 140960 := by decide
  have b5 : branchPrice 16 12 5 (({} : Profile).add 5) 3740 (100*c4 17) = 136720 := by decide
  have b6 : branchPrice 16 11 6 (({} : Profile).add 6) 3740 (100*c4 17) = 141000 := by decide
  have b7 : branchPrice 16 10 7 (({} : Profile).add 7) 3740 (100*c4 17) = 148620 := by decide
  have b8 : branchPrice 16 9 8 (({} : Profile).add 8) 3740 (100*c4 17) = 159980 := by decide
  have b9 : branchPrice 16 8 9 (({} : Profile).add 9) 3740 (100*c4 17) = 177020 := by decide
  have b10 : branchPrice 16 7 10 (({} : Profile).add 10) 3740 (100*c4 17) = 199000 := by decide
  have b11 : branchPrice 16 6 11 (({} : Profile).add 11) 3740 (100*c4 17) = 225720 := by decide
  have b12 : branchPrice 16 5 12 (({} : Profile).add 12) 3740 (100*c4 17) = 238000 := by decide
  have b13 : branchPrice 16 4 13 (({} : Profile).add 13) 3740 (100*c4 17) = 238000 := by decide
  have b14 : branchPrice 16 3 14 (({} : Profile).add 14) 3740 (100*c4 17) = 238000 := by decide
  have b15 : branchPrice 16 2 15 (({} : Profile).add 15) 3740 (100*c4 17) = 238000 := by decide
  have b16 : branchPrice 16 1 16 (({} : Profile).add 16) 3740 (100*c4 17) = 238000 := by decide
  have b17 : branchPrice 16 0 17 (({} : Profile).add 17) 3740 (100*c4 17) = 238000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17]
  decide

#print axioms floor_17_3740

theorem floor_16_3770 : floorPrice 16 3770 = 116080 := by
  rw [floorPrice_split 16 3770 (by decide)]
  change List.foldl min (100*c4 16) [branchPrice 15 15 1 (({} : Profile).add 1) 3770 (100*c4 16), branchPrice 15 14 2 (({} : Profile).add 2) 3770 (100*c4 16), branchPrice 15 13 3 (({} : Profile).add 3) 3770 (100*c4 16), branchPrice 15 12 4 (({} : Profile).add 4) 3770 (100*c4 16), branchPrice 15 11 5 (({} : Profile).add 5) 3770 (100*c4 16), branchPrice 15 10 6 (({} : Profile).add 6) 3770 (100*c4 16), branchPrice 15 9 7 (({} : Profile).add 7) 3770 (100*c4 16), branchPrice 15 8 8 (({} : Profile).add 8) 3770 (100*c4 16), branchPrice 15 7 9 (({} : Profile).add 9) 3770 (100*c4 16), branchPrice 15 6 10 (({} : Profile).add 10) 3770 (100*c4 16), branchPrice 15 5 11 (({} : Profile).add 11) 3770 (100*c4 16), branchPrice 15 4 12 (({} : Profile).add 12) 3770 (100*c4 16), branchPrice 15 3 13 (({} : Profile).add 13) 3770 (100*c4 16), branchPrice 15 2 14 (({} : Profile).add 14) 3770 (100*c4 16), branchPrice 15 1 15 (({} : Profile).add 15) 3770 (100*c4 16), branchPrice 15 0 16 (({} : Profile).add 16) 3770 (100*c4 16)] = 116080
  have b1 : branchPrice 15 15 1 (({} : Profile).add 1) 3770 (100*c4 16) = 182000 := by decide
  have b2 : branchPrice 15 14 2 (({} : Profile).add 2) 3770 (100*c4 16) = 142160 := by decide
  have b3 : branchPrice 15 13 3 (({} : Profile).add 3) 3770 (100*c4 16) = 124050 := by decide
  have b4 : branchPrice 15 12 4 (({} : Profile).add 4) 3770 (100*c4 16) = 116080 := by decide
  have b5 : branchPrice 15 11 5 (({} : Profile).add 5) 3770 (100*c4 16) = 118250 := by decide
  have b6 : branchPrice 15 10 6 (({} : Profile).add 6) 3770 (100*c4 16) = 123390 := by decide
  have b7 : branchPrice 15 9 7 (({} : Profile).add 7) 3770 (100*c4 16) = 132000 := by decide
  have b8 : branchPrice 15 8 8 (({} : Profile).add 8) 3770 (100*c4 16) = 146350 := by decide
  have b9 : branchPrice 15 7 9 (({} : Profile).add 9) 3770 (100*c4 16) = 165370 := by decide
  have b10 : branchPrice 15 6 10 (({} : Profile).add 10) 3770 (100*c4 16) = 182000 := by decide
  have b11 : branchPrice 15 5 11 (({} : Profile).add 11) 3770 (100*c4 16) = 182000 := by decide
  have b12 : branchPrice 15 4 12 (({} : Profile).add 12) 3770 (100*c4 16) = 182000 := by decide
  have b13 : branchPrice 15 3 13 (({} : Profile).add 13) 3770 (100*c4 16) = 182000 := by decide
  have b14 : branchPrice 15 2 14 (({} : Profile).add 14) 3770 (100*c4 16) = 182000 := by decide
  have b15 : branchPrice 15 1 15 (({} : Profile).add 15) 3770 (100*c4 16) = 182000 := by decide
  have b16 : branchPrice 15 0 16 (({} : Profile).add 16) 3770 (100*c4 16) = 182000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16]
  decide

#print axioms floor_16_3770

theorem floor_14_2626 : floorPrice 14 2626 = 61668 := by decide
#print axioms floor_14_2626
end StahlPrices
