import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_29_13772 : floorPrice 29 13772 = 1525640 := by
  rw [floorPrice_split 29 13772 (by decide)]
  change List.foldl min (100*c4 29) [branchPrice 28 28 1 (({} : Profile).add 1) 13772 (100*c4 29), branchPrice 28 27 2 (({} : Profile).add 2) 13772 (100*c4 29), branchPrice 28 26 3 (({} : Profile).add 3) 13772 (100*c4 29), branchPrice 28 25 4 (({} : Profile).add 4) 13772 (100*c4 29), branchPrice 28 24 5 (({} : Profile).add 5) 13772 (100*c4 29), branchPrice 28 23 6 (({} : Profile).add 6) 13772 (100*c4 29), branchPrice 28 22 7 (({} : Profile).add 7) 13772 (100*c4 29), branchPrice 28 21 8 (({} : Profile).add 8) 13772 (100*c4 29), branchPrice 28 20 9 (({} : Profile).add 9) 13772 (100*c4 29), branchPrice 28 19 10 (({} : Profile).add 10) 13772 (100*c4 29), branchPrice 28 18 11 (({} : Profile).add 11) 13772 (100*c4 29), branchPrice 28 17 12 (({} : Profile).add 12) 13772 (100*c4 29), branchPrice 28 16 13 (({} : Profile).add 13) 13772 (100*c4 29), branchPrice 28 15 14 (({} : Profile).add 14) 13772 (100*c4 29), branchPrice 28 14 15 (({} : Profile).add 15) 13772 (100*c4 29), branchPrice 28 13 16 (({} : Profile).add 16) 13772 (100*c4 29), branchPrice 28 12 17 (({} : Profile).add 17) 13772 (100*c4 29), branchPrice 28 11 18 (({} : Profile).add 18) 13772 (100*c4 29), branchPrice 28 10 19 (({} : Profile).add 19) 13772 (100*c4 29), branchPrice 28 9 20 (({} : Profile).add 20) 13772 (100*c4 29), branchPrice 28 8 21 (({} : Profile).add 21) 13772 (100*c4 29), branchPrice 28 7 22 (({} : Profile).add 22) 13772 (100*c4 29), branchPrice 28 6 23 (({} : Profile).add 23) 13772 (100*c4 29), branchPrice 28 5 24 (({} : Profile).add 24) 13772 (100*c4 29), branchPrice 28 4 25 (({} : Profile).add 25) 13772 (100*c4 29), branchPrice 28 3 26 (({} : Profile).add 26) 13772 (100*c4 29), branchPrice 28 2 27 (({} : Profile).add 27) 13772 (100*c4 29), branchPrice 28 1 28 (({} : Profile).add 28) 13772 (100*c4 29), branchPrice 28 0 29 (({} : Profile).add 29) 13772 (100*c4 29)] = 1525640
  have b1 : branchPrice 28 28 1 (({} : Profile).add 1) 13772 (100*c4 29) = 2375100 := by decide
  have b2 : branchPrice 28 27 2 (({} : Profile).add 2) 13772 (100*c4 29) = 2085608 := by decide
  have b3 : branchPrice 28 26 3 (({} : Profile).add 3) 13772 (100*c4 29) = 1859816 := by decide
  have b4 : branchPrice 28 25 4 (({} : Profile).add 4) 13772 (100*c4 29) = 1698424 := by decide
  have b5 : branchPrice 28 24 5 (({} : Profile).add 5) 13772 (100*c4 29) = 1583732 := by decide
  have b6 : branchPrice 28 23 6 (({} : Profile).add 6) 13772 (100*c4 29) = 1525640 := by decide
  have b7 : branchPrice 28 22 7 (({} : Profile).add 7) 13772 (100*c4 29) = 1529812 := by decide
  have b8 : branchPrice 28 21 8 (({} : Profile).add 8) 13772 (100*c4 29) = 1527652 := by decide
  have b9 : branchPrice 28 20 9 (({} : Profile).add 9) 13772 (100*c4 29) = 1545396 := by decide
  have b10 : branchPrice 28 19 10 (({} : Profile).add 10) 13772 (100*c4 29) = 1574112 := by decide
  have b11 : branchPrice 28 18 11 (({} : Profile).add 11) 13772 (100*c4 29) = 1614800 := by decide
  have b12 : branchPrice 28 17 12 (({} : Profile).add 12) 13772 (100*c4 29) = 1675832 := by decide
  have b13 : branchPrice 28 16 13 (({} : Profile).add 13) 13772 (100*c4 29) = 1751236 := by decide
  have b14 : branchPrice 28 15 14 (({} : Profile).add 14) 13772 (100*c4 29) = 1841412 := by decide
  have b15 : branchPrice 28 14 15 (({} : Profile).add 15) 13772 (100*c4 29) = 1954132 := by decide
  have b16 : branchPrice 28 13 16 (({} : Profile).add 16) 13772 (100*c4 29) = 2083624 := by decide
  have b17 : branchPrice 28 12 17 (({} : Profile).add 17) 13772 (100*c4 29) = 2229688 := by decide
  have b18 : branchPrice 28 11 18 (({} : Profile).add 18) 13772 (100*c4 29) = 2375100 := by decide
  have b19 : branchPrice 28 10 19 (({} : Profile).add 19) 13772 (100*c4 29) = 2375100 := by decide
  have b20 : branchPrice 28 9 20 (({} : Profile).add 20) 13772 (100*c4 29) = 2375100 := by decide
  have b21 : branchPrice 28 8 21 (({} : Profile).add 21) 13772 (100*c4 29) = 2375100 := by decide
  have b22 : branchPrice 28 7 22 (({} : Profile).add 22) 13772 (100*c4 29) = 2375100 := by decide
  have b23 : branchPrice 28 6 23 (({} : Profile).add 23) 13772 (100*c4 29) = 2375100 := by decide
  have b24 : branchPrice 28 5 24 (({} : Profile).add 24) 13772 (100*c4 29) = 2375100 := by decide
  have b25 : branchPrice 28 4 25 (({} : Profile).add 25) 13772 (100*c4 29) = 2375100 := by decide
  have b26 : branchPrice 28 3 26 (({} : Profile).add 26) 13772 (100*c4 29) = 2375100 := by decide
  have b27 : branchPrice 28 2 27 (({} : Profile).add 27) 13772 (100*c4 29) = 2375100 := by decide
  have b28 : branchPrice 28 1 28 (({} : Profile).add 28) 13772 (100*c4 29) = 2375100 := by decide
  have b29 : branchPrice 28 0 29 (({} : Profile).add 29) 13772 (100*c4 29) = 2375100 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29]
  decide

#print axioms floor_29_13772

theorem floor_18_4137 : floorPrice 18 4137 = 172384 := by
  rw [floorPrice_split 18 4137 (by decide)]
  change List.foldl min (100*c4 18) [branchPrice 17 17 1 (({} : Profile).add 1) 4137 (100*c4 18), branchPrice 17 16 2 (({} : Profile).add 2) 4137 (100*c4 18), branchPrice 17 15 3 (({} : Profile).add 3) 4137 (100*c4 18), branchPrice 17 14 4 (({} : Profile).add 4) 4137 (100*c4 18), branchPrice 17 13 5 (({} : Profile).add 5) 4137 (100*c4 18), branchPrice 17 12 6 (({} : Profile).add 6) 4137 (100*c4 18), branchPrice 17 11 7 (({} : Profile).add 7) 4137 (100*c4 18), branchPrice 17 10 8 (({} : Profile).add 8) 4137 (100*c4 18), branchPrice 17 9 9 (({} : Profile).add 9) 4137 (100*c4 18), branchPrice 17 8 10 (({} : Profile).add 10) 4137 (100*c4 18), branchPrice 17 7 11 (({} : Profile).add 11) 4137 (100*c4 18), branchPrice 17 6 12 (({} : Profile).add 12) 4137 (100*c4 18), branchPrice 17 5 13 (({} : Profile).add 13) 4137 (100*c4 18), branchPrice 17 4 14 (({} : Profile).add 14) 4137 (100*c4 18), branchPrice 17 3 15 (({} : Profile).add 15) 4137 (100*c4 18), branchPrice 17 2 16 (({} : Profile).add 16) 4137 (100*c4 18), branchPrice 17 1 17 (({} : Profile).add 17) 4137 (100*c4 18), branchPrice 17 0 18 (({} : Profile).add 18) 4137 (100*c4 18)] = 172384
  have b1 : branchPrice 17 17 1 (({} : Profile).add 1) 4137 (100*c4 18) = 306000 := by decide
  have b2 : branchPrice 17 16 2 (({} : Profile).add 2) 4137 (100*c4 18) = 238833 := by decide
  have b3 : branchPrice 17 15 3 (({} : Profile).add 3) 4137 (100*c4 18) = 195966 := by decide
  have b4 : branchPrice 17 14 4 (({} : Profile).add 4) 4137 (100*c4 18) = 180225 := by decide
  have b5 : branchPrice 17 13 5 (({} : Profile).add 5) 4137 (100*c4 18) = 172384 := by decide
  have b6 : branchPrice 17 12 6 (({} : Profile).add 6) 4137 (100*c4 18) = 174921 := by decide
  have b7 : branchPrice 17 11 7 (({} : Profile).add 7) 4137 (100*c4 18) = 182532 := by decide
  have b8 : branchPrice 17 10 8 (({} : Profile).add 8) 4137 (100*c4 18) = 194280 := by decide
  have b9 : branchPrice 17 9 9 (({} : Profile).add 9) 4137 (100*c4 18) = 210465 := by decide
  have b10 : branchPrice 17 8 10 (({} : Profile).add 10) 4137 (100*c4 18) = 233124 := by decide
  have b11 : branchPrice 17 7 11 (({} : Profile).add 11) 4137 (100*c4 18) = 261420 := by decide
  have b12 : branchPrice 17 6 12 (({} : Profile).add 12) 4137 (100*c4 18) = 295053 := by decide
  have b13 : branchPrice 17 5 13 (({} : Profile).add 13) 4137 (100*c4 18) = 306000 := by decide
  have b14 : branchPrice 17 4 14 (({} : Profile).add 14) 4137 (100*c4 18) = 306000 := by decide
  have b15 : branchPrice 17 3 15 (({} : Profile).add 15) 4137 (100*c4 18) = 306000 := by decide
  have b16 : branchPrice 17 2 16 (({} : Profile).add 16) 4137 (100*c4 18) = 306000 := by decide
  have b17 : branchPrice 17 1 17 (({} : Profile).add 17) 4137 (100*c4 18) = 306000 := by decide
  have b18 : branchPrice 17 0 18 (({} : Profile).add 18) 4137 (100*c4 18) = 306000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18]
  decide

#print axioms floor_18_4137

theorem floor_16_3553 : floorPrice 16 3553 = 110872 := by
  rw [floorPrice_split 16 3553 (by decide)]
  change List.foldl min (100*c4 16) [branchPrice 15 15 1 (({} : Profile).add 1) 3553 (100*c4 16), branchPrice 15 14 2 (({} : Profile).add 2) 3553 (100*c4 16), branchPrice 15 13 3 (({} : Profile).add 3) 3553 (100*c4 16), branchPrice 15 12 4 (({} : Profile).add 4) 3553 (100*c4 16), branchPrice 15 11 5 (({} : Profile).add 5) 3553 (100*c4 16), branchPrice 15 10 6 (({} : Profile).add 6) 3553 (100*c4 16), branchPrice 15 9 7 (({} : Profile).add 7) 3553 (100*c4 16), branchPrice 15 8 8 (({} : Profile).add 8) 3553 (100*c4 16), branchPrice 15 7 9 (({} : Profile).add 9) 3553 (100*c4 16), branchPrice 15 6 10 (({} : Profile).add 10) 3553 (100*c4 16), branchPrice 15 5 11 (({} : Profile).add 11) 3553 (100*c4 16), branchPrice 15 4 12 (({} : Profile).add 12) 3553 (100*c4 16), branchPrice 15 3 13 (({} : Profile).add 13) 3553 (100*c4 16), branchPrice 15 2 14 (({} : Profile).add 14) 3553 (100*c4 16), branchPrice 15 1 15 (({} : Profile).add 15) 3553 (100*c4 16), branchPrice 15 0 16 (({} : Profile).add 16) 3553 (100*c4 16)] = 110872
  have b1 : branchPrice 15 15 1 (({} : Profile).add 1) 3553 (100*c4 16) = 182000 := by decide
  have b2 : branchPrice 15 14 2 (({} : Profile).add 2) 3553 (100*c4 16) = 140424 := by decide
  have b3 : branchPrice 15 13 3 (({} : Profile).add 3) 3553 (100*c4 16) = 120795 := by decide
  have b4 : branchPrice 15 12 4 (({} : Profile).add 4) 3553 (100*c4 16) = 110872 := by decide
  have b5 : branchPrice 15 11 5 (({} : Profile).add 5) 3553 (100*c4 16) = 112825 := by decide
  have b6 : branchPrice 15 10 6 (({} : Profile).add 6) 3553 (100*c4 16) = 117531 := by decide
  have b7 : branchPrice 15 9 7 (({} : Profile).add 7) 3553 (100*c4 16) = 125490 := by decide
  have b8 : branchPrice 15 8 8 (({} : Profile).add 8) 3553 (100*c4 16) = 138755 := by decide
  have b9 : branchPrice 15 7 9 (({} : Profile).add 9) 3553 (100*c4 16) = 156473 := by decide
  have b10 : branchPrice 15 6 10 (({} : Profile).add 10) 3553 (100*c4 16) = 178544 := by decide
  have b11 : branchPrice 15 5 11 (({} : Profile).add 11) 3553 (100*c4 16) = 182000 := by decide
  have b12 : branchPrice 15 4 12 (({} : Profile).add 12) 3553 (100*c4 16) = 182000 := by decide
  have b13 : branchPrice 15 3 13 (({} : Profile).add 13) 3553 (100*c4 16) = 182000 := by decide
  have b14 : branchPrice 15 2 14 (({} : Profile).add 14) 3553 (100*c4 16) = 182000 := by decide
  have b15 : branchPrice 15 1 15 (({} : Profile).add 15) 3553 (100*c4 16) = 182000 := by decide
  have b16 : branchPrice 15 0 16 (({} : Profile).add 16) 3553 (100*c4 16) = 182000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16]
  decide

#print axioms floor_16_3553

theorem floor_13_2624 : floorPrice 13 2624 = 50160 := by decide
#print axioms floor_13_2624
end StahlPrices
