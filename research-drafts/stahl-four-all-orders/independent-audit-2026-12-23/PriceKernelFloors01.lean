import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_30_14556 : floorPrice 30 14556 = 1739700 := by
  rw [floorPrice_split 30 14556 (by decide)]
  change List.foldl min (100*c4 30) [branchPrice 29 29 1 (({} : Profile).add 1) 14556 (100*c4 30), branchPrice 29 28 2 (({} : Profile).add 2) 14556 (100*c4 30), branchPrice 29 27 3 (({} : Profile).add 3) 14556 (100*c4 30), branchPrice 29 26 4 (({} : Profile).add 4) 14556 (100*c4 30), branchPrice 29 25 5 (({} : Profile).add 5) 14556 (100*c4 30), branchPrice 29 24 6 (({} : Profile).add 6) 14556 (100*c4 30), branchPrice 29 23 7 (({} : Profile).add 7) 14556 (100*c4 30), branchPrice 29 22 8 (({} : Profile).add 8) 14556 (100*c4 30), branchPrice 29 21 9 (({} : Profile).add 9) 14556 (100*c4 30), branchPrice 29 20 10 (({} : Profile).add 10) 14556 (100*c4 30), branchPrice 29 19 11 (({} : Profile).add 11) 14556 (100*c4 30), branchPrice 29 18 12 (({} : Profile).add 12) 14556 (100*c4 30), branchPrice 29 17 13 (({} : Profile).add 13) 14556 (100*c4 30), branchPrice 29 16 14 (({} : Profile).add 14) 14556 (100*c4 30), branchPrice 29 15 15 (({} : Profile).add 15) 14556 (100*c4 30), branchPrice 29 14 16 (({} : Profile).add 16) 14556 (100*c4 30), branchPrice 29 13 17 (({} : Profile).add 17) 14556 (100*c4 30), branchPrice 29 12 18 (({} : Profile).add 18) 14556 (100*c4 30), branchPrice 29 11 19 (({} : Profile).add 19) 14556 (100*c4 30), branchPrice 29 10 20 (({} : Profile).add 20) 14556 (100*c4 30), branchPrice 29 9 21 (({} : Profile).add 21) 14556 (100*c4 30), branchPrice 29 8 22 (({} : Profile).add 22) 14556 (100*c4 30), branchPrice 29 7 23 (({} : Profile).add 23) 14556 (100*c4 30), branchPrice 29 6 24 (({} : Profile).add 24) 14556 (100*c4 30), branchPrice 29 5 25 (({} : Profile).add 25) 14556 (100*c4 30), branchPrice 29 4 26 (({} : Profile).add 26) 14556 (100*c4 30), branchPrice 29 3 27 (({} : Profile).add 27) 14556 (100*c4 30), branchPrice 29 2 28 (({} : Profile).add 28) 14556 (100*c4 30), branchPrice 29 1 29 (({} : Profile).add 29) 14556 (100*c4 30), branchPrice 29 0 30 (({} : Profile).add 30) 14556 (100*c4 30)] = 1739700
  have b1 : branchPrice 29 29 1 (({} : Profile).add 1) 14556 (100*c4 30) = 2740500 := by decide
  have b2 : branchPrice 29 28 2 (({} : Profile).add 2) 14556 (100*c4 30) = 2402340 := by decide
  have b3 : branchPrice 29 27 3 (({} : Profile).add 3) 14556 (100*c4 30) = 2137680 := by decide
  have b4 : branchPrice 29 26 4 (({} : Profile).add 4) 14556 (100*c4 30) = 1969908 := by decide
  have b5 : branchPrice 29 25 5 (({} : Profile).add 5) 14556 (100*c4 30) = 1810860 := by decide
  have b6 : branchPrice 29 24 6 (({} : Profile).add 6) 14556 (100*c4 30) = 1739700 := by decide
  have b7 : branchPrice 29 23 7 (({} : Profile).add 7) 14556 (100*c4 30) = 1743456 := by decide
  have b8 : branchPrice 29 22 8 (({} : Profile).add 8) 14556 (100*c4 30) = 1740088 := by decide
  have b9 : branchPrice 29 21 9 (({} : Profile).add 9) 14556 (100*c4 30) = 1749744 := by decide
  have b10 : branchPrice 29 20 10 (({} : Profile).add 10) 14556 (100*c4 30) = 1778712 := by decide
  have b11 : branchPrice 29 19 11 (({} : Profile).add 11) 14556 (100*c4 30) = 1820136 := by decide
  have b12 : branchPrice 29 18 12 (({} : Profile).add 12) 14556 (100*c4 30) = 1874916 := by decide
  have b13 : branchPrice 29 17 13 (({} : Profile).add 13) 14556 (100*c4 30) = 1951608 := by decide
  have b14 : branchPrice 29 16 14 (({} : Profile).add 14) 14556 (100*c4 30) = 2044056 := by decide
  have b15 : branchPrice 29 15 15 (({} : Profile).add 15) 14556 (100*c4 30) = 2152560 := by decide
  have b16 : branchPrice 29 14 16 (({} : Profile).add 16) 14556 (100*c4 30) = 2285176 := by decide
  have b17 : branchPrice 29 13 17 (({} : Profile).add 17) 14556 (100*c4 30) = 2435848 := by decide
  have b18 : branchPrice 29 12 18 (({} : Profile).add 18) 14556 (100*c4 30) = 2604240 := by decide
  have b19 : branchPrice 29 11 19 (({} : Profile).add 19) 14556 (100*c4 30) = 2740500 := by decide
  have b20 : branchPrice 29 10 20 (({} : Profile).add 20) 14556 (100*c4 30) = 2740500 := by decide
  have b21 : branchPrice 29 9 21 (({} : Profile).add 21) 14556 (100*c4 30) = 2740500 := by decide
  have b22 : branchPrice 29 8 22 (({} : Profile).add 22) 14556 (100*c4 30) = 2740500 := by decide
  have b23 : branchPrice 29 7 23 (({} : Profile).add 23) 14556 (100*c4 30) = 2740500 := by decide
  have b24 : branchPrice 29 6 24 (({} : Profile).add 24) 14556 (100*c4 30) = 2740500 := by decide
  have b25 : branchPrice 29 5 25 (({} : Profile).add 25) 14556 (100*c4 30) = 2740500 := by decide
  have b26 : branchPrice 29 4 26 (({} : Profile).add 26) 14556 (100*c4 30) = 2740500 := by decide
  have b27 : branchPrice 29 3 27 (({} : Profile).add 27) 14556 (100*c4 30) = 2740500 := by decide
  have b28 : branchPrice 29 2 28 (({} : Profile).add 28) 14556 (100*c4 30) = 2740500 := by decide
  have b29 : branchPrice 29 1 29 (({} : Profile).add 29) 14556 (100*c4 30) = 2740500 := by decide
  have b30 : branchPrice 29 0 30 (({} : Profile).add 30) 14556 (100*c4 30) = 2740500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30]
  decide

#print axioms floor_30_14556
end StahlPrices
