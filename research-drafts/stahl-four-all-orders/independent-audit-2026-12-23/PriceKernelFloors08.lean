import PriceKernelBase
namespace StahlPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem floor_24_7018 : floorPrice 24 7018 = 550680 := by
  rw [floorPrice_split 24 7018 (by decide)]
  change List.foldl min (100*c4 24) [branchPrice 23 23 1 (({} : Profile).add 1) 7018 (100*c4 24), branchPrice 23 22 2 (({} : Profile).add 2) 7018 (100*c4 24), branchPrice 23 21 3 (({} : Profile).add 3) 7018 (100*c4 24), branchPrice 23 20 4 (({} : Profile).add 4) 7018 (100*c4 24), branchPrice 23 19 5 (({} : Profile).add 5) 7018 (100*c4 24), branchPrice 23 18 6 (({} : Profile).add 6) 7018 (100*c4 24), branchPrice 23 17 7 (({} : Profile).add 7) 7018 (100*c4 24), branchPrice 23 16 8 (({} : Profile).add 8) 7018 (100*c4 24), branchPrice 23 15 9 (({} : Profile).add 9) 7018 (100*c4 24), branchPrice 23 14 10 (({} : Profile).add 10) 7018 (100*c4 24), branchPrice 23 13 11 (({} : Profile).add 11) 7018 (100*c4 24), branchPrice 23 12 12 (({} : Profile).add 12) 7018 (100*c4 24), branchPrice 23 11 13 (({} : Profile).add 13) 7018 (100*c4 24), branchPrice 23 10 14 (({} : Profile).add 14) 7018 (100*c4 24), branchPrice 23 9 15 (({} : Profile).add 15) 7018 (100*c4 24), branchPrice 23 8 16 (({} : Profile).add 16) 7018 (100*c4 24), branchPrice 23 7 17 (({} : Profile).add 17) 7018 (100*c4 24), branchPrice 23 6 18 (({} : Profile).add 18) 7018 (100*c4 24), branchPrice 23 5 19 (({} : Profile).add 19) 7018 (100*c4 24), branchPrice 23 4 20 (({} : Profile).add 20) 7018 (100*c4 24), branchPrice 23 3 21 (({} : Profile).add 21) 7018 (100*c4 24), branchPrice 23 2 22 (({} : Profile).add 22) 7018 (100*c4 24), branchPrice 23 1 23 (({} : Profile).add 23) 7018 (100*c4 24), branchPrice 23 0 24 (({} : Profile).add 24) 7018 (100*c4 24)] = 550680
  have b1 : branchPrice 23 23 1 (({} : Profile).add 1) 7018 (100*c4 24) = 1062600 := by decide
  have b2 : branchPrice 23 22 2 (({} : Profile).add 2) 7018 (100*c4 24) = 876216 := by decide
  have b3 : branchPrice 23 21 3 (({} : Profile).add 3) 7018 (100*c4 24) = 735432 := by decide
  have b4 : branchPrice 23 20 4 (({} : Profile).add 4) 7018 (100*c4 24) = 636648 := by decide
  have b5 : branchPrice 23 19 5 (({} : Profile).add 5) 7018 (100*c4 24) = 585328 := by decide
  have b6 : branchPrice 23 18 6 (({} : Profile).add 6) 7018 (100*c4 24) = 550680 := by decide
  have b7 : branchPrice 23 17 7 (({} : Profile).add 7) 7018 (100*c4 24) = 554098 := by decide
  have b8 : branchPrice 23 16 8 (({} : Profile).add 8) 7018 (100*c4 24) = 562134 := by decide
  have b9 : branchPrice 23 15 9 (({} : Profile).add 9) 7018 (100*c4 24) = 575688 := by decide
  have b10 : branchPrice 23 14 10 (({} : Profile).add 10) 7018 (100*c4 24) = 598278 := by decide
  have b11 : branchPrice 23 13 11 (({} : Profile).add 11) 7018 (100*c4 24) = 628386 := by decide
  have b12 : branchPrice 23 12 12 (({} : Profile).add 12) 7018 (100*c4 24) = 666312 := by decide
  have b13 : branchPrice 23 11 13 (({} : Profile).add 13) 7018 (100*c4 24) = 715074 := by decide
  have b14 : branchPrice 23 10 14 (({} : Profile).add 14) 7018 (100*c4 24) = 773254 := by decide
  have b15 : branchPrice 23 9 15 (({} : Profile).add 15) 7018 (100*c4 24) = 840552 := by decide
  have b16 : branchPrice 23 8 16 (({} : Profile).add 16) 7018 (100*c4 24) = 920086 := by decide
  have b17 : branchPrice 23 7 17 (({} : Profile).add 17) 7018 (100*c4 24) = 1009938 := by decide
  have b18 : branchPrice 23 6 18 (({} : Profile).add 18) 7018 (100*c4 24) = 1062600 := by decide
  have b19 : branchPrice 23 5 19 (({} : Profile).add 19) 7018 (100*c4 24) = 1062600 := by decide
  have b20 : branchPrice 23 4 20 (({} : Profile).add 20) 7018 (100*c4 24) = 1062600 := by decide
  have b21 : branchPrice 23 3 21 (({} : Profile).add 21) 7018 (100*c4 24) = 1062600 := by decide
  have b22 : branchPrice 23 2 22 (({} : Profile).add 22) 7018 (100*c4 24) = 1062600 := by decide
  have b23 : branchPrice 23 1 23 (({} : Profile).add 23) 7018 (100*c4 24) = 1062600 := by decide
  have b24 : branchPrice 23 0 24 (({} : Profile).add 24) 7018 (100*c4 24) = 1062600 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24]
  decide

#print axioms floor_24_7018

theorem floor_24_9424 : floorPrice 24 9424 = 695040 := by
  rw [floorPrice_split 24 9424 (by decide)]
  change List.foldl min (100*c4 24) [branchPrice 23 23 1 (({} : Profile).add 1) 9424 (100*c4 24), branchPrice 23 22 2 (({} : Profile).add 2) 9424 (100*c4 24), branchPrice 23 21 3 (({} : Profile).add 3) 9424 (100*c4 24), branchPrice 23 20 4 (({} : Profile).add 4) 9424 (100*c4 24), branchPrice 23 19 5 (({} : Profile).add 5) 9424 (100*c4 24), branchPrice 23 18 6 (({} : Profile).add 6) 9424 (100*c4 24), branchPrice 23 17 7 (({} : Profile).add 7) 9424 (100*c4 24), branchPrice 23 16 8 (({} : Profile).add 8) 9424 (100*c4 24), branchPrice 23 15 9 (({} : Profile).add 9) 9424 (100*c4 24), branchPrice 23 14 10 (({} : Profile).add 10) 9424 (100*c4 24), branchPrice 23 13 11 (({} : Profile).add 11) 9424 (100*c4 24), branchPrice 23 12 12 (({} : Profile).add 12) 9424 (100*c4 24), branchPrice 23 11 13 (({} : Profile).add 13) 9424 (100*c4 24), branchPrice 23 10 14 (({} : Profile).add 14) 9424 (100*c4 24), branchPrice 23 9 15 (({} : Profile).add 15) 9424 (100*c4 24), branchPrice 23 8 16 (({} : Profile).add 16) 9424 (100*c4 24), branchPrice 23 7 17 (({} : Profile).add 17) 9424 (100*c4 24), branchPrice 23 6 18 (({} : Profile).add 18) 9424 (100*c4 24), branchPrice 23 5 19 (({} : Profile).add 19) 9424 (100*c4 24), branchPrice 23 4 20 (({} : Profile).add 20) 9424 (100*c4 24), branchPrice 23 3 21 (({} : Profile).add 21) 9424 (100*c4 24), branchPrice 23 2 22 (({} : Profile).add 22) 9424 (100*c4 24), branchPrice 23 1 23 (({} : Profile).add 23) 9424 (100*c4 24), branchPrice 23 0 24 (({} : Profile).add 24) 9424 (100*c4 24)] = 695040
  have b1 : branchPrice 23 23 1 (({} : Profile).add 1) 9424 (100*c4 24) = 1062600 := by decide
  have b2 : branchPrice 23 22 2 (({} : Profile).add 2) 9424 (100*c4 24) = 905088 := by decide
  have b3 : branchPrice 23 21 3 (({} : Profile).add 3) 9424 (100*c4 24) = 793176 := by decide
  have b4 : branchPrice 23 20 4 (({} : Profile).add 4) 9424 (100*c4 24) = 723264 := by decide
  have b5 : branchPrice 23 19 5 (({} : Profile).add 5) 9424 (100*c4 24) = 696004 := by decide
  have b6 : branchPrice 23 18 6 (({} : Profile).add 6) 9424 (100*c4 24) = 695040 := by decide
  have b7 : branchPrice 23 17 7 (({} : Profile).add 7) 9424 (100*c4 24) = 700864 := by decide
  have b8 : branchPrice 23 16 8 (({} : Profile).add 8) 9424 (100*c4 24) = 713712 := by decide
  have b9 : branchPrice 23 15 9 (({} : Profile).add 9) 9424 (100*c4 24) = 734484 := by decide
  have b10 : branchPrice 23 14 10 (({} : Profile).add 10) 9424 (100*c4 24) = 769104 := by decide
  have b11 : branchPrice 23 13 11 (({} : Profile).add 11) 9424 (100*c4 24) = 813648 := by decide
  have b12 : branchPrice 23 12 12 (({} : Profile).add 12) 9424 (100*c4 24) = 868416 := by decide
  have b13 : branchPrice 23 11 13 (({} : Profile).add 13) 9424 (100*c4 24) = 938832 := by decide
  have b14 : branchPrice 23 10 14 (({} : Profile).add 14) 9424 (100*c4 24) = 1020576 := by decide
  have b15 : branchPrice 23 9 15 (({} : Profile).add 15) 9424 (100*c4 24) = 1062600 := by decide
  have b16 : branchPrice 23 8 16 (({} : Profile).add 16) 9424 (100*c4 24) = 1062600 := by decide
  have b17 : branchPrice 23 7 17 (({} : Profile).add 17) 9424 (100*c4 24) = 1062600 := by decide
  have b18 : branchPrice 23 6 18 (({} : Profile).add 18) 9424 (100*c4 24) = 1062600 := by decide
  have b19 : branchPrice 23 5 19 (({} : Profile).add 19) 9424 (100*c4 24) = 1062600 := by decide
  have b20 : branchPrice 23 4 20 (({} : Profile).add 20) 9424 (100*c4 24) = 1062600 := by decide
  have b21 : branchPrice 23 3 21 (({} : Profile).add 21) 9424 (100*c4 24) = 1062600 := by decide
  have b22 : branchPrice 23 2 22 (({} : Profile).add 22) 9424 (100*c4 24) = 1062600 := by decide
  have b23 : branchPrice 23 1 23 (({} : Profile).add 23) 9424 (100*c4 24) = 1062600 := by decide
  have b24 : branchPrice 23 0 24 (({} : Profile).add 24) 9424 (100*c4 24) = 1062600 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24]
  decide

#print axioms floor_24_9424

theorem floor_21_5800 : floorPrice 21 5800 = 336000 := by
  rw [floorPrice_split 21 5800 (by decide)]
  change List.foldl min (100*c4 21) [branchPrice 20 20 1 (({} : Profile).add 1) 5800 (100*c4 21), branchPrice 20 19 2 (({} : Profile).add 2) 5800 (100*c4 21), branchPrice 20 18 3 (({} : Profile).add 3) 5800 (100*c4 21), branchPrice 20 17 4 (({} : Profile).add 4) 5800 (100*c4 21), branchPrice 20 16 5 (({} : Profile).add 5) 5800 (100*c4 21), branchPrice 20 15 6 (({} : Profile).add 6) 5800 (100*c4 21), branchPrice 20 14 7 (({} : Profile).add 7) 5800 (100*c4 21), branchPrice 20 13 8 (({} : Profile).add 8) 5800 (100*c4 21), branchPrice 20 12 9 (({} : Profile).add 9) 5800 (100*c4 21), branchPrice 20 11 10 (({} : Profile).add 10) 5800 (100*c4 21), branchPrice 20 10 11 (({} : Profile).add 11) 5800 (100*c4 21), branchPrice 20 9 12 (({} : Profile).add 12) 5800 (100*c4 21), branchPrice 20 8 13 (({} : Profile).add 13) 5800 (100*c4 21), branchPrice 20 7 14 (({} : Profile).add 14) 5800 (100*c4 21), branchPrice 20 6 15 (({} : Profile).add 15) 5800 (100*c4 21), branchPrice 20 5 16 (({} : Profile).add 16) 5800 (100*c4 21), branchPrice 20 4 17 (({} : Profile).add 17) 5800 (100*c4 21), branchPrice 20 3 18 (({} : Profile).add 18) 5800 (100*c4 21), branchPrice 20 2 19 (({} : Profile).add 19) 5800 (100*c4 21), branchPrice 20 1 20 (({} : Profile).add 20) 5800 (100*c4 21), branchPrice 20 0 21 (({} : Profile).add 21) 5800 (100*c4 21)] = 336000
  have b1 : branchPrice 20 20 1 (({} : Profile).add 1) 5800 (100*c4 21) = 598500 := by decide
  have b2 : branchPrice 20 19 2 (({} : Profile).add 2) 5800 (100*c4 21) = 490000 := by decide
  have b3 : branchPrice 20 18 3 (({} : Profile).add 3) 5800 (100*c4 21) = 405300 := by decide
  have b4 : branchPrice 20 17 4 (({} : Profile).add 4) 5800 (100*c4 21) = 366000 := by decide
  have b5 : branchPrice 20 16 5 (({} : Profile).add 5) 5800 (100*c4 21) = 344500 := by decide
  have b6 : branchPrice 20 15 6 (({} : Profile).add 6) 5800 (100*c4 21) = 336000 := by decide
  have b7 : branchPrice 20 14 7 (({} : Profile).add 7) 5800 (100*c4 21) = 342600 := by decide
  have b8 : branchPrice 20 13 8 (({} : Profile).add 8) 5800 (100*c4 21) = 354000 := by decide
  have b9 : branchPrice 20 12 9 (({} : Profile).add 9) 5800 (100*c4 21) = 370800 := by decide
  have b10 : branchPrice 20 11 10 (({} : Profile).add 10) 5800 (100*c4 21) = 396000 := by decide
  have b11 : branchPrice 20 10 11 (({} : Profile).add 11) 5800 (100*c4 21) = 428200 := by decide
  have b12 : branchPrice 20 9 12 (({} : Profile).add 12) 5800 (100*c4 21) = 467400 := by decide
  have b13 : branchPrice 20 8 13 (({} : Profile).add 13) 5800 (100*c4 21) = 516400 := by decide
  have b14 : branchPrice 20 7 14 (({} : Profile).add 14) 5800 (100*c4 21) = 573600 := by decide
  have b15 : branchPrice 20 6 15 (({} : Profile).add 15) 5800 (100*c4 21) = 598500 := by decide
  have b16 : branchPrice 20 5 16 (({} : Profile).add 16) 5800 (100*c4 21) = 598500 := by decide
  have b17 : branchPrice 20 4 17 (({} : Profile).add 17) 5800 (100*c4 21) = 598500 := by decide
  have b18 : branchPrice 20 3 18 (({} : Profile).add 18) 5800 (100*c4 21) = 598500 := by decide
  have b19 : branchPrice 20 2 19 (({} : Profile).add 19) 5800 (100*c4 21) = 598500 := by decide
  have b20 : branchPrice 20 1 20 (({} : Profile).add 20) 5800 (100*c4 21) = 598500 := by decide
  have b21 : branchPrice 20 0 21 (({} : Profile).add 21) 5800 (100*c4 21) = 598500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]
  decide

#print axioms floor_21_5800

theorem floor_20_5397 : floorPrice 20 5397 = 278380 := by
  rw [floorPrice_split 20 5397 (by decide)]
  change List.foldl min (100*c4 20) [branchPrice 19 19 1 (({} : Profile).add 1) 5397 (100*c4 20), branchPrice 19 18 2 (({} : Profile).add 2) 5397 (100*c4 20), branchPrice 19 17 3 (({} : Profile).add 3) 5397 (100*c4 20), branchPrice 19 16 4 (({} : Profile).add 4) 5397 (100*c4 20), branchPrice 19 15 5 (({} : Profile).add 5) 5397 (100*c4 20), branchPrice 19 14 6 (({} : Profile).add 6) 5397 (100*c4 20), branchPrice 19 13 7 (({} : Profile).add 7) 5397 (100*c4 20), branchPrice 19 12 8 (({} : Profile).add 8) 5397 (100*c4 20), branchPrice 19 11 9 (({} : Profile).add 9) 5397 (100*c4 20), branchPrice 19 10 10 (({} : Profile).add 10) 5397 (100*c4 20), branchPrice 19 9 11 (({} : Profile).add 11) 5397 (100*c4 20), branchPrice 19 8 12 (({} : Profile).add 12) 5397 (100*c4 20), branchPrice 19 7 13 (({} : Profile).add 13) 5397 (100*c4 20), branchPrice 19 6 14 (({} : Profile).add 14) 5397 (100*c4 20), branchPrice 19 5 15 (({} : Profile).add 15) 5397 (100*c4 20), branchPrice 19 4 16 (({} : Profile).add 16) 5397 (100*c4 20), branchPrice 19 3 17 (({} : Profile).add 17) 5397 (100*c4 20), branchPrice 19 2 18 (({} : Profile).add 18) 5397 (100*c4 20), branchPrice 19 1 19 (({} : Profile).add 19) 5397 (100*c4 20), branchPrice 19 0 20 (({} : Profile).add 20) 5397 (100*c4 20)] = 278380
  have b1 : branchPrice 19 19 1 (({} : Profile).add 1) 5397 (100*c4 20) = 484500 := by decide
  have b2 : branchPrice 19 18 2 (({} : Profile).add 2) 5397 (100*c4 20) = 389970 := by decide
  have b3 : branchPrice 19 17 3 (({} : Profile).add 3) 5397 (100*c4 20) = 332043 := by decide
  have b4 : branchPrice 19 16 4 (({} : Profile).add 4) 5397 (100*c4 20) = 289910 := by decide
  have b5 : branchPrice 19 15 5 (({} : Profile).add 5) 5397 (100*c4 20) = 278380 := by decide
  have b6 : branchPrice 19 14 6 (({} : Profile).add 6) 5397 (100*c4 20) = 281277 := by decide
  have b7 : branchPrice 19 13 7 (({} : Profile).add 7) 5397 (100*c4 20) = 288071 := by decide
  have b8 : branchPrice 19 12 8 (({} : Profile).add 8) 5397 (100*c4 20) = 299462 := by decide
  have b9 : branchPrice 19 11 9 (({} : Profile).add 9) 5397 (100*c4 20) = 318447 := by decide
  have b10 : branchPrice 19 10 10 (({} : Profile).add 10) 5397 (100*c4 20) = 343629 := by decide
  have b11 : branchPrice 19 9 11 (({} : Profile).add 11) 5397 (100*c4 20) = 375108 := by decide
  have b12 : branchPrice 19 8 12 (({} : Profile).add 12) 5397 (100*c4 20) = 415581 := by decide
  have b13 : branchPrice 19 7 13 (({} : Profile).add 13) 5397 (100*c4 20) = 463551 := by decide
  have b14 : branchPrice 19 6 14 (({} : Profile).add 14) 5397 (100*c4 20) = 484500 := by decide
  have b15 : branchPrice 19 5 15 (({} : Profile).add 15) 5397 (100*c4 20) = 484500 := by decide
  have b16 : branchPrice 19 4 16 (({} : Profile).add 16) 5397 (100*c4 20) = 484500 := by decide
  have b17 : branchPrice 19 3 17 (({} : Profile).add 17) 5397 (100*c4 20) = 484500 := by decide
  have b18 : branchPrice 19 2 18 (({} : Profile).add 18) 5397 (100*c4 20) = 484500 := by decide
  have b19 : branchPrice 19 1 19 (({} : Profile).add 19) 5397 (100*c4 20) = 484500 := by decide
  have b20 : branchPrice 19 0 20 (({} : Profile).add 20) 5397 (100*c4 20) = 484500 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20]
  decide

#print axioms floor_20_5397

theorem floor_18_4630 : floorPrice 18 4630 = 188160 := by
  rw [floorPrice_split 18 4630 (by decide)]
  change List.foldl min (100*c4 18) [branchPrice 17 17 1 (({} : Profile).add 1) 4630 (100*c4 18), branchPrice 17 16 2 (({} : Profile).add 2) 4630 (100*c4 18), branchPrice 17 15 3 (({} : Profile).add 3) 4630 (100*c4 18), branchPrice 17 14 4 (({} : Profile).add 4) 4630 (100*c4 18), branchPrice 17 13 5 (({} : Profile).add 5) 4630 (100*c4 18), branchPrice 17 12 6 (({} : Profile).add 6) 4630 (100*c4 18), branchPrice 17 11 7 (({} : Profile).add 7) 4630 (100*c4 18), branchPrice 17 10 8 (({} : Profile).add 8) 4630 (100*c4 18), branchPrice 17 9 9 (({} : Profile).add 9) 4630 (100*c4 18), branchPrice 17 8 10 (({} : Profile).add 10) 4630 (100*c4 18), branchPrice 17 7 11 (({} : Profile).add 11) 4630 (100*c4 18), branchPrice 17 6 12 (({} : Profile).add 12) 4630 (100*c4 18), branchPrice 17 5 13 (({} : Profile).add 13) 4630 (100*c4 18), branchPrice 17 4 14 (({} : Profile).add 14) 4630 (100*c4 18), branchPrice 17 3 15 (({} : Profile).add 15) 4630 (100*c4 18), branchPrice 17 2 16 (({} : Profile).add 16) 4630 (100*c4 18), branchPrice 17 1 17 (({} : Profile).add 17) 4630 (100*c4 18), branchPrice 17 0 18 (({} : Profile).add 18) 4630 (100*c4 18)] = 188160
  have b1 : branchPrice 17 17 1 (({} : Profile).add 1) 4630 (100*c4 18) = 306000 := by decide
  have b2 : branchPrice 17 16 2 (({} : Profile).add 2) 4630 (100*c4 18) = 243270 := by decide
  have b3 : branchPrice 17 15 3 (({} : Profile).add 3) 4630 (100*c4 18) = 204840 := by decide
  have b4 : branchPrice 17 14 4 (({} : Profile).add 4) 4630 (100*c4 18) = 192550 := by decide
  have b5 : branchPrice 17 13 5 (({} : Profile).add 5) 4630 (100*c4 18) = 188160 := by decide
  have b6 : branchPrice 17 12 6 (({} : Profile).add 6) 4630 (100*c4 18) = 191190 := by decide
  have b7 : branchPrice 17 11 7 (({} : Profile).add 7) 4630 (100*c4 18) = 200280 := by decide
  have b8 : branchPrice 17 10 8 (({} : Profile).add 8) 4630 (100*c4 18) = 214000 := by decide
  have b9 : branchPrice 17 9 9 (({} : Profile).add 9) 4630 (100*c4 18) = 232650 := by decide
  have b10 : branchPrice 17 8 10 (({} : Profile).add 10) 4630 (100*c4 18) = 258760 := by decide
  have b11 : branchPrice 17 7 11 (({} : Profile).add 11) 4630 (100*c4 18) = 291000 := by decide
  have b12 : branchPrice 17 6 12 (({} : Profile).add 12) 4630 (100*c4 18) = 306000 := by decide
  have b13 : branchPrice 17 5 13 (({} : Profile).add 13) 4630 (100*c4 18) = 306000 := by decide
  have b14 : branchPrice 17 4 14 (({} : Profile).add 14) 4630 (100*c4 18) = 306000 := by decide
  have b15 : branchPrice 17 3 15 (({} : Profile).add 15) 4630 (100*c4 18) = 306000 := by decide
  have b16 : branchPrice 17 2 16 (({} : Profile).add 16) 4630 (100*c4 18) = 306000 := by decide
  have b17 : branchPrice 17 1 17 (({} : Profile).add 17) 4630 (100*c4 18) = 306000 := by decide
  have b18 : branchPrice 17 0 18 (({} : Profile).add 18) 4630 (100*c4 18) = 306000 := by decide
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18]
  decide

#print axioms floor_18_4630

theorem floor_15_2989 : floorPrice 15 2989 = 81969 := by decide
#print axioms floor_15_2989

theorem floor_14_3030 : floorPrice 14 3030 = 68940 := by decide
#print axioms floor_14_3030
end StahlPrices
