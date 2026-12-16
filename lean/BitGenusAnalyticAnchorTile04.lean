module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem bitBlock5_13 : bitSum 12500 13000 = 715 := by
  have computed : fastBitSum 12500 13000 = 715 := by decide
  exact (fastBit_eq (a := 12500) (b := 13000) (by decide)).symm.trans computed

theorem bitBlock5_14 : bitSum 13000 13500 = 689 := by
  have computed : fastBitSum 13000 13500 = 689 := by decide
  exact (fastBit_eq (a := 13000) (b := 13500) (by decide)).symm.trans computed

theorem bitBlock5_15 : bitSum 13500 14000 = 676 := by
  have computed : fastBitSum 13500 14000 = 676 := by decide
  exact (fastBit_eq (a := 13500) (b := 14000) (by decide)).symm.trans computed

theorem bitBlock5_16 : bitSum 14000 14500 = 598 := by
  have computed : fastBitSum 14000 14500 = 598 := by decide
  exact (fastBit_eq (a := 14000) (b := 14500) (by decide)).symm.trans computed

theorem bitBlock5_17 : bitSum 14500 15000 = 728 := by
  have computed : fastBitSum 14500 15000 = 728 := by decide
  exact (fastBit_eq (a := 14500) (b := 15000) (by decide)).symm.trans computed

theorem bitBlock5_18 : bitSum 15000 15500 = 728 := by
  have computed : fastBitSum 15000 15500 = 728 := by decide
  exact (fastBit_eq (a := 15000) (b := 15500) (by decide)).symm.trans computed

theorem bitBlock5_19 : bitSum 15500 16000 = 676 := by
  have computed : fastBitSum 15500 16000 = 676 := by decide
  exact (fastBit_eq (a := 15500) (b := 16000) (by decide)).symm.trans computed

theorem bitBlock5_20 : bitSum 16000 16500 = 662 := by
  have computed : fastBitSum 16000 16500 = 662 := by decide
  exact (fastBit_eq (a := 16000) (b := 16500) (by decide)).symm.trans computed

theorem bitBlock5_21 : bitSum 16500 17000 = 672 := by
  have computed : fastBitSum 16500 17000 = 672 := by decide
  exact (fastBit_eq (a := 16500) (b := 17000) (by decide)).symm.trans computed

theorem bitBlock5_22 : bitSum 17000 17500 = 756 := by
  have computed : fastBitSum 17000 17500 = 756 := by decide
  exact (fastBit_eq (a := 17000) (b := 17500) (by decide)).symm.trans computed

theorem bitBlock5_23 : bitSum 17500 18000 = 700 := by
  have computed : fastBitSum 17500 18000 = 700 := by decide
  exact (fastBit_eq (a := 17500) (b := 18000) (by decide)).symm.trans computed

theorem bitBlock5_24 : bitSum 18000 18500 = 756 := by
  have computed : fastBitSum 18000 18500 = 756 := by decide
  exact (fastBit_eq (a := 18000) (b := 18500) (by decide)).symm.trans computed

theorem bitBlock5_25 : bitSum 18500 19000 = 560 := by
  have computed : fastBitSum 18500 19000 = 560 := by decide
  exact (fastBit_eq (a := 18500) (b := 19000) (by decide)).symm.trans computed

theorem bitBlock5_26 : bitSum 19000 19500 = 756 := by
  have computed : fastBitSum 19000 19500 = 756 := by decide
  exact (fastBit_eq (a := 19000) (b := 19500) (by decide)).symm.trans computed

theorem bitBlock5_27 : bitSum 19500 20000 = 700 := by
  have computed : fastBitSum 19500 20000 = 700 := by decide
  exact (fastBit_eq (a := 19500) (b := 20000) (by decide)).symm.trans computed

theorem bitBlock5_28 : bitSum 20000 20500 = 714 := by
  have computed : fastBitSum 20000 20500 = 714 := by decide
  exact (fastBit_eq (a := 20000) (b := 20500) (by decide)).symm.trans computed

theorem bitBlock5_29 : bitSum 20500 21000 = 658 := by
  have computed : fastBitSum 20500 21000 = 658 := by decide
  exact (fastBit_eq (a := 20500) (b := 21000) (by decide)).symm.trans computed

theorem bitBlock5_30 : bitSum 21000 21500 = 728 := by
  have computed : fastBitSum 21000 21500 = 728 := by decide
  exact (fastBit_eq (a := 21000) (b := 21500) (by decide)).symm.trans computed

theorem bitBlock5_31 : bitSum 21500 22000 = 728 := by
  have computed : fastBitSum 21500 22000 = 728 := by decide
  exact (fastBit_eq (a := 21500) (b := 22000) (by decide)).symm.trans computed

theorem bitBlock5_32 : bitSum 22000 22500 = 714 := by
  have computed : fastBitSum 22000 22500 = 714 := by decide
  exact (fastBit_eq (a := 22000) (b := 22500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
