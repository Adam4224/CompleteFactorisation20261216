module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock5_31 : weightSum 21500 22000 = 23952 := by
  have computed : fastWeightSum 21500 22000 = 23952 := by decide
  exact (fastWeight_eq (a := 21500) (b := 22000) (by decide)).symm.trans computed

theorem weightBlock5_32 : weightSum 22000 22500 = 22970 := by
  have computed : fastWeightSum 22000 22500 = 22970 := by decide
  exact (fastWeight_eq (a := 22000) (b := 22500) (by decide)).symm.trans computed

theorem weightBlock5_33 : weightSum 22500 23000 = 21576 := by
  have computed : fastWeightSum 22500 23000 = 21576 := by decide
  exact (fastWeight_eq (a := 22500) (b := 23000) (by decide)).symm.trans computed

theorem weightBlock5_34 : weightSum 23000 23500 = 21137 := by
  have computed : fastWeightSum 23000 23500 = 21137 := by decide
  exact (fastWeight_eq (a := 23000) (b := 23500) (by decide)).symm.trans computed

theorem weightBlock5_35 : weightSum 23500 24000 = 23194 := by
  have computed : fastWeightSum 23500 24000 = 23194 := by decide
  exact (fastWeight_eq (a := 23500) (b := 24000) (by decide)).symm.trans computed

theorem weightBlock5_36 : weightSum 24000 24500 = 20666 := by
  have computed : fastWeightSum 24000 24500 = 20666 := by decide
  exact (fastWeight_eq (a := 24000) (b := 24500) (by decide)).symm.trans computed

theorem weightBlock5_37 : weightSum 24500 25000 = 17793 := by
  have computed : fastWeightSum 24500 25000 = 17793 := by decide
  exact (fastWeight_eq (a := 24500) (b := 25000) (by decide)).symm.trans computed

theorem bitBlock5_0 : bitSum 6000 6500 = 708 := by
  have computed : fastBitSum 6000 6500 = 708 := by decide
  exact (fastBit_eq (a := 6000) (b := 6500) (by decide)).symm.trans computed

theorem bitBlock5_1 : bitSum 6500 7000 = 696 := by
  have computed : fastBitSum 6500 7000 = 696 := by decide
  exact (fastBit_eq (a := 6500) (b := 7000) (by decide)).symm.trans computed

theorem bitBlock5_2 : bitSum 7000 7500 = 600 := by
  have computed : fastBitSum 7000 7500 = 600 := by decide
  exact (fastBit_eq (a := 7000) (b := 7500) (by decide)).symm.trans computed

theorem bitBlock5_3 : bitSum 7500 8000 = 684 := by
  have computed : fastBitSum 7500 8000 = 684 := by decide
  exact (fastBit_eq (a := 7500) (b := 8000) (by decide)).symm.trans computed

theorem bitBlock5_4 : bitSum 8000 8500 = 655 := by
  have computed : fastBitSum 8000 8500 = 655 := by decide
  exact (fastBit_eq (a := 8000) (b := 8500) (by decide)).symm.trans computed

theorem bitBlock5_5 : bitSum 8500 9000 = 754 := by
  have computed : fastBitSum 8500 9000 = 754 := by decide
  exact (fastBit_eq (a := 8500) (b := 9000) (by decide)).symm.trans computed

theorem bitBlock5_6 : bitSum 9000 9500 = 780 := by
  have computed : fastBitSum 9000 9500 = 780 := by decide
  exact (fastBit_eq (a := 9000) (b := 9500) (by decide)).symm.trans computed

theorem bitBlock5_7 : bitSum 9500 10000 = 676 := by
  have computed : fastBitSum 9500 10000 = 676 := by decide
  exact (fastBit_eq (a := 9500) (b := 10000) (by decide)).symm.trans computed

theorem bitBlock5_8 : bitSum 10000 10500 = 715 := by
  have computed : fastBitSum 10000 10500 = 715 := by decide
  exact (fastBit_eq (a := 10000) (b := 10500) (by decide)).symm.trans computed

theorem bitBlock5_9 : bitSum 10500 11000 = 663 := by
  have computed : fastBitSum 10500 11000 = 663 := by decide
  exact (fastBit_eq (a := 10500) (b := 11000) (by decide)).symm.trans computed

theorem bitBlock5_10 : bitSum 11000 11500 = 676 := by
  have computed : fastBitSum 11000 11500 = 676 := by decide
  exact (fastBit_eq (a := 11000) (b := 11500) (by decide)).symm.trans computed

theorem bitBlock5_11 : bitSum 11500 12000 = 663 := by
  have computed : fastBitSum 11500 12000 = 663 := by decide
  exact (fastBit_eq (a := 11500) (b := 12000) (by decide)).symm.trans computed

theorem bitBlock5_12 : bitSum 12000 12500 = 702 := by
  have computed : fastBitSum 12000 12500 = 702 := by decide
  exact (fastBit_eq (a := 12000) (b := 12500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
