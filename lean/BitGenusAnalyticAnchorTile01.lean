module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem bitBlock4_1 : bitSum 1900 2400 = 718 := by
  have computed : fastBitSum 1900 2400 = 718 := by decide
  exact (fastBit_eq (a := 1900) (b := 2400) (by decide)).symm.trans computed

theorem bitBlock4_2 : bitSum 2400 2900 = 682 := by
  have computed : fastBitSum 2400 2900 = 682 := by decide
  exact (fastBit_eq (a := 2400) (b := 2900) (by decide)).symm.trans computed

theorem bitBlock4_3 : bitSum 2900 3400 = 649 := by
  have computed : fastBitSum 2900 3400 = 649 := by decide
  exact (fastBit_eq (a := 2900) (b := 3400) (by decide)).symm.trans computed

theorem bitBlock4_4 : bitSum 3400 3900 = 671 := by
  have computed : fastBitSum 3400 3900 = 671 := by decide
  exact (fastBit_eq (a := 3400) (b := 3900) (by decide)).symm.trans computed

theorem bitBlock4_5 : bitSum 3900 4400 = 695 := by
  have computed : fastBitSum 3900 4400 = 695 := by decide
  exact (fastBit_eq (a := 3900) (b := 4400) (by decide)).symm.trans computed

theorem bitBlock4_6 : bitSum 4400 4900 = 660 := by
  have computed : fastBitSum 4400 4900 = 660 := by decide
  exact (fastBit_eq (a := 4400) (b := 4900) (by decide)).symm.trans computed

theorem bitBlock4_7 : bitSum 4900 5400 = 696 := by
  have computed : fastBitSum 4900 5400 = 696 := by decide
  exact (fastBit_eq (a := 4900) (b := 5400) (by decide)).symm.trans computed

theorem bitBlock4_8 : bitSum 5400 5900 = 768 := by
  have computed : fastBitSum 5400 5900 = 768 := by decide
  exact (fastBit_eq (a := 5400) (b := 5900) (by decide)).symm.trans computed

theorem bitBlock4_9 : bitSum 5900 6000 = 84 := by
  have computed : fastBitSum 5900 6000 = 84 := by decide
  exact (fastBit_eq (a := 5900) (b := 6000) (by decide)).symm.trans computed

theorem weightBlock5_0 : weightSum 6000 6500 = 94579 := by
  have computed : fastWeightSum 6000 6500 = 94579 := by decide
  exact (fastWeight_eq (a := 6000) (b := 6500) (by decide)).symm.trans computed

theorem weightBlock5_1 : weightSum 6500 7000 = 85821 := by
  have computed : fastWeightSum 6500 7000 = 85821 := by decide
  exact (fastWeight_eq (a := 6500) (b := 7000) (by decide)).symm.trans computed

theorem weightBlock5_2 : weightSum 7000 7500 = 69014 := by
  have computed : fastWeightSum 7000 7500 = 69014 := by decide
  exact (fastWeight_eq (a := 7000) (b := 7500) (by decide)).symm.trans computed

theorem weightBlock5_3 : weightSum 7500 8000 = 73816 := by
  have computed : fastWeightSum 7500 8000 = 73816 := by decide
  exact (fastWeight_eq (a := 7500) (b := 8000) (by decide)).symm.trans computed

theorem weightBlock5_4 : weightSum 8000 8500 = 63176 := by
  have computed : fastWeightSum 8000 8500 = 63176 := by decide
  exact (fastWeight_eq (a := 8000) (b := 8500) (by decide)).symm.trans computed

theorem weightBlock5_5 : weightSum 8500 9000 = 66422 := by
  have computed : fastWeightSum 8500 9000 = 66422 := by decide
  exact (fastWeight_eq (a := 8500) (b := 9000) (by decide)).symm.trans computed

theorem weightBlock5_6 : weightSum 9000 9500 = 64857 := by
  have computed : fastWeightSum 9000 9500 = 64857 := by decide
  exact (fastWeight_eq (a := 9000) (b := 9500) (by decide)).symm.trans computed

theorem weightBlock5_7 : weightSum 9500 10000 = 53371 := by
  have computed : fastWeightSum 9500 10000 = 53371 := by decide
  exact (fastWeight_eq (a := 9500) (b := 10000) (by decide)).symm.trans computed

theorem weightBlock5_8 : weightSum 10000 10500 = 53708 := by
  have computed : fastWeightSum 10000 10500 = 53708 := by decide
  exact (fastWeight_eq (a := 10000) (b := 10500) (by decide)).symm.trans computed

theorem weightBlock5_9 : weightSum 10500 11000 = 47456 := by
  have computed : fastWeightSum 10500 11000 = 47456 := by decide
  exact (fastWeight_eq (a := 10500) (b := 11000) (by decide)).symm.trans computed

theorem weightBlock5_10 : weightSum 11000 11500 = 46225 := by
  have computed : fastWeightSum 11000 11500 = 46225 := by decide
  exact (fastWeight_eq (a := 11000) (b := 11500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
