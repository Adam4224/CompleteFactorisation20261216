module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem bitBlock0_0 : bitSum 0 79 = 91 := by
  have computed : fastBitSum 0 79 = 91 := by decide
  exact (fastBit_eq (a := 0) (b := 79) (by decide)).symm.trans computed

theorem weightBlock1_0 : weightSum 79 160 = 1314637 := by
  have computed : fastWeightSum 79 160 = 1314637 := by decide
  exact (fastWeight_eq (a := 79) (b := 160) (by decide)).symm.trans computed

theorem bitBlock1_0 : bitSum 79 160 = 96 := by
  have computed : fastBitSum 79 160 = 96 := by decide
  exact (fastBit_eq (a := 79) (b := 160) (by decide)).symm.trans computed

theorem weightBlock2_0 : weightSum 160 400 = 1599440 := by
  have computed : fastWeightSum 160 400 = 1599440 := by decide
  exact (fastWeight_eq (a := 160) (b := 400) (by decide)).symm.trans computed

theorem bitBlock2_0 : bitSum 160 400 = 311 := by
  have computed : fastBitSum 160 400 = 311 := by decide
  exact (fastBit_eq (a := 160) (b := 400) (by decide)).symm.trans computed

theorem weightBlock3_0 : weightSum 400 900 = 1248067 := by
  have computed : fastWeightSum 400 900 = 1248067 := by decide
  exact (fastWeight_eq (a := 400) (b := 900) (by decide)).symm.trans computed

theorem weightBlock3_1 : weightSum 900 1400 = 606532 := by
  have computed : fastWeightSum 900 1400 = 606532 := by decide
  exact (fastWeight_eq (a := 900) (b := 1400) (by decide)).symm.trans computed

theorem bitBlock3_0 : bitSum 400 900 = 665 := by
  have computed : fastBitSum 400 900 = 665 := by decide
  exact (fastBit_eq (a := 400) (b := 900) (by decide)).symm.trans computed

theorem bitBlock3_1 : bitSum 900 1400 = 662 := by
  have computed : fastBitSum 900 1400 = 662 := by decide
  exact (fastBit_eq (a := 900) (b := 1400) (by decide)).symm.trans computed

theorem weightBlock4_0 : weightSum 1400 1900 = 418674 := by
  have computed : fastWeightSum 1400 1900 = 418674 := by decide
  exact (fastWeight_eq (a := 1400) (b := 1900) (by decide)).symm.trans computed

theorem weightBlock4_1 : weightSum 1900 2400 = 311852 := by
  have computed : fastWeightSum 1900 2400 = 311852 := by decide
  exact (fastWeight_eq (a := 1900) (b := 2400) (by decide)).symm.trans computed

theorem weightBlock4_2 : weightSum 2400 2900 = 233645 := by
  have computed : fastWeightSum 2400 2900 = 233645 := by decide
  exact (fastWeight_eq (a := 2400) (b := 2900) (by decide)).symm.trans computed

theorem weightBlock4_3 : weightSum 2900 3400 = 187313 := by
  have computed : fastWeightSum 2900 3400 = 187313 := by decide
  exact (fastWeight_eq (a := 2900) (b := 3400) (by decide)).symm.trans computed

theorem weightBlock4_4 : weightSum 3400 3900 = 167575 := by
  have computed : fastWeightSum 3400 3900 = 167575 := by decide
  exact (fastWeight_eq (a := 3400) (b := 3900) (by decide)).symm.trans computed

theorem weightBlock4_5 : weightSum 3900 4400 = 145133 := by
  have computed : fastWeightSum 3900 4400 = 145133 := by decide
  exact (fastWeight_eq (a := 3900) (b := 4400) (by decide)).symm.trans computed

theorem weightBlock4_6 : weightSum 4400 4900 = 118705 := by
  have computed : fastWeightSum 4400 4900 = 118705 := by decide
  exact (fastWeight_eq (a := 4400) (b := 4900) (by decide)).symm.trans computed

theorem weightBlock4_7 : weightSum 4900 5400 = 113210 := by
  have computed : fastWeightSum 4900 5400 = 113210 := by decide
  exact (fastWeight_eq (a := 4900) (b := 5400) (by decide)).symm.trans computed

theorem weightBlock4_8 : weightSum 5400 5900 = 113369 := by
  have computed : fastWeightSum 5400 5900 = 113369 := by decide
  exact (fastWeight_eq (a := 5400) (b := 5900) (by decide)).symm.trans computed

theorem weightBlock4_9 : weightSum 5900 6000 = 11782 := by
  have computed : fastWeightSum 5900 6000 = 11782 := by decide
  exact (fastWeight_eq (a := 5900) (b := 6000) (by decide)).symm.trans computed

theorem bitBlock4_0 : bitSum 1400 1900 = 680 := by
  have computed : fastBitSum 1400 1900 = 680 := by decide
  exact (fastBit_eq (a := 1400) (b := 1900) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
