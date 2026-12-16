module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem bitBlock5_33 : bitSum 22500 23000 = 686 := by
  have computed : fastBitSum 22500 23000 = 686 := by decide
  exact (fastBit_eq (a := 22500) (b := 23000) (by decide)).symm.trans computed

theorem bitBlock5_34 : bitSum 23000 23500 = 686 := by
  have computed : fastBitSum 23000 23500 = 686 := by decide
  exact (fastBit_eq (a := 23000) (b := 23500) (by decide)).symm.trans computed

theorem bitBlock5_35 : bitSum 23500 24000 = 770 := by
  have computed : fastBitSum 23500 24000 = 770 := by decide
  exact (fastBit_eq (a := 23500) (b := 24000) (by decide)).symm.trans computed

theorem bitBlock5_36 : bitSum 24000 24500 = 700 := by
  have computed : fastBitSum 24000 24500 = 700 := by decide
  exact (fastBit_eq (a := 24000) (b := 24500) (by decide)).symm.trans computed

theorem bitBlock5_37 : bitSum 24500 25000 = 616 := by
  have computed : fastBitSum 24500 25000 = 616 := by decide
  exact (fastBit_eq (a := 24500) (b := 25000) (by decide)).symm.trans computed

theorem weightBlock6_0 : weightSum 25000 25500 = 19033 := by
  have computed : fastWeightSum 25000 25500 = 19033 := by decide
  exact (fastWeight_eq (a := 25000) (b := 25500) (by decide)).symm.trans computed

theorem weightBlock6_1 : weightSum 25500 26000 = 19435 := by
  have computed : fastWeightSum 25500 26000 = 19435 := by decide
  exact (fastWeight_eq (a := 25500) (b := 26000) (by decide)).symm.trans computed

theorem weightBlock6_2 : weightSum 26000 26500 = 19068 := by
  have computed : fastWeightSum 26000 26500 = 19068 := by decide
  exact (fastWeight_eq (a := 26000) (b := 26500) (by decide)).symm.trans computed

theorem weightBlock6_3 : weightSum 26500 27000 = 19084 := by
  have computed : fastWeightSum 26500 27000 = 19084 := by decide
  exact (fastWeight_eq (a := 26500) (b := 27000) (by decide)).symm.trans computed

theorem weightBlock6_4 : weightSum 27000 27500 = 15801 := by
  have computed : fastWeightSum 27000 27500 = 15801 := by decide
  exact (fastWeight_eq (a := 27000) (b := 27500) (by decide)).symm.trans computed

theorem weightBlock6_5 : weightSum 27500 28000 = 18399 := by
  have computed : fastWeightSum 27500 28000 = 18399 := by decide
  exact (fastWeight_eq (a := 27500) (b := 28000) (by decide)).symm.trans computed

theorem weightBlock6_6 : weightSum 28000 28500 = 15952 := by
  have computed : fastWeightSum 28000 28500 = 15952 := by decide
  exact (fastWeight_eq (a := 28000) (b := 28500) (by decide)).symm.trans computed

theorem weightBlock6_7 : weightSum 28500 29000 = 18481 := by
  have computed : fastWeightSum 28500 29000 = 18481 := by decide
  exact (fastWeight_eq (a := 28500) (b := 29000) (by decide)).symm.trans computed

theorem weightBlock6_8 : weightSum 29000 29500 = 17124 := by
  have computed : fastWeightSum 29000 29500 = 17124 := by decide
  exact (fastWeight_eq (a := 29000) (b := 29500) (by decide)).symm.trans computed

theorem weightBlock6_9 : weightSum 29500 30000 = 14145 := by
  have computed : fastWeightSum 29500 30000 = 14145 := by decide
  exact (fastWeight_eq (a := 29500) (b := 30000) (by decide)).symm.trans computed

theorem weightBlock6_10 : weightSum 30000 30500 = 15897 := by
  have computed : fastWeightSum 30000 30500 = 15897 := by decide
  exact (fastWeight_eq (a := 30000) (b := 30500) (by decide)).symm.trans computed

theorem weightBlock6_11 : weightSum 30500 31000 = 15307 := by
  have computed : fastWeightSum 30500 31000 = 15307 := by decide
  exact (fastWeight_eq (a := 30500) (b := 31000) (by decide)).symm.trans computed

theorem weightBlock6_12 : weightSum 31000 31500 = 15715 := by
  have computed : fastWeightSum 31000 31500 = 15715 := by decide
  exact (fastWeight_eq (a := 31000) (b := 31500) (by decide)).symm.trans computed

theorem weightBlock6_13 : weightSum 31500 32000 = 13574 := by
  have computed : fastWeightSum 31500 32000 = 13574 := by decide
  exact (fastWeight_eq (a := 31500) (b := 32000) (by decide)).symm.trans computed

theorem weightBlock6_14 : weightSum 32000 32500 = 17082 := by
  have computed : fastWeightSum 32000 32500 = 17082 := by decide
  exact (fastWeight_eq (a := 32000) (b := 32500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
