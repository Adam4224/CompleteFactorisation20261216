module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock5_11 : weightSum 11500 12000 = 43357 := by
  have computed : fastWeightSum 11500 12000 = 43357 := by decide
  exact (fastWeight_eq (a := 11500) (b := 12000) (by decide)).symm.trans computed

theorem weightBlock5_12 : weightSum 12000 12500 = 44089 := by
  have computed : fastWeightSum 12000 12500 = 44089 := by decide
  exact (fastWeight_eq (a := 12000) (b := 12500) (by decide)).symm.trans computed

theorem weightBlock5_13 : weightSum 12500 13000 = 43202 := by
  have computed : fastWeightSum 12500 13000 = 43202 := by decide
  exact (fastWeight_eq (a := 12500) (b := 13000) (by decide)).symm.trans computed

theorem weightBlock5_14 : weightSum 13000 13500 = 40049 := by
  have computed : fastWeightSum 13000 13500 = 40049 := by decide
  exact (fastWeight_eq (a := 13000) (b := 13500) (by decide)).symm.trans computed

theorem weightBlock5_15 : weightSum 13500 14000 = 37828 := by
  have computed : fastWeightSum 13500 14000 = 37828 := by decide
  exact (fastWeight_eq (a := 13500) (b := 14000) (by decide)).symm.trans computed

theorem weightBlock5_16 : weightSum 14000 14500 = 32292 := by
  have computed : fastWeightSum 14000 14500 = 32292 := by decide
  exact (fastWeight_eq (a := 14000) (b := 14500) (by decide)).symm.trans computed

theorem weightBlock5_17 : weightSum 14500 15000 = 38023 := by
  have computed : fastWeightSum 14500 15000 = 38023 := by decide
  exact (fastWeight_eq (a := 14500) (b := 15000) (by decide)).symm.trans computed

theorem weightBlock5_18 : weightSum 15000 15500 = 36732 := by
  have computed : fastWeightSum 15000 15500 = 36732 := by decide
  exact (fastWeight_eq (a := 15000) (b := 15500) (by decide)).symm.trans computed

theorem weightBlock5_19 : weightSum 15500 16000 = 33051 := by
  have computed : fastWeightSum 15500 16000 = 33051 := by decide
  exact (fastWeight_eq (a := 15500) (b := 16000) (by decide)).symm.trans computed

theorem weightBlock5_20 : weightSum 16000 16500 = 30796 := by
  have computed : fastWeightSum 16000 16500 = 30796 := by decide
  exact (fastWeight_eq (a := 16000) (b := 16500) (by decide)).symm.trans computed

theorem weightBlock5_21 : weightSum 16500 17000 = 28664 := by
  have computed : fastWeightSum 16500 17000 = 28664 := by decide
  exact (fastWeight_eq (a := 16500) (b := 17000) (by decide)).symm.trans computed

theorem weightBlock5_22 : weightSum 17000 17500 = 31311 := by
  have computed : fastWeightSum 17000 17500 = 31311 := by decide
  exact (fastWeight_eq (a := 17000) (b := 17500) (by decide)).symm.trans computed

theorem weightBlock5_23 : weightSum 17500 18000 = 28168 := by
  have computed : fastWeightSum 17500 18000 = 28168 := by decide
  exact (fastWeight_eq (a := 17500) (b := 18000) (by decide)).symm.trans computed

theorem weightBlock5_24 : weightSum 18000 18500 = 29616 := by
  have computed : fastWeightSum 18000 18500 = 29616 := by decide
  exact (fastWeight_eq (a := 18000) (b := 18500) (by decide)).symm.trans computed

theorem weightBlock5_25 : weightSum 18500 19000 = 21371 := by
  have computed : fastWeightSum 18500 19000 = 21371 := by decide
  exact (fastWeight_eq (a := 18500) (b := 19000) (by decide)).symm.trans computed

theorem weightBlock5_26 : weightSum 19000 19500 = 28053 := by
  have computed : fastWeightSum 19000 19500 = 28053 := by decide
  exact (fastWeight_eq (a := 19000) (b := 19500) (by decide)).symm.trans computed

theorem weightBlock5_27 : weightSum 19500 20000 = 25327 := by
  have computed : fastWeightSum 19500 20000 = 25327 := by decide
  exact (fastWeight_eq (a := 19500) (b := 20000) (by decide)).symm.trans computed

theorem weightBlock5_28 : weightSum 20000 20500 = 25224 := by
  have computed : fastWeightSum 20000 20500 = 25224 := by decide
  exact (fastWeight_eq (a := 20000) (b := 20500) (by decide)).symm.trans computed

theorem weightBlock5_29 : weightSum 20500 21000 = 22675 := by
  have computed : fastWeightSum 20500 21000 = 22675 := by decide
  exact (fastWeight_eq (a := 20500) (b := 21000) (by decide)).symm.trans computed

theorem weightBlock5_30 : weightSum 21000 21500 = 24506 := by
  have computed : fastWeightSum 21000 21500 = 24506 := by decide
  exact (fastWeight_eq (a := 21000) (b := 21500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
