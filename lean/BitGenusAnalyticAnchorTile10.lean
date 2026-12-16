module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock6_95 : weightSum 72500 73000 = 6347 := by
  have computed : fastWeightSum 72500 73000 = 6347 := by decide
  exact (fastWeight_eq (a := 72500) (b := 73000) (by decide)).symm.trans computed

theorem weightBlock6_96 : weightSum 73000 73500 = 5343 := by
  have computed : fastWeightSum 73000 73500 = 5343 := by decide
  exact (fastWeight_eq (a := 73000) (b := 73500) (by decide)).symm.trans computed

theorem weightBlock6_97 : weightSum 73500 74000 = 5987 := by
  have computed : fastWeightSum 73500 74000 = 5987 := by decide
  exact (fastWeight_eq (a := 73500) (b := 74000) (by decide)).symm.trans computed

theorem weightBlock6_98 : weightSum 74000 74500 = 6216 := by
  have computed : fastWeightSum 74000 74500 = 6216 := by decide
  exact (fastWeight_eq (a := 74000) (b := 74500) (by decide)).symm.trans computed

theorem weightBlock6_99 : weightSum 74500 75000 = 6178 := by
  have computed : fastWeightSum 74500 75000 = 6178 := by decide
  exact (fastWeight_eq (a := 74500) (b := 75000) (by decide)).symm.trans computed

theorem weightBlock6_100 : weightSum 75000 75500 = 5601 := by
  have computed : fastWeightSum 75000 75500 = 5601 := by decide
  exact (fastWeight_eq (a := 75000) (b := 75500) (by decide)).symm.trans computed

theorem weightBlock6_101 : weightSum 75500 76000 = 6496 := by
  have computed : fastWeightSum 75500 76000 = 6496 := by decide
  exact (fastWeight_eq (a := 75500) (b := 76000) (by decide)).symm.trans computed

theorem weightBlock6_102 : weightSum 76000 76500 = 5398 := by
  have computed : fastWeightSum 76000 76500 = 5398 := by decide
  exact (fastWeight_eq (a := 76000) (b := 76500) (by decide)).symm.trans computed

theorem weightBlock6_103 : weightSum 76500 77000 = 5497 := by
  have computed : fastWeightSum 76500 77000 = 5497 := by decide
  exact (fastWeight_eq (a := 76500) (b := 77000) (by decide)).symm.trans computed

theorem weightBlock6_104 : weightSum 77000 77500 = 5980 := by
  have computed : fastWeightSum 77000 77500 = 5980 := by decide
  exact (fastWeight_eq (a := 77000) (b := 77500) (by decide)).symm.trans computed

theorem weightBlock6_105 : weightSum 77500 78000 = 6323 := by
  have computed : fastWeightSum 77500 78000 = 6323 := by decide
  exact (fastWeight_eq (a := 77500) (b := 78000) (by decide)).symm.trans computed

theorem weightBlock6_106 : weightSum 78000 78500 = 5129 := by
  have computed : fastWeightSum 78000 78500 = 5129 := by decide
  exact (fastWeight_eq (a := 78000) (b := 78500) (by decide)).symm.trans computed

theorem weightBlock6_107 : weightSum 78500 79000 = 5610 := by
  have computed : fastWeightSum 78500 79000 = 5610 := by decide
  exact (fastWeight_eq (a := 78500) (b := 79000) (by decide)).symm.trans computed

theorem weightBlock6_108 : weightSum 79000 79500 = 5449 := by
  have computed : fastWeightSum 79000 79500 = 5449 := by decide
  exact (fastWeight_eq (a := 79000) (b := 79500) (by decide)).symm.trans computed

theorem weightBlock6_109 : weightSum 79500 80000 = 6048 := by
  have computed : fastWeightSum 79500 80000 = 6048 := by decide
  exact (fastWeight_eq (a := 79500) (b := 80000) (by decide)).symm.trans computed

theorem weightBlock6_110 : weightSum 80000 80500 = 5250 := by
  have computed : fastWeightSum 80000 80500 = 5250 := by decide
  exact (fastWeight_eq (a := 80000) (b := 80500) (by decide)).symm.trans computed

theorem weightBlock6_111 : weightSum 80500 81000 = 5715 := by
  have computed : fastWeightSum 80500 81000 = 5715 := by decide
  exact (fastWeight_eq (a := 80500) (b := 81000) (by decide)).symm.trans computed

theorem weightBlock6_112 : weightSum 81000 81500 = 5566 := by
  have computed : fastWeightSum 81000 81500 = 5566 := by decide
  exact (fastWeight_eq (a := 81000) (b := 81500) (by decide)).symm.trans computed

theorem weightBlock6_113 : weightSum 81500 82000 = 5779 := by
  have computed : fastWeightSum 81500 82000 = 5779 := by decide
  exact (fastWeight_eq (a := 81500) (b := 82000) (by decide)).symm.trans computed

theorem weightBlock6_114 : weightSum 82000 82500 = 5856 := by
  have computed : fastWeightSum 82000 82500 = 5856 := by decide
  exact (fastWeight_eq (a := 82000) (b := 82500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
