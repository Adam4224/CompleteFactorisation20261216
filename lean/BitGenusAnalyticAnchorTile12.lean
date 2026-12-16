module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock6_135 : weightSum 92500 93000 = 5300 := by
  have computed : fastWeightSum 92500 93000 = 5300 := by decide
  exact (fastWeight_eq (a := 92500) (b := 93000) (by decide)).symm.trans computed

theorem weightBlock6_136 : weightSum 93000 93500 = 4961 := by
  have computed : fastWeightSum 93000 93500 = 4961 := by decide
  exact (fastWeight_eq (a := 93000) (b := 93500) (by decide)).symm.trans computed

theorem weightBlock6_137 : weightSum 93500 94000 = 4280 := by
  have computed : fastWeightSum 93500 94000 = 4280 := by decide
  exact (fastWeight_eq (a := 93500) (b := 94000) (by decide)).symm.trans computed

theorem weightBlock6_138 : weightSum 94000 94500 = 4586 := by
  have computed : fastWeightSum 94000 94500 = 4586 := by decide
  exact (fastWeight_eq (a := 94000) (b := 94500) (by decide)).symm.trans computed

theorem weightBlock6_139 : weightSum 94500 95000 = 4664 := by
  have computed : fastWeightSum 94500 95000 = 4664 := by decide
  exact (fastWeight_eq (a := 94500) (b := 95000) (by decide)).symm.trans computed

theorem weightBlock6_140 : weightSum 95000 95500 = 5170 := by
  have computed : fastWeightSum 95000 95500 = 5170 := by decide
  exact (fastWeight_eq (a := 95000) (b := 95500) (by decide)).symm.trans computed

theorem weightBlock6_141 : weightSum 95500 96000 = 4830 := by
  have computed : fastWeightSum 95500 96000 = 4830 := by decide
  exact (fastWeight_eq (a := 95500) (b := 96000) (by decide)).symm.trans computed

theorem weightBlock6_142 : weightSum 96000 96500 = 4482 := by
  have computed : fastWeightSum 96000 96500 = 4482 := by decide
  exact (fastWeight_eq (a := 96000) (b := 96500) (by decide)).symm.trans computed

theorem weightBlock6_143 : weightSum 96500 97000 = 4264 := by
  have computed : fastWeightSum 96500 97000 = 4264 := by decide
  exact (fastWeight_eq (a := 96500) (b := 97000) (by decide)).symm.trans computed

theorem weightBlock6_144 : weightSum 97000 97500 = 4024 := by
  have computed : fastWeightSum 97000 97500 = 4024 := by decide
  exact (fastWeight_eq (a := 97000) (b := 97500) (by decide)).symm.trans computed

theorem weightBlock6_145 : weightSum 97500 98000 = 4429 := by
  have computed : fastWeightSum 97500 98000 = 4429 := by decide
  exact (fastWeight_eq (a := 97500) (b := 98000) (by decide)).symm.trans computed

theorem weightBlock6_146 : weightSum 98000 98500 = 4185 := by
  have computed : fastWeightSum 98000 98500 = 4185 := by decide
  exact (fastWeight_eq (a := 98000) (b := 98500) (by decide)).symm.trans computed

theorem weightBlock6_147 : weightSum 98500 99000 = 4692 := by
  have computed : fastWeightSum 98500 99000 = 4692 := by decide
  exact (fastWeight_eq (a := 98500) (b := 99000) (by decide)).symm.trans computed

theorem weightBlock6_148 : weightSum 99000 99500 = 4242 := by
  have computed : fastWeightSum 99000 99500 = 4242 := by decide
  exact (fastWeight_eq (a := 99000) (b := 99500) (by decide)).symm.trans computed

theorem weightBlock6_149 : weightSum 99500 100000 = 4545 := by
  have computed : fastWeightSum 99500 100000 = 4545 := by decide
  exact (fastWeight_eq (a := 99500) (b := 100000) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
