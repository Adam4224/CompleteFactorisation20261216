module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock6_115 : weightSum 82500 83000 = 4975 := by
  have computed : fastWeightSum 82500 83000 = 4975 := by decide
  exact (fastWeight_eq (a := 82500) (b := 83000) (by decide)).symm.trans computed

theorem weightBlock6_116 : weightSum 83000 83500 = 5548 := by
  have computed : fastWeightSum 83000 83500 = 5548 := by decide
  exact (fastWeight_eq (a := 83000) (b := 83500) (by decide)).symm.trans computed

theorem weightBlock6_117 : weightSum 83500 84000 = 4560 := by
  have computed : fastWeightSum 83500 84000 = 4560 := by decide
  exact (fastWeight_eq (a := 83500) (b := 84000) (by decide)).symm.trans computed

theorem weightBlock6_118 : weightSum 84000 84500 = 5595 := by
  have computed : fastWeightSum 84000 84500 = 5595 := by decide
  exact (fastWeight_eq (a := 84000) (b := 84500) (by decide)).symm.trans computed

theorem weightBlock6_119 : weightSum 84500 85000 = 4741 := by
  have computed : fastWeightSum 84500 85000 = 4741 := by decide
  exact (fastWeight_eq (a := 84500) (b := 85000) (by decide)).symm.trans computed

theorem weightBlock6_120 : weightSum 85000 85500 = 5191 := by
  have computed : fastWeightSum 85000 85500 = 5191 := by decide
  exact (fastWeight_eq (a := 85000) (b := 85500) (by decide)).symm.trans computed

theorem weightBlock6_121 : weightSum 85500 86000 = 4797 := by
  have computed : fastWeightSum 85500 86000 = 4797 := by decide
  exact (fastWeight_eq (a := 85500) (b := 86000) (by decide)).symm.trans computed

theorem weightBlock6_122 : weightSum 86000 86500 = 5703 := by
  have computed : fastWeightSum 86000 86500 = 5703 := by decide
  exact (fastWeight_eq (a := 86000) (b := 86500) (by decide)).symm.trans computed

theorem weightBlock6_123 : weightSum 86500 87000 = 4520 := by
  have computed : fastWeightSum 86500 87000 = 4520 := by decide
  exact (fastWeight_eq (a := 86500) (b := 87000) (by decide)).symm.trans computed

theorem weightBlock6_124 : weightSum 87000 87500 = 4830 := by
  have computed : fastWeightSum 87000 87500 = 4830 := by decide
  exact (fastWeight_eq (a := 87000) (b := 87500) (by decide)).symm.trans computed

theorem weightBlock6_125 : weightSum 87500 88000 = 5841 := by
  have computed : fastWeightSum 87500 88000 = 5841 := by decide
  exact (fastWeight_eq (a := 87500) (b := 88000) (by decide)).symm.trans computed

theorem weightBlock6_126 : weightSum 88000 88500 = 3875 := by
  have computed : fastWeightSum 88000 88500 = 3875 := by decide
  exact (fastWeight_eq (a := 88000) (b := 88500) (by decide)).symm.trans computed

theorem weightBlock6_127 : weightSum 88500 89000 = 4746 := by
  have computed : fastWeightSum 88500 89000 = 4746 := by decide
  exact (fastWeight_eq (a := 88500) (b := 89000) (by decide)).symm.trans computed

theorem weightBlock6_128 : weightSum 89000 89500 = 5180 := by
  have computed : fastWeightSum 89000 89500 = 5180 := by decide
  exact (fastWeight_eq (a := 89000) (b := 89500) (by decide)).symm.trans computed

theorem weightBlock6_129 : weightSum 89500 90000 = 5376 := by
  have computed : fastWeightSum 89500 90000 = 5376 := by decide
  exact (fastWeight_eq (a := 89500) (b := 90000) (by decide)).symm.trans computed

theorem weightBlock6_130 : weightSum 90000 90500 = 5341 := by
  have computed : fastWeightSum 90000 90500 = 5341 := by decide
  exact (fastWeight_eq (a := 90000) (b := 90500) (by decide)).symm.trans computed

theorem weightBlock6_131 : weightSum 90500 91000 = 4543 := by
  have computed : fastWeightSum 90500 91000 = 4543 := by decide
  exact (fastWeight_eq (a := 90500) (b := 91000) (by decide)).symm.trans computed

theorem weightBlock6_132 : weightSum 91000 91500 = 5060 := by
  have computed : fastWeightSum 91000 91500 = 5060 := by decide
  exact (fastWeight_eq (a := 91000) (b := 91500) (by decide)).symm.trans computed

theorem weightBlock6_133 : weightSum 91500 92000 = 4267 := by
  have computed : fastWeightSum 91500 92000 = 4267 := by decide
  exact (fastWeight_eq (a := 91500) (b := 92000) (by decide)).symm.trans computed

theorem weightBlock6_134 : weightSum 92000 92500 = 5232 := by
  have computed : fastWeightSum 92000 92500 = 5232 := by decide
  exact (fastWeight_eq (a := 92000) (b := 92500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
