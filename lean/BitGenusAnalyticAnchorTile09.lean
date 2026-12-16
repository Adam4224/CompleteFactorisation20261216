module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock6_75 : weightSum 62500 63000 = 7188 := by
  have computed : fastWeightSum 62500 63000 = 7188 := by decide
  exact (fastWeight_eq (a := 62500) (b := 63000) (by decide)).symm.trans computed

theorem weightBlock6_76 : weightSum 63000 63500 = 7130 := by
  have computed : fastWeightSum 63000 63500 = 7130 := by decide
  exact (fastWeight_eq (a := 63000) (b := 63500) (by decide)).symm.trans computed

theorem weightBlock6_77 : weightSum 63500 64000 = 7557 := by
  have computed : fastWeightSum 63500 64000 = 7557 := by decide
  exact (fastWeight_eq (a := 63500) (b := 64000) (by decide)).symm.trans computed

theorem weightBlock6_78 : weightSum 64000 64500 = 6249 := by
  have computed : fastWeightSum 64000 64500 = 6249 := by decide
  exact (fastWeight_eq (a := 64000) (b := 64500) (by decide)).symm.trans computed

theorem weightBlock6_79 : weightSum 64500 65000 = 6197 := by
  have computed : fastWeightSum 64500 65000 = 6197 := by decide
  exact (fastWeight_eq (a := 64500) (b := 65000) (by decide)).symm.trans computed

theorem weightBlock6_80 : weightSum 65000 65500 = 7226 := by
  have computed : fastWeightSum 65000 65500 = 7226 := by decide
  exact (fastWeight_eq (a := 65000) (b := 65500) (by decide)).symm.trans computed

theorem weightBlock6_81 : weightSum 65500 66000 = 7784 := by
  have computed : fastWeightSum 65500 66000 = 7784 := by decide
  exact (fastWeight_eq (a := 65500) (b := 66000) (by decide)).symm.trans computed

theorem weightBlock6_82 : weightSum 66000 66500 = 5907 := by
  have computed : fastWeightSum 66000 66500 = 5907 := by decide
  exact (fastWeight_eq (a := 66000) (b := 66500) (by decide)).symm.trans computed

theorem weightBlock6_83 : weightSum 66500 67000 = 6765 := by
  have computed : fastWeightSum 66500 67000 = 6765 := by decide
  exact (fastWeight_eq (a := 66500) (b := 67000) (by decide)).symm.trans computed

theorem weightBlock6_84 : weightSum 67000 67500 = 7460 := by
  have computed : fastWeightSum 67000 67500 = 7460 := by decide
  exact (fastWeight_eq (a := 67000) (b := 67500) (by decide)).symm.trans computed

theorem weightBlock6_85 : weightSum 67500 68000 = 7259 := by
  have computed : fastWeightSum 67500 68000 = 7259 := by decide
  exact (fastWeight_eq (a := 67500) (b := 68000) (by decide)).symm.trans computed

theorem weightBlock6_86 : weightSum 68000 68500 = 5440 := by
  have computed : fastWeightSum 68000 68500 = 5440 := by decide
  exact (fastWeight_eq (a := 68000) (b := 68500) (by decide)).symm.trans computed

theorem weightBlock6_87 : weightSum 68500 69000 = 6277 := by
  have computed : fastWeightSum 68500 69000 = 6277 := by decide
  exact (fastWeight_eq (a := 68500) (b := 69000) (by decide)).symm.trans computed

theorem weightBlock6_88 : weightSum 69000 69500 = 6951 := by
  have computed : fastWeightSum 69000 69500 = 6951 := by decide
  exact (fastWeight_eq (a := 69000) (b := 69500) (by decide)).symm.trans computed

theorem weightBlock6_89 : weightSum 69500 70000 = 4748 := by
  have computed : fastWeightSum 69500 70000 = 4748 := by decide
  exact (fastWeight_eq (a := 69500) (b := 70000) (by decide)).symm.trans computed

theorem weightBlock6_90 : weightSum 70000 70500 = 7142 := by
  have computed : fastWeightSum 70000 70500 = 7142 := by decide
  exact (fastWeight_eq (a := 70000) (b := 70500) (by decide)).symm.trans computed

theorem weightBlock6_91 : weightSum 70500 71000 = 6806 := by
  have computed : fastWeightSum 70500 71000 = 6806 := by decide
  exact (fastWeight_eq (a := 70500) (b := 71000) (by decide)).symm.trans computed

theorem weightBlock6_92 : weightSum 71000 71500 = 6902 := by
  have computed : fastWeightSum 71000 71500 = 6902 := by decide
  exact (fastWeight_eq (a := 71000) (b := 71500) (by decide)).symm.trans computed

theorem weightBlock6_93 : weightSum 71500 72000 = 6433 := by
  have computed : fastWeightSum 71500 72000 = 6433 := by decide
  exact (fastWeight_eq (a := 71500) (b := 72000) (by decide)).symm.trans computed

theorem weightBlock6_94 : weightSum 72000 72500 = 6111 := by
  have computed : fastWeightSum 72000 72500 = 6111 := by decide
  exact (fastWeight_eq (a := 72000) (b := 72500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
