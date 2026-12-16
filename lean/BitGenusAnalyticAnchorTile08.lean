module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock6_55 : weightSum 52500 53000 = 9316 := by
  have computed : fastWeightSum 52500 53000 = 9316 := by decide
  exact (fastWeight_eq (a := 52500) (b := 53000) (by decide)).symm.trans computed

theorem weightBlock6_56 : weightSum 53000 53500 = 8290 := by
  have computed : fastWeightSum 53000 53500 = 8290 := by decide
  exact (fastWeight_eq (a := 53000) (b := 53500) (by decide)).symm.trans computed

theorem weightBlock6_57 : weightSum 53500 54000 = 8953 := by
  have computed : fastWeightSum 53500 54000 = 8953 := by decide
  exact (fastWeight_eq (a := 53500) (b := 54000) (by decide)).symm.trans computed

theorem weightBlock6_58 : weightSum 54000 54500 = 8313 := by
  have computed : fastWeightSum 54000 54500 = 8313 := by decide
  exact (fastWeight_eq (a := 54000) (b := 54500) (by decide)).symm.trans computed

theorem weightBlock6_59 : weightSum 54500 55000 = 8246 := by
  have computed : fastWeightSum 54500 55000 = 8246 := by decide
  exact (fastWeight_eq (a := 54500) (b := 55000) (by decide)).symm.trans computed

theorem weightBlock6_60 : weightSum 55000 55500 = 7626 := by
  have computed : fastWeightSum 55000 55500 = 7626 := by decide
  exact (fastWeight_eq (a := 55000) (b := 55500) (by decide)).symm.trans computed

theorem weightBlock6_61 : weightSum 55500 56000 = 9172 := by
  have computed : fastWeightSum 55500 56000 = 9172 := by decide
  exact (fastWeight_eq (a := 55500) (b := 56000) (by decide)).symm.trans computed

theorem weightBlock6_62 : weightSum 56000 56500 = 8027 := by
  have computed : fastWeightSum 56000 56500 = 8027 := by decide
  exact (fastWeight_eq (a := 56000) (b := 56500) (by decide)).symm.trans computed

theorem weightBlock6_63 : weightSum 56500 57000 = 9537 := by
  have computed : fastWeightSum 56500 57000 = 9537 := by decide
  exact (fastWeight_eq (a := 56500) (b := 57000) (by decide)).symm.trans computed

theorem weightBlock6_64 : weightSum 57000 57500 = 7886 := by
  have computed : fastWeightSum 57000 57500 = 7886 := by decide
  exact (fastWeight_eq (a := 57000) (b := 57500) (by decide)).symm.trans computed

theorem weightBlock6_65 : weightSum 57500 58000 = 7988 := by
  have computed : fastWeightSum 57500 58000 = 7988 := by decide
  exact (fastWeight_eq (a := 57500) (b := 58000) (by decide)).symm.trans computed

theorem weightBlock6_66 : weightSum 58000 58500 = 8440 := by
  have computed : fastWeightSum 58000 58500 = 8440 := by decide
  exact (fastWeight_eq (a := 58000) (b := 58500) (by decide)).symm.trans computed

theorem weightBlock6_67 : weightSum 58500 59000 = 6996 := by
  have computed : fastWeightSum 58500 59000 = 6996 := by decide
  exact (fastWeight_eq (a := 58500) (b := 59000) (by decide)).symm.trans computed

theorem weightBlock6_68 : weightSum 59000 59500 = 8977 := by
  have computed : fastWeightSum 59000 59500 = 8977 := by decide
  exact (fastWeight_eq (a := 59000) (b := 59500) (by decide)).symm.trans computed

theorem weightBlock6_69 : weightSum 59500 60000 = 6882 := by
  have computed : fastWeightSum 59500 60000 = 6882 := by decide
  exact (fastWeight_eq (a := 59500) (b := 60000) (by decide)).symm.trans computed

theorem weightBlock6_70 : weightSum 60000 60500 = 7160 := by
  have computed : fastWeightSum 60000 60500 = 7160 := by decide
  exact (fastWeight_eq (a := 60000) (b := 60500) (by decide)).symm.trans computed

theorem weightBlock6_71 : weightSum 60500 61000 = 7432 := by
  have computed : fastWeightSum 60500 61000 = 7432 := by decide
  exact (fastWeight_eq (a := 60500) (b := 61000) (by decide)).symm.trans computed

theorem weightBlock6_72 : weightSum 61000 61500 = 6710 := by
  have computed : fastWeightSum 61000 61500 = 6710 := by decide
  exact (fastWeight_eq (a := 61000) (b := 61500) (by decide)).symm.trans computed

theorem weightBlock6_73 : weightSum 61500 62000 = 7478 := by
  have computed : fastWeightSum 61500 62000 = 7478 := by decide
  exact (fastWeight_eq (a := 61500) (b := 62000) (by decide)).symm.trans computed

theorem weightBlock6_74 : weightSum 62000 62500 = 6933 := by
  have computed : fastWeightSum 62000 62500 = 6933 := by decide
  exact (fastWeight_eq (a := 62000) (b := 62500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
