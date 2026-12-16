module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock6_15 : weightSum 32500 33000 = 15597 := by
  have computed : fastWeightSum 32500 33000 = 15597 := by decide
  exact (fastWeight_eq (a := 32500) (b := 33000) (by decide)).symm.trans computed

theorem weightBlock6_16 : weightSum 33000 33500 = 14460 := by
  have computed : fastWeightSum 33000 33500 = 14460 := by decide
  exact (fastWeight_eq (a := 33000) (b := 33500) (by decide)).symm.trans computed

theorem weightBlock6_17 : weightSum 33500 34000 = 15442 := by
  have computed : fastWeightSum 33500 34000 = 15442 := by decide
  exact (fastWeight_eq (a := 33500) (b := 34000) (by decide)).symm.trans computed

theorem weightBlock6_18 : weightSum 34000 34500 = 13737 := by
  have computed : fastWeightSum 34000 34500 = 13737 := by decide
  exact (fastWeight_eq (a := 34000) (b := 34500) (by decide)).symm.trans computed

theorem weightBlock6_19 : weightSum 34500 35000 = 13556 := by
  have computed : fastWeightSum 34500 35000 = 13556 := by decide
  exact (fastWeight_eq (a := 34500) (b := 35000) (by decide)).symm.trans computed

theorem weightBlock6_20 : weightSum 35000 35500 = 13077 := by
  have computed : fastWeightSum 35000 35500 = 13077 := by decide
  exact (fastWeight_eq (a := 35000) (b := 35500) (by decide)).symm.trans computed

theorem weightBlock6_21 : weightSum 35500 36000 = 12887 := by
  have computed : fastWeightSum 35500 36000 = 12887 := by decide
  exact (fastWeight_eq (a := 35500) (b := 36000) (by decide)).symm.trans computed

theorem weightBlock6_22 : weightSum 36000 36500 = 12715 := by
  have computed : fastWeightSum 36000 36500 = 12715 := by decide
  exact (fastWeight_eq (a := 36000) (b := 36500) (by decide)).symm.trans computed

theorem weightBlock6_23 : weightSum 36500 37000 = 14446 := by
  have computed : fastWeightSum 36500 37000 = 14446 := by decide
  exact (fastWeight_eq (a := 36500) (b := 37000) (by decide)).symm.trans computed

theorem weightBlock6_24 : weightSum 37000 37500 = 12103 := by
  have computed : fastWeightSum 37000 37500 = 12103 := by decide
  exact (fastWeight_eq (a := 37000) (b := 37500) (by decide)).symm.trans computed

theorem weightBlock6_25 : weightSum 37500 38000 = 13015 := by
  have computed : fastWeightSum 37500 38000 = 13015 := by decide
  exact (fastWeight_eq (a := 37500) (b := 38000) (by decide)).symm.trans computed

theorem weightBlock6_26 : weightSum 38000 38500 = 10739 := by
  have computed : fastWeightSum 38000 38500 = 10739 := by decide
  exact (fastWeight_eq (a := 38000) (b := 38500) (by decide)).symm.trans computed

theorem weightBlock6_27 : weightSum 38500 39000 = 12670 := by
  have computed : fastWeightSum 38500 39000 = 12670 := by decide
  exact (fastWeight_eq (a := 38500) (b := 39000) (by decide)).symm.trans computed

theorem weightBlock6_28 : weightSum 39000 39500 = 12256 := by
  have computed : fastWeightSum 39000 39500 = 12256 := by decide
  exact (fastWeight_eq (a := 39000) (b := 39500) (by decide)).symm.trans computed

theorem weightBlock6_29 : weightSum 39500 40000 = 12102 := by
  have computed : fastWeightSum 39500 40000 = 12102 := by decide
  exact (fastWeight_eq (a := 39500) (b := 40000) (by decide)).symm.trans computed

theorem weightBlock6_30 : weightSum 40000 40500 = 10704 := by
  have computed : fastWeightSum 40000 40500 = 10704 := by decide
  exact (fastWeight_eq (a := 40000) (b := 40500) (by decide)).symm.trans computed

theorem weightBlock6_31 : weightSum 40500 41000 = 11064 := by
  have computed : fastWeightSum 40500 41000 = 11064 := by decide
  exact (fastWeight_eq (a := 40500) (b := 41000) (by decide)).symm.trans computed

theorem weightBlock6_32 : weightSum 41000 41500 = 11664 := by
  have computed : fastWeightSum 41000 41500 = 11664 := by decide
  exact (fastWeight_eq (a := 41000) (b := 41500) (by decide)).symm.trans computed

theorem weightBlock6_33 : weightSum 41500 42000 = 12720 := by
  have computed : fastWeightSum 41500 42000 = 12720 := by decide
  exact (fastWeight_eq (a := 41500) (b := 42000) (by decide)).symm.trans computed

theorem weightBlock6_34 : weightSum 42000 42500 = 13038 := by
  have computed : fastWeightSum 42000 42500 = 13038 := by decide
  exact (fastWeight_eq (a := 42000) (b := 42500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
