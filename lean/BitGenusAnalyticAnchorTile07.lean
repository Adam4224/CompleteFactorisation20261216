module

public import BitGenusAnalyticAnchorFast

@[expose] public section

/-! Astra 6.2. Kernel-checked sums on disjoint prime intervals. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem weightBlock6_35 : weightSum 42500 43000 = 11012 := by
  have computed : fastWeightSum 42500 43000 = 11012 := by decide
  exact (fastWeight_eq (a := 42500) (b := 43000) (by decide)).symm.trans computed

theorem weightBlock6_36 : weightSum 43000 43500 = 9271 := by
  have computed : fastWeightSum 43000 43500 = 9271 := by decide
  exact (fastWeight_eq (a := 43000) (b := 43500) (by decide)).symm.trans computed

theorem weightBlock6_37 : weightSum 43500 44000 = 10308 := by
  have computed : fastWeightSum 43500 44000 = 10308 := by decide
  exact (fastWeight_eq (a := 43500) (b := 44000) (by decide)).symm.trans computed

theorem weightBlock6_38 : weightSum 44000 44500 = 10195 := by
  have computed : fastWeightSum 44000 44500 = 10195 := by decide
  exact (fastWeight_eq (a := 44000) (b := 44500) (by decide)).symm.trans computed

theorem weightBlock6_39 : weightSum 44500 45000 = 11425 := by
  have computed : fastWeightSum 44500 45000 = 11425 := by decide
  exact (fastWeight_eq (a := 44500) (b := 45000) (by decide)).symm.trans computed

theorem weightBlock6_40 : weightSum 45000 45500 = 9300 := by
  have computed : fastWeightSum 45000 45500 = 9300 := by decide
  exact (fastWeight_eq (a := 45000) (b := 45500) (by decide)).symm.trans computed

theorem weightBlock6_41 : weightSum 45500 46000 = 9641 := by
  have computed : fastWeightSum 45500 46000 = 9641 := by decide
  exact (fastWeight_eq (a := 45500) (b := 46000) (by decide)).symm.trans computed

theorem weightBlock6_42 : weightSum 46000 46500 = 9752 := by
  have computed : fastWeightSum 46000 46500 = 9752 := by decide
  exact (fastWeight_eq (a := 46000) (b := 46500) (by decide)).symm.trans computed

theorem weightBlock6_43 : weightSum 46500 47000 = 9652 := by
  have computed : fastWeightSum 46500 47000 = 9652 := by decide
  exact (fastWeight_eq (a := 46500) (b := 47000) (by decide)).symm.trans computed

theorem weightBlock6_44 : weightSum 47000 47500 = 9336 := by
  have computed : fastWeightSum 47000 47500 = 9336 := by decide
  exact (fastWeight_eq (a := 47000) (b := 47500) (by decide)).symm.trans computed

theorem weightBlock6_45 : weightSum 47500 48000 = 10709 := by
  have computed : fastWeightSum 47500 48000 = 10709 := by decide
  exact (fastWeight_eq (a := 47500) (b := 48000) (by decide)).symm.trans computed

theorem weightBlock6_46 : weightSum 48000 48500 = 9137 := by
  have computed : fastWeightSum 48000 48500 = 9137 := by decide
  exact (fastWeight_eq (a := 48000) (b := 48500) (by decide)).symm.trans computed

theorem weightBlock6_47 : weightSum 48500 49000 = 9256 := by
  have computed : fastWeightSum 48500 49000 = 9256 := by decide
  exact (fastWeight_eq (a := 48500) (b := 49000) (by decide)).symm.trans computed

theorem weightBlock6_48 : weightSum 49000 49500 = 10384 := by
  have computed : fastWeightSum 49000 49500 = 10384 := by decide
  exact (fastWeight_eq (a := 49000) (b := 49500) (by decide)).symm.trans computed

theorem weightBlock6_49 : weightSum 49500 50000 = 9470 := by
  have computed : fastWeightSum 49500 50000 = 9470 := by decide
  exact (fastWeight_eq (a := 49500) (b := 50000) (by decide)).symm.trans computed

theorem weightBlock6_50 : weightSum 50000 50500 = 9178 := by
  have computed : fastWeightSum 50000 50500 = 9178 := by decide
  exact (fastWeight_eq (a := 50000) (b := 50500) (by decide)).symm.trans computed

theorem weightBlock6_51 : weightSum 50500 51000 = 8493 := by
  have computed : fastWeightSum 50500 51000 = 8493 := by decide
  exact (fastWeight_eq (a := 50500) (b := 51000) (by decide)).symm.trans computed

theorem weightBlock6_52 : weightSum 51000 51500 = 9386 := by
  have computed : fastWeightSum 51000 51500 = 9386 := by decide
  exact (fastWeight_eq (a := 51000) (b := 51500) (by decide)).symm.trans computed

theorem weightBlock6_53 : weightSum 51500 52000 = 9492 := by
  have computed : fastWeightSum 51500 52000 = 9492 := by decide
  exact (fastWeight_eq (a := 51500) (b := 52000) (by decide)).symm.trans computed

theorem weightBlock6_54 : weightSum 52000 52500 = 7678 := by
  have computed : fastWeightSum 52000 52500 = 7678 := by decide
  exact (fastWeight_eq (a := 52000) (b := 52500) (by decide)).symm.trans computed

end BitGenusAnalyticAnchorData
