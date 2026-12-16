module

public import BitGenusAnalyticAnchorTile00
public import BitGenusAnalyticAnchorTile01
public import BitGenusAnalyticAnchorTile02
public import BitGenusAnalyticAnchorTile03
public import BitGenusAnalyticAnchorTile04
public import BitGenusAnalyticAnchorTile05
public import BitGenusAnalyticAnchorTile06
public import BitGenusAnalyticAnchorTile07
public import BitGenusAnalyticAnchorTile08
public import BitGenusAnalyticAnchorTile09
public import BitGenusAnalyticAnchorTile10
public import BitGenusAnalyticAnchorTile11
public import BitGenusAnalyticAnchorTile12

@[expose] public section

/-! Astra 6.2. Finite prime-prefix arithmetic with kernel-checked blocks. -/
namespace BitGenusAnalyticAnchorData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem bitInterval0 : bitSum 0 79 = 91 := bitBlock0_0

theorem weightInterval1 : weightSum 79 160 = 1314637 := weightBlock1_0

theorem bitInterval1 : bitSum 79 160 = 96 := bitBlock1_0

theorem weightInterval2 : weightSum 160 400 = 1599440 := weightBlock2_0

theorem bitInterval2 : bitSum 160 400 = 311 := bitBlock2_0

private theorem weightAccum3_1 : weightSum 400 1400 = 1854599 := by
  rw [weight_split (a := 400) (b := 900) (c := 1400) (by decide) (by decide),
    weightBlock3_0, weightBlock3_1]
theorem weightInterval3 : weightSum 400 1400 = 1854599 := weightAccum3_1

private theorem bitAccum3_1 : bitSum 400 1400 = 1327 := by
  rw [bit_split (a := 400) (b := 900) (c := 1400) (by decide) (by decide),
    bitBlock3_0, bitBlock3_1]
theorem bitInterval3 : bitSum 400 1400 = 1327 := bitAccum3_1

private theorem weightAccum4_1 : weightSum 1400 2400 = 730526 := by
  rw [weight_split (a := 1400) (b := 1900) (c := 2400) (by decide) (by decide),
    weightBlock4_0, weightBlock4_1]
private theorem weightAccum4_2 : weightSum 1400 2900 = 964171 := by
  rw [weight_split (a := 1400) (b := 2400) (c := 2900) (by decide) (by decide),
    weightAccum4_1, weightBlock4_2]
private theorem weightAccum4_3 : weightSum 1400 3400 = 1151484 := by
  rw [weight_split (a := 1400) (b := 2900) (c := 3400) (by decide) (by decide),
    weightAccum4_2, weightBlock4_3]
private theorem weightAccum4_4 : weightSum 1400 3900 = 1319059 := by
  rw [weight_split (a := 1400) (b := 3400) (c := 3900) (by decide) (by decide),
    weightAccum4_3, weightBlock4_4]
private theorem weightAccum4_5 : weightSum 1400 4400 = 1464192 := by
  rw [weight_split (a := 1400) (b := 3900) (c := 4400) (by decide) (by decide),
    weightAccum4_4, weightBlock4_5]
private theorem weightAccum4_6 : weightSum 1400 4900 = 1582897 := by
  rw [weight_split (a := 1400) (b := 4400) (c := 4900) (by decide) (by decide),
    weightAccum4_5, weightBlock4_6]
private theorem weightAccum4_7 : weightSum 1400 5400 = 1696107 := by
  rw [weight_split (a := 1400) (b := 4900) (c := 5400) (by decide) (by decide),
    weightAccum4_6, weightBlock4_7]
private theorem weightAccum4_8 : weightSum 1400 5900 = 1809476 := by
  rw [weight_split (a := 1400) (b := 5400) (c := 5900) (by decide) (by decide),
    weightAccum4_7, weightBlock4_8]
private theorem weightAccum4_9 : weightSum 1400 6000 = 1821258 := by
  rw [weight_split (a := 1400) (b := 5900) (c := 6000) (by decide) (by decide),
    weightAccum4_8, weightBlock4_9]
theorem weightInterval4 : weightSum 1400 6000 = 1821258 := weightAccum4_9

private theorem bitAccum4_1 : bitSum 1400 2400 = 1398 := by
  rw [bit_split (a := 1400) (b := 1900) (c := 2400) (by decide) (by decide),
    bitBlock4_0, bitBlock4_1]
private theorem bitAccum4_2 : bitSum 1400 2900 = 2080 := by
  rw [bit_split (a := 1400) (b := 2400) (c := 2900) (by decide) (by decide),
    bitAccum4_1, bitBlock4_2]
private theorem bitAccum4_3 : bitSum 1400 3400 = 2729 := by
  rw [bit_split (a := 1400) (b := 2900) (c := 3400) (by decide) (by decide),
    bitAccum4_2, bitBlock4_3]
private theorem bitAccum4_4 : bitSum 1400 3900 = 3400 := by
  rw [bit_split (a := 1400) (b := 3400) (c := 3900) (by decide) (by decide),
    bitAccum4_3, bitBlock4_4]
private theorem bitAccum4_5 : bitSum 1400 4400 = 4095 := by
  rw [bit_split (a := 1400) (b := 3900) (c := 4400) (by decide) (by decide),
    bitAccum4_4, bitBlock4_5]
private theorem bitAccum4_6 : bitSum 1400 4900 = 4755 := by
  rw [bit_split (a := 1400) (b := 4400) (c := 4900) (by decide) (by decide),
    bitAccum4_5, bitBlock4_6]
private theorem bitAccum4_7 : bitSum 1400 5400 = 5451 := by
  rw [bit_split (a := 1400) (b := 4900) (c := 5400) (by decide) (by decide),
    bitAccum4_6, bitBlock4_7]
private theorem bitAccum4_8 : bitSum 1400 5900 = 6219 := by
  rw [bit_split (a := 1400) (b := 5400) (c := 5900) (by decide) (by decide),
    bitAccum4_7, bitBlock4_8]
private theorem bitAccum4_9 : bitSum 1400 6000 = 6303 := by
  rw [bit_split (a := 1400) (b := 5900) (c := 6000) (by decide) (by decide),
    bitAccum4_8, bitBlock4_9]
theorem bitInterval4 : bitSum 1400 6000 = 6303 := bitAccum4_9

private theorem weightAccum5_1 : weightSum 6000 7000 = 180400 := by
  rw [weight_split (a := 6000) (b := 6500) (c := 7000) (by decide) (by decide),
    weightBlock5_0, weightBlock5_1]
private theorem weightAccum5_2 : weightSum 6000 7500 = 249414 := by
  rw [weight_split (a := 6000) (b := 7000) (c := 7500) (by decide) (by decide),
    weightAccum5_1, weightBlock5_2]
private theorem weightAccum5_3 : weightSum 6000 8000 = 323230 := by
  rw [weight_split (a := 6000) (b := 7500) (c := 8000) (by decide) (by decide),
    weightAccum5_2, weightBlock5_3]
private theorem weightAccum5_4 : weightSum 6000 8500 = 386406 := by
  rw [weight_split (a := 6000) (b := 8000) (c := 8500) (by decide) (by decide),
    weightAccum5_3, weightBlock5_4]
private theorem weightAccum5_5 : weightSum 6000 9000 = 452828 := by
  rw [weight_split (a := 6000) (b := 8500) (c := 9000) (by decide) (by decide),
    weightAccum5_4, weightBlock5_5]
private theorem weightAccum5_6 : weightSum 6000 9500 = 517685 := by
  rw [weight_split (a := 6000) (b := 9000) (c := 9500) (by decide) (by decide),
    weightAccum5_5, weightBlock5_6]
private theorem weightAccum5_7 : weightSum 6000 10000 = 571056 := by
  rw [weight_split (a := 6000) (b := 9500) (c := 10000) (by decide) (by decide),
    weightAccum5_6, weightBlock5_7]
private theorem weightAccum5_8 : weightSum 6000 10500 = 624764 := by
  rw [weight_split (a := 6000) (b := 10000) (c := 10500) (by decide) (by decide),
    weightAccum5_7, weightBlock5_8]
private theorem weightAccum5_9 : weightSum 6000 11000 = 672220 := by
  rw [weight_split (a := 6000) (b := 10500) (c := 11000) (by decide) (by decide),
    weightAccum5_8, weightBlock5_9]
private theorem weightAccum5_10 : weightSum 6000 11500 = 718445 := by
  rw [weight_split (a := 6000) (b := 11000) (c := 11500) (by decide) (by decide),
    weightAccum5_9, weightBlock5_10]
private theorem weightAccum5_11 : weightSum 6000 12000 = 761802 := by
  rw [weight_split (a := 6000) (b := 11500) (c := 12000) (by decide) (by decide),
    weightAccum5_10, weightBlock5_11]
private theorem weightAccum5_12 : weightSum 6000 12500 = 805891 := by
  rw [weight_split (a := 6000) (b := 12000) (c := 12500) (by decide) (by decide),
    weightAccum5_11, weightBlock5_12]
private theorem weightAccum5_13 : weightSum 6000 13000 = 849093 := by
  rw [weight_split (a := 6000) (b := 12500) (c := 13000) (by decide) (by decide),
    weightAccum5_12, weightBlock5_13]
private theorem weightAccum5_14 : weightSum 6000 13500 = 889142 := by
  rw [weight_split (a := 6000) (b := 13000) (c := 13500) (by decide) (by decide),
    weightAccum5_13, weightBlock5_14]
private theorem weightAccum5_15 : weightSum 6000 14000 = 926970 := by
  rw [weight_split (a := 6000) (b := 13500) (c := 14000) (by decide) (by decide),
    weightAccum5_14, weightBlock5_15]
private theorem weightAccum5_16 : weightSum 6000 14500 = 959262 := by
  rw [weight_split (a := 6000) (b := 14000) (c := 14500) (by decide) (by decide),
    weightAccum5_15, weightBlock5_16]
private theorem weightAccum5_17 : weightSum 6000 15000 = 997285 := by
  rw [weight_split (a := 6000) (b := 14500) (c := 15000) (by decide) (by decide),
    weightAccum5_16, weightBlock5_17]
private theorem weightAccum5_18 : weightSum 6000 15500 = 1034017 := by
  rw [weight_split (a := 6000) (b := 15000) (c := 15500) (by decide) (by decide),
    weightAccum5_17, weightBlock5_18]
private theorem weightAccum5_19 : weightSum 6000 16000 = 1067068 := by
  rw [weight_split (a := 6000) (b := 15500) (c := 16000) (by decide) (by decide),
    weightAccum5_18, weightBlock5_19]
private theorem weightAccum5_20 : weightSum 6000 16500 = 1097864 := by
  rw [weight_split (a := 6000) (b := 16000) (c := 16500) (by decide) (by decide),
    weightAccum5_19, weightBlock5_20]
private theorem weightAccum5_21 : weightSum 6000 17000 = 1126528 := by
  rw [weight_split (a := 6000) (b := 16500) (c := 17000) (by decide) (by decide),
    weightAccum5_20, weightBlock5_21]
private theorem weightAccum5_22 : weightSum 6000 17500 = 1157839 := by
  rw [weight_split (a := 6000) (b := 17000) (c := 17500) (by decide) (by decide),
    weightAccum5_21, weightBlock5_22]
private theorem weightAccum5_23 : weightSum 6000 18000 = 1186007 := by
  rw [weight_split (a := 6000) (b := 17500) (c := 18000) (by decide) (by decide),
    weightAccum5_22, weightBlock5_23]
private theorem weightAccum5_24 : weightSum 6000 18500 = 1215623 := by
  rw [weight_split (a := 6000) (b := 18000) (c := 18500) (by decide) (by decide),
    weightAccum5_23, weightBlock5_24]
private theorem weightAccum5_25 : weightSum 6000 19000 = 1236994 := by
  rw [weight_split (a := 6000) (b := 18500) (c := 19000) (by decide) (by decide),
    weightAccum5_24, weightBlock5_25]
private theorem weightAccum5_26 : weightSum 6000 19500 = 1265047 := by
  rw [weight_split (a := 6000) (b := 19000) (c := 19500) (by decide) (by decide),
    weightAccum5_25, weightBlock5_26]
private theorem weightAccum5_27 : weightSum 6000 20000 = 1290374 := by
  rw [weight_split (a := 6000) (b := 19500) (c := 20000) (by decide) (by decide),
    weightAccum5_26, weightBlock5_27]
private theorem weightAccum5_28 : weightSum 6000 20500 = 1315598 := by
  rw [weight_split (a := 6000) (b := 20000) (c := 20500) (by decide) (by decide),
    weightAccum5_27, weightBlock5_28]
private theorem weightAccum5_29 : weightSum 6000 21000 = 1338273 := by
  rw [weight_split (a := 6000) (b := 20500) (c := 21000) (by decide) (by decide),
    weightAccum5_28, weightBlock5_29]
private theorem weightAccum5_30 : weightSum 6000 21500 = 1362779 := by
  rw [weight_split (a := 6000) (b := 21000) (c := 21500) (by decide) (by decide),
    weightAccum5_29, weightBlock5_30]
private theorem weightAccum5_31 : weightSum 6000 22000 = 1386731 := by
  rw [weight_split (a := 6000) (b := 21500) (c := 22000) (by decide) (by decide),
    weightAccum5_30, weightBlock5_31]
private theorem weightAccum5_32 : weightSum 6000 22500 = 1409701 := by
  rw [weight_split (a := 6000) (b := 22000) (c := 22500) (by decide) (by decide),
    weightAccum5_31, weightBlock5_32]
private theorem weightAccum5_33 : weightSum 6000 23000 = 1431277 := by
  rw [weight_split (a := 6000) (b := 22500) (c := 23000) (by decide) (by decide),
    weightAccum5_32, weightBlock5_33]
private theorem weightAccum5_34 : weightSum 6000 23500 = 1452414 := by
  rw [weight_split (a := 6000) (b := 23000) (c := 23500) (by decide) (by decide),
    weightAccum5_33, weightBlock5_34]
private theorem weightAccum5_35 : weightSum 6000 24000 = 1475608 := by
  rw [weight_split (a := 6000) (b := 23500) (c := 24000) (by decide) (by decide),
    weightAccum5_34, weightBlock5_35]
private theorem weightAccum5_36 : weightSum 6000 24500 = 1496274 := by
  rw [weight_split (a := 6000) (b := 24000) (c := 24500) (by decide) (by decide),
    weightAccum5_35, weightBlock5_36]
private theorem weightAccum5_37 : weightSum 6000 25000 = 1514067 := by
  rw [weight_split (a := 6000) (b := 24500) (c := 25000) (by decide) (by decide),
    weightAccum5_36, weightBlock5_37]
theorem weightInterval5 : weightSum 6000 25000 = 1514067 := weightAccum5_37

private theorem bitAccum5_1 : bitSum 6000 7000 = 1404 := by
  rw [bit_split (a := 6000) (b := 6500) (c := 7000) (by decide) (by decide),
    bitBlock5_0, bitBlock5_1]
private theorem bitAccum5_2 : bitSum 6000 7500 = 2004 := by
  rw [bit_split (a := 6000) (b := 7000) (c := 7500) (by decide) (by decide),
    bitAccum5_1, bitBlock5_2]
private theorem bitAccum5_3 : bitSum 6000 8000 = 2688 := by
  rw [bit_split (a := 6000) (b := 7500) (c := 8000) (by decide) (by decide),
    bitAccum5_2, bitBlock5_3]
private theorem bitAccum5_4 : bitSum 6000 8500 = 3343 := by
  rw [bit_split (a := 6000) (b := 8000) (c := 8500) (by decide) (by decide),
    bitAccum5_3, bitBlock5_4]
private theorem bitAccum5_5 : bitSum 6000 9000 = 4097 := by
  rw [bit_split (a := 6000) (b := 8500) (c := 9000) (by decide) (by decide),
    bitAccum5_4, bitBlock5_5]
private theorem bitAccum5_6 : bitSum 6000 9500 = 4877 := by
  rw [bit_split (a := 6000) (b := 9000) (c := 9500) (by decide) (by decide),
    bitAccum5_5, bitBlock5_6]
private theorem bitAccum5_7 : bitSum 6000 10000 = 5553 := by
  rw [bit_split (a := 6000) (b := 9500) (c := 10000) (by decide) (by decide),
    bitAccum5_6, bitBlock5_7]
private theorem bitAccum5_8 : bitSum 6000 10500 = 6268 := by
  rw [bit_split (a := 6000) (b := 10000) (c := 10500) (by decide) (by decide),
    bitAccum5_7, bitBlock5_8]
private theorem bitAccum5_9 : bitSum 6000 11000 = 6931 := by
  rw [bit_split (a := 6000) (b := 10500) (c := 11000) (by decide) (by decide),
    bitAccum5_8, bitBlock5_9]
private theorem bitAccum5_10 : bitSum 6000 11500 = 7607 := by
  rw [bit_split (a := 6000) (b := 11000) (c := 11500) (by decide) (by decide),
    bitAccum5_9, bitBlock5_10]
private theorem bitAccum5_11 : bitSum 6000 12000 = 8270 := by
  rw [bit_split (a := 6000) (b := 11500) (c := 12000) (by decide) (by decide),
    bitAccum5_10, bitBlock5_11]
private theorem bitAccum5_12 : bitSum 6000 12500 = 8972 := by
  rw [bit_split (a := 6000) (b := 12000) (c := 12500) (by decide) (by decide),
    bitAccum5_11, bitBlock5_12]
private theorem bitAccum5_13 : bitSum 6000 13000 = 9687 := by
  rw [bit_split (a := 6000) (b := 12500) (c := 13000) (by decide) (by decide),
    bitAccum5_12, bitBlock5_13]
private theorem bitAccum5_14 : bitSum 6000 13500 = 10376 := by
  rw [bit_split (a := 6000) (b := 13000) (c := 13500) (by decide) (by decide),
    bitAccum5_13, bitBlock5_14]
private theorem bitAccum5_15 : bitSum 6000 14000 = 11052 := by
  rw [bit_split (a := 6000) (b := 13500) (c := 14000) (by decide) (by decide),
    bitAccum5_14, bitBlock5_15]
private theorem bitAccum5_16 : bitSum 6000 14500 = 11650 := by
  rw [bit_split (a := 6000) (b := 14000) (c := 14500) (by decide) (by decide),
    bitAccum5_15, bitBlock5_16]
private theorem bitAccum5_17 : bitSum 6000 15000 = 12378 := by
  rw [bit_split (a := 6000) (b := 14500) (c := 15000) (by decide) (by decide),
    bitAccum5_16, bitBlock5_17]
private theorem bitAccum5_18 : bitSum 6000 15500 = 13106 := by
  rw [bit_split (a := 6000) (b := 15000) (c := 15500) (by decide) (by decide),
    bitAccum5_17, bitBlock5_18]
private theorem bitAccum5_19 : bitSum 6000 16000 = 13782 := by
  rw [bit_split (a := 6000) (b := 15500) (c := 16000) (by decide) (by decide),
    bitAccum5_18, bitBlock5_19]
private theorem bitAccum5_20 : bitSum 6000 16500 = 14444 := by
  rw [bit_split (a := 6000) (b := 16000) (c := 16500) (by decide) (by decide),
    bitAccum5_19, bitBlock5_20]
private theorem bitAccum5_21 : bitSum 6000 17000 = 15116 := by
  rw [bit_split (a := 6000) (b := 16500) (c := 17000) (by decide) (by decide),
    bitAccum5_20, bitBlock5_21]
private theorem bitAccum5_22 : bitSum 6000 17500 = 15872 := by
  rw [bit_split (a := 6000) (b := 17000) (c := 17500) (by decide) (by decide),
    bitAccum5_21, bitBlock5_22]
private theorem bitAccum5_23 : bitSum 6000 18000 = 16572 := by
  rw [bit_split (a := 6000) (b := 17500) (c := 18000) (by decide) (by decide),
    bitAccum5_22, bitBlock5_23]
private theorem bitAccum5_24 : bitSum 6000 18500 = 17328 := by
  rw [bit_split (a := 6000) (b := 18000) (c := 18500) (by decide) (by decide),
    bitAccum5_23, bitBlock5_24]
private theorem bitAccum5_25 : bitSum 6000 19000 = 17888 := by
  rw [bit_split (a := 6000) (b := 18500) (c := 19000) (by decide) (by decide),
    bitAccum5_24, bitBlock5_25]
private theorem bitAccum5_26 : bitSum 6000 19500 = 18644 := by
  rw [bit_split (a := 6000) (b := 19000) (c := 19500) (by decide) (by decide),
    bitAccum5_25, bitBlock5_26]
private theorem bitAccum5_27 : bitSum 6000 20000 = 19344 := by
  rw [bit_split (a := 6000) (b := 19500) (c := 20000) (by decide) (by decide),
    bitAccum5_26, bitBlock5_27]
private theorem bitAccum5_28 : bitSum 6000 20500 = 20058 := by
  rw [bit_split (a := 6000) (b := 20000) (c := 20500) (by decide) (by decide),
    bitAccum5_27, bitBlock5_28]
private theorem bitAccum5_29 : bitSum 6000 21000 = 20716 := by
  rw [bit_split (a := 6000) (b := 20500) (c := 21000) (by decide) (by decide),
    bitAccum5_28, bitBlock5_29]
private theorem bitAccum5_30 : bitSum 6000 21500 = 21444 := by
  rw [bit_split (a := 6000) (b := 21000) (c := 21500) (by decide) (by decide),
    bitAccum5_29, bitBlock5_30]
private theorem bitAccum5_31 : bitSum 6000 22000 = 22172 := by
  rw [bit_split (a := 6000) (b := 21500) (c := 22000) (by decide) (by decide),
    bitAccum5_30, bitBlock5_31]
private theorem bitAccum5_32 : bitSum 6000 22500 = 22886 := by
  rw [bit_split (a := 6000) (b := 22000) (c := 22500) (by decide) (by decide),
    bitAccum5_31, bitBlock5_32]
private theorem bitAccum5_33 : bitSum 6000 23000 = 23572 := by
  rw [bit_split (a := 6000) (b := 22500) (c := 23000) (by decide) (by decide),
    bitAccum5_32, bitBlock5_33]
private theorem bitAccum5_34 : bitSum 6000 23500 = 24258 := by
  rw [bit_split (a := 6000) (b := 23000) (c := 23500) (by decide) (by decide),
    bitAccum5_33, bitBlock5_34]
private theorem bitAccum5_35 : bitSum 6000 24000 = 25028 := by
  rw [bit_split (a := 6000) (b := 23500) (c := 24000) (by decide) (by decide),
    bitAccum5_34, bitBlock5_35]
private theorem bitAccum5_36 : bitSum 6000 24500 = 25728 := by
  rw [bit_split (a := 6000) (b := 24000) (c := 24500) (by decide) (by decide),
    bitAccum5_35, bitBlock5_36]
private theorem bitAccum5_37 : bitSum 6000 25000 = 26344 := by
  rw [bit_split (a := 6000) (b := 24500) (c := 25000) (by decide) (by decide),
    bitAccum5_36, bitBlock5_37]
theorem bitInterval5 : bitSum 6000 25000 = 26344 := bitAccum5_37

private theorem weightAccum6_1 : weightSum 25000 26000 = 38468 := by
  rw [weight_split (a := 25000) (b := 25500) (c := 26000) (by decide) (by decide),
    weightBlock6_0, weightBlock6_1]
private theorem weightAccum6_2 : weightSum 25000 26500 = 57536 := by
  rw [weight_split (a := 25000) (b := 26000) (c := 26500) (by decide) (by decide),
    weightAccum6_1, weightBlock6_2]
private theorem weightAccum6_3 : weightSum 25000 27000 = 76620 := by
  rw [weight_split (a := 25000) (b := 26500) (c := 27000) (by decide) (by decide),
    weightAccum6_2, weightBlock6_3]
private theorem weightAccum6_4 : weightSum 25000 27500 = 92421 := by
  rw [weight_split (a := 25000) (b := 27000) (c := 27500) (by decide) (by decide),
    weightAccum6_3, weightBlock6_4]
private theorem weightAccum6_5 : weightSum 25000 28000 = 110820 := by
  rw [weight_split (a := 25000) (b := 27500) (c := 28000) (by decide) (by decide),
    weightAccum6_4, weightBlock6_5]
private theorem weightAccum6_6 : weightSum 25000 28500 = 126772 := by
  rw [weight_split (a := 25000) (b := 28000) (c := 28500) (by decide) (by decide),
    weightAccum6_5, weightBlock6_6]
private theorem weightAccum6_7 : weightSum 25000 29000 = 145253 := by
  rw [weight_split (a := 25000) (b := 28500) (c := 29000) (by decide) (by decide),
    weightAccum6_6, weightBlock6_7]
private theorem weightAccum6_8 : weightSum 25000 29500 = 162377 := by
  rw [weight_split (a := 25000) (b := 29000) (c := 29500) (by decide) (by decide),
    weightAccum6_7, weightBlock6_8]
private theorem weightAccum6_9 : weightSum 25000 30000 = 176522 := by
  rw [weight_split (a := 25000) (b := 29500) (c := 30000) (by decide) (by decide),
    weightAccum6_8, weightBlock6_9]
private theorem weightAccum6_10 : weightSum 25000 30500 = 192419 := by
  rw [weight_split (a := 25000) (b := 30000) (c := 30500) (by decide) (by decide),
    weightAccum6_9, weightBlock6_10]
private theorem weightAccum6_11 : weightSum 25000 31000 = 207726 := by
  rw [weight_split (a := 25000) (b := 30500) (c := 31000) (by decide) (by decide),
    weightAccum6_10, weightBlock6_11]
private theorem weightAccum6_12 : weightSum 25000 31500 = 223441 := by
  rw [weight_split (a := 25000) (b := 31000) (c := 31500) (by decide) (by decide),
    weightAccum6_11, weightBlock6_12]
private theorem weightAccum6_13 : weightSum 25000 32000 = 237015 := by
  rw [weight_split (a := 25000) (b := 31500) (c := 32000) (by decide) (by decide),
    weightAccum6_12, weightBlock6_13]
private theorem weightAccum6_14 : weightSum 25000 32500 = 254097 := by
  rw [weight_split (a := 25000) (b := 32000) (c := 32500) (by decide) (by decide),
    weightAccum6_13, weightBlock6_14]
private theorem weightAccum6_15 : weightSum 25000 33000 = 269694 := by
  rw [weight_split (a := 25000) (b := 32500) (c := 33000) (by decide) (by decide),
    weightAccum6_14, weightBlock6_15]
private theorem weightAccum6_16 : weightSum 25000 33500 = 284154 := by
  rw [weight_split (a := 25000) (b := 33000) (c := 33500) (by decide) (by decide),
    weightAccum6_15, weightBlock6_16]
private theorem weightAccum6_17 : weightSum 25000 34000 = 299596 := by
  rw [weight_split (a := 25000) (b := 33500) (c := 34000) (by decide) (by decide),
    weightAccum6_16, weightBlock6_17]
private theorem weightAccum6_18 : weightSum 25000 34500 = 313333 := by
  rw [weight_split (a := 25000) (b := 34000) (c := 34500) (by decide) (by decide),
    weightAccum6_17, weightBlock6_18]
private theorem weightAccum6_19 : weightSum 25000 35000 = 326889 := by
  rw [weight_split (a := 25000) (b := 34500) (c := 35000) (by decide) (by decide),
    weightAccum6_18, weightBlock6_19]
private theorem weightAccum6_20 : weightSum 25000 35500 = 339966 := by
  rw [weight_split (a := 25000) (b := 35000) (c := 35500) (by decide) (by decide),
    weightAccum6_19, weightBlock6_20]
private theorem weightAccum6_21 : weightSum 25000 36000 = 352853 := by
  rw [weight_split (a := 25000) (b := 35500) (c := 36000) (by decide) (by decide),
    weightAccum6_20, weightBlock6_21]
private theorem weightAccum6_22 : weightSum 25000 36500 = 365568 := by
  rw [weight_split (a := 25000) (b := 36000) (c := 36500) (by decide) (by decide),
    weightAccum6_21, weightBlock6_22]
private theorem weightAccum6_23 : weightSum 25000 37000 = 380014 := by
  rw [weight_split (a := 25000) (b := 36500) (c := 37000) (by decide) (by decide),
    weightAccum6_22, weightBlock6_23]
private theorem weightAccum6_24 : weightSum 25000 37500 = 392117 := by
  rw [weight_split (a := 25000) (b := 37000) (c := 37500) (by decide) (by decide),
    weightAccum6_23, weightBlock6_24]
private theorem weightAccum6_25 : weightSum 25000 38000 = 405132 := by
  rw [weight_split (a := 25000) (b := 37500) (c := 38000) (by decide) (by decide),
    weightAccum6_24, weightBlock6_25]
private theorem weightAccum6_26 : weightSum 25000 38500 = 415871 := by
  rw [weight_split (a := 25000) (b := 38000) (c := 38500) (by decide) (by decide),
    weightAccum6_25, weightBlock6_26]
private theorem weightAccum6_27 : weightSum 25000 39000 = 428541 := by
  rw [weight_split (a := 25000) (b := 38500) (c := 39000) (by decide) (by decide),
    weightAccum6_26, weightBlock6_27]
private theorem weightAccum6_28 : weightSum 25000 39500 = 440797 := by
  rw [weight_split (a := 25000) (b := 39000) (c := 39500) (by decide) (by decide),
    weightAccum6_27, weightBlock6_28]
private theorem weightAccum6_29 : weightSum 25000 40000 = 452899 := by
  rw [weight_split (a := 25000) (b := 39500) (c := 40000) (by decide) (by decide),
    weightAccum6_28, weightBlock6_29]
private theorem weightAccum6_30 : weightSum 25000 40500 = 463603 := by
  rw [weight_split (a := 25000) (b := 40000) (c := 40500) (by decide) (by decide),
    weightAccum6_29, weightBlock6_30]
private theorem weightAccum6_31 : weightSum 25000 41000 = 474667 := by
  rw [weight_split (a := 25000) (b := 40500) (c := 41000) (by decide) (by decide),
    weightAccum6_30, weightBlock6_31]
private theorem weightAccum6_32 : weightSum 25000 41500 = 486331 := by
  rw [weight_split (a := 25000) (b := 41000) (c := 41500) (by decide) (by decide),
    weightAccum6_31, weightBlock6_32]
private theorem weightAccum6_33 : weightSum 25000 42000 = 499051 := by
  rw [weight_split (a := 25000) (b := 41500) (c := 42000) (by decide) (by decide),
    weightAccum6_32, weightBlock6_33]
private theorem weightAccum6_34 : weightSum 25000 42500 = 512089 := by
  rw [weight_split (a := 25000) (b := 42000) (c := 42500) (by decide) (by decide),
    weightAccum6_33, weightBlock6_34]
private theorem weightAccum6_35 : weightSum 25000 43000 = 523101 := by
  rw [weight_split (a := 25000) (b := 42500) (c := 43000) (by decide) (by decide),
    weightAccum6_34, weightBlock6_35]
private theorem weightAccum6_36 : weightSum 25000 43500 = 532372 := by
  rw [weight_split (a := 25000) (b := 43000) (c := 43500) (by decide) (by decide),
    weightAccum6_35, weightBlock6_36]
private theorem weightAccum6_37 : weightSum 25000 44000 = 542680 := by
  rw [weight_split (a := 25000) (b := 43500) (c := 44000) (by decide) (by decide),
    weightAccum6_36, weightBlock6_37]
private theorem weightAccum6_38 : weightSum 25000 44500 = 552875 := by
  rw [weight_split (a := 25000) (b := 44000) (c := 44500) (by decide) (by decide),
    weightAccum6_37, weightBlock6_38]
private theorem weightAccum6_39 : weightSum 25000 45000 = 564300 := by
  rw [weight_split (a := 25000) (b := 44500) (c := 45000) (by decide) (by decide),
    weightAccum6_38, weightBlock6_39]
private theorem weightAccum6_40 : weightSum 25000 45500 = 573600 := by
  rw [weight_split (a := 25000) (b := 45000) (c := 45500) (by decide) (by decide),
    weightAccum6_39, weightBlock6_40]
private theorem weightAccum6_41 : weightSum 25000 46000 = 583241 := by
  rw [weight_split (a := 25000) (b := 45500) (c := 46000) (by decide) (by decide),
    weightAccum6_40, weightBlock6_41]
private theorem weightAccum6_42 : weightSum 25000 46500 = 592993 := by
  rw [weight_split (a := 25000) (b := 46000) (c := 46500) (by decide) (by decide),
    weightAccum6_41, weightBlock6_42]
private theorem weightAccum6_43 : weightSum 25000 47000 = 602645 := by
  rw [weight_split (a := 25000) (b := 46500) (c := 47000) (by decide) (by decide),
    weightAccum6_42, weightBlock6_43]
private theorem weightAccum6_44 : weightSum 25000 47500 = 611981 := by
  rw [weight_split (a := 25000) (b := 47000) (c := 47500) (by decide) (by decide),
    weightAccum6_43, weightBlock6_44]
private theorem weightAccum6_45 : weightSum 25000 48000 = 622690 := by
  rw [weight_split (a := 25000) (b := 47500) (c := 48000) (by decide) (by decide),
    weightAccum6_44, weightBlock6_45]
private theorem weightAccum6_46 : weightSum 25000 48500 = 631827 := by
  rw [weight_split (a := 25000) (b := 48000) (c := 48500) (by decide) (by decide),
    weightAccum6_45, weightBlock6_46]
private theorem weightAccum6_47 : weightSum 25000 49000 = 641083 := by
  rw [weight_split (a := 25000) (b := 48500) (c := 49000) (by decide) (by decide),
    weightAccum6_46, weightBlock6_47]
private theorem weightAccum6_48 : weightSum 25000 49500 = 651467 := by
  rw [weight_split (a := 25000) (b := 49000) (c := 49500) (by decide) (by decide),
    weightAccum6_47, weightBlock6_48]
private theorem weightAccum6_49 : weightSum 25000 50000 = 660937 := by
  rw [weight_split (a := 25000) (b := 49500) (c := 50000) (by decide) (by decide),
    weightAccum6_48, weightBlock6_49]
private theorem weightAccum6_50 : weightSum 25000 50500 = 670115 := by
  rw [weight_split (a := 25000) (b := 50000) (c := 50500) (by decide) (by decide),
    weightAccum6_49, weightBlock6_50]
private theorem weightAccum6_51 : weightSum 25000 51000 = 678608 := by
  rw [weight_split (a := 25000) (b := 50500) (c := 51000) (by decide) (by decide),
    weightAccum6_50, weightBlock6_51]
private theorem weightAccum6_52 : weightSum 25000 51500 = 687994 := by
  rw [weight_split (a := 25000) (b := 51000) (c := 51500) (by decide) (by decide),
    weightAccum6_51, weightBlock6_52]
private theorem weightAccum6_53 : weightSum 25000 52000 = 697486 := by
  rw [weight_split (a := 25000) (b := 51500) (c := 52000) (by decide) (by decide),
    weightAccum6_52, weightBlock6_53]
private theorem weightAccum6_54 : weightSum 25000 52500 = 705164 := by
  rw [weight_split (a := 25000) (b := 52000) (c := 52500) (by decide) (by decide),
    weightAccum6_53, weightBlock6_54]
private theorem weightAccum6_55 : weightSum 25000 53000 = 714480 := by
  rw [weight_split (a := 25000) (b := 52500) (c := 53000) (by decide) (by decide),
    weightAccum6_54, weightBlock6_55]
private theorem weightAccum6_56 : weightSum 25000 53500 = 722770 := by
  rw [weight_split (a := 25000) (b := 53000) (c := 53500) (by decide) (by decide),
    weightAccum6_55, weightBlock6_56]
private theorem weightAccum6_57 : weightSum 25000 54000 = 731723 := by
  rw [weight_split (a := 25000) (b := 53500) (c := 54000) (by decide) (by decide),
    weightAccum6_56, weightBlock6_57]
private theorem weightAccum6_58 : weightSum 25000 54500 = 740036 := by
  rw [weight_split (a := 25000) (b := 54000) (c := 54500) (by decide) (by decide),
    weightAccum6_57, weightBlock6_58]
private theorem weightAccum6_59 : weightSum 25000 55000 = 748282 := by
  rw [weight_split (a := 25000) (b := 54500) (c := 55000) (by decide) (by decide),
    weightAccum6_58, weightBlock6_59]
private theorem weightAccum6_60 : weightSum 25000 55500 = 755908 := by
  rw [weight_split (a := 25000) (b := 55000) (c := 55500) (by decide) (by decide),
    weightAccum6_59, weightBlock6_60]
private theorem weightAccum6_61 : weightSum 25000 56000 = 765080 := by
  rw [weight_split (a := 25000) (b := 55500) (c := 56000) (by decide) (by decide),
    weightAccum6_60, weightBlock6_61]
private theorem weightAccum6_62 : weightSum 25000 56500 = 773107 := by
  rw [weight_split (a := 25000) (b := 56000) (c := 56500) (by decide) (by decide),
    weightAccum6_61, weightBlock6_62]
private theorem weightAccum6_63 : weightSum 25000 57000 = 782644 := by
  rw [weight_split (a := 25000) (b := 56500) (c := 57000) (by decide) (by decide),
    weightAccum6_62, weightBlock6_63]
private theorem weightAccum6_64 : weightSum 25000 57500 = 790530 := by
  rw [weight_split (a := 25000) (b := 57000) (c := 57500) (by decide) (by decide),
    weightAccum6_63, weightBlock6_64]
private theorem weightAccum6_65 : weightSum 25000 58000 = 798518 := by
  rw [weight_split (a := 25000) (b := 57500) (c := 58000) (by decide) (by decide),
    weightAccum6_64, weightBlock6_65]
private theorem weightAccum6_66 : weightSum 25000 58500 = 806958 := by
  rw [weight_split (a := 25000) (b := 58000) (c := 58500) (by decide) (by decide),
    weightAccum6_65, weightBlock6_66]
private theorem weightAccum6_67 : weightSum 25000 59000 = 813954 := by
  rw [weight_split (a := 25000) (b := 58500) (c := 59000) (by decide) (by decide),
    weightAccum6_66, weightBlock6_67]
private theorem weightAccum6_68 : weightSum 25000 59500 = 822931 := by
  rw [weight_split (a := 25000) (b := 59000) (c := 59500) (by decide) (by decide),
    weightAccum6_67, weightBlock6_68]
private theorem weightAccum6_69 : weightSum 25000 60000 = 829813 := by
  rw [weight_split (a := 25000) (b := 59500) (c := 60000) (by decide) (by decide),
    weightAccum6_68, weightBlock6_69]
private theorem weightAccum6_70 : weightSum 25000 60500 = 836973 := by
  rw [weight_split (a := 25000) (b := 60000) (c := 60500) (by decide) (by decide),
    weightAccum6_69, weightBlock6_70]
private theorem weightAccum6_71 : weightSum 25000 61000 = 844405 := by
  rw [weight_split (a := 25000) (b := 60500) (c := 61000) (by decide) (by decide),
    weightAccum6_70, weightBlock6_71]
private theorem weightAccum6_72 : weightSum 25000 61500 = 851115 := by
  rw [weight_split (a := 25000) (b := 61000) (c := 61500) (by decide) (by decide),
    weightAccum6_71, weightBlock6_72]
private theorem weightAccum6_73 : weightSum 25000 62000 = 858593 := by
  rw [weight_split (a := 25000) (b := 61500) (c := 62000) (by decide) (by decide),
    weightAccum6_72, weightBlock6_73]
private theorem weightAccum6_74 : weightSum 25000 62500 = 865526 := by
  rw [weight_split (a := 25000) (b := 62000) (c := 62500) (by decide) (by decide),
    weightAccum6_73, weightBlock6_74]
private theorem weightAccum6_75 : weightSum 25000 63000 = 872714 := by
  rw [weight_split (a := 25000) (b := 62500) (c := 63000) (by decide) (by decide),
    weightAccum6_74, weightBlock6_75]
private theorem weightAccum6_76 : weightSum 25000 63500 = 879844 := by
  rw [weight_split (a := 25000) (b := 63000) (c := 63500) (by decide) (by decide),
    weightAccum6_75, weightBlock6_76]
private theorem weightAccum6_77 : weightSum 25000 64000 = 887401 := by
  rw [weight_split (a := 25000) (b := 63500) (c := 64000) (by decide) (by decide),
    weightAccum6_76, weightBlock6_77]
private theorem weightAccum6_78 : weightSum 25000 64500 = 893650 := by
  rw [weight_split (a := 25000) (b := 64000) (c := 64500) (by decide) (by decide),
    weightAccum6_77, weightBlock6_78]
private theorem weightAccum6_79 : weightSum 25000 65000 = 899847 := by
  rw [weight_split (a := 25000) (b := 64500) (c := 65000) (by decide) (by decide),
    weightAccum6_78, weightBlock6_79]
private theorem weightAccum6_80 : weightSum 25000 65500 = 907073 := by
  rw [weight_split (a := 25000) (b := 65000) (c := 65500) (by decide) (by decide),
    weightAccum6_79, weightBlock6_80]
private theorem weightAccum6_81 : weightSum 25000 66000 = 914857 := by
  rw [weight_split (a := 25000) (b := 65500) (c := 66000) (by decide) (by decide),
    weightAccum6_80, weightBlock6_81]
private theorem weightAccum6_82 : weightSum 25000 66500 = 920764 := by
  rw [weight_split (a := 25000) (b := 66000) (c := 66500) (by decide) (by decide),
    weightAccum6_81, weightBlock6_82]
private theorem weightAccum6_83 : weightSum 25000 67000 = 927529 := by
  rw [weight_split (a := 25000) (b := 66500) (c := 67000) (by decide) (by decide),
    weightAccum6_82, weightBlock6_83]
private theorem weightAccum6_84 : weightSum 25000 67500 = 934989 := by
  rw [weight_split (a := 25000) (b := 67000) (c := 67500) (by decide) (by decide),
    weightAccum6_83, weightBlock6_84]
private theorem weightAccum6_85 : weightSum 25000 68000 = 942248 := by
  rw [weight_split (a := 25000) (b := 67500) (c := 68000) (by decide) (by decide),
    weightAccum6_84, weightBlock6_85]
private theorem weightAccum6_86 : weightSum 25000 68500 = 947688 := by
  rw [weight_split (a := 25000) (b := 68000) (c := 68500) (by decide) (by decide),
    weightAccum6_85, weightBlock6_86]
private theorem weightAccum6_87 : weightSum 25000 69000 = 953965 := by
  rw [weight_split (a := 25000) (b := 68500) (c := 69000) (by decide) (by decide),
    weightAccum6_86, weightBlock6_87]
private theorem weightAccum6_88 : weightSum 25000 69500 = 960916 := by
  rw [weight_split (a := 25000) (b := 69000) (c := 69500) (by decide) (by decide),
    weightAccum6_87, weightBlock6_88]
private theorem weightAccum6_89 : weightSum 25000 70000 = 965664 := by
  rw [weight_split (a := 25000) (b := 69500) (c := 70000) (by decide) (by decide),
    weightAccum6_88, weightBlock6_89]
private theorem weightAccum6_90 : weightSum 25000 70500 = 972806 := by
  rw [weight_split (a := 25000) (b := 70000) (c := 70500) (by decide) (by decide),
    weightAccum6_89, weightBlock6_90]
private theorem weightAccum6_91 : weightSum 25000 71000 = 979612 := by
  rw [weight_split (a := 25000) (b := 70500) (c := 71000) (by decide) (by decide),
    weightAccum6_90, weightBlock6_91]
private theorem weightAccum6_92 : weightSum 25000 71500 = 986514 := by
  rw [weight_split (a := 25000) (b := 71000) (c := 71500) (by decide) (by decide),
    weightAccum6_91, weightBlock6_92]
private theorem weightAccum6_93 : weightSum 25000 72000 = 992947 := by
  rw [weight_split (a := 25000) (b := 71500) (c := 72000) (by decide) (by decide),
    weightAccum6_92, weightBlock6_93]
private theorem weightAccum6_94 : weightSum 25000 72500 = 999058 := by
  rw [weight_split (a := 25000) (b := 72000) (c := 72500) (by decide) (by decide),
    weightAccum6_93, weightBlock6_94]
private theorem weightAccum6_95 : weightSum 25000 73000 = 1005405 := by
  rw [weight_split (a := 25000) (b := 72500) (c := 73000) (by decide) (by decide),
    weightAccum6_94, weightBlock6_95]
private theorem weightAccum6_96 : weightSum 25000 73500 = 1010748 := by
  rw [weight_split (a := 25000) (b := 73000) (c := 73500) (by decide) (by decide),
    weightAccum6_95, weightBlock6_96]
private theorem weightAccum6_97 : weightSum 25000 74000 = 1016735 := by
  rw [weight_split (a := 25000) (b := 73500) (c := 74000) (by decide) (by decide),
    weightAccum6_96, weightBlock6_97]
private theorem weightAccum6_98 : weightSum 25000 74500 = 1022951 := by
  rw [weight_split (a := 25000) (b := 74000) (c := 74500) (by decide) (by decide),
    weightAccum6_97, weightBlock6_98]
private theorem weightAccum6_99 : weightSum 25000 75000 = 1029129 := by
  rw [weight_split (a := 25000) (b := 74500) (c := 75000) (by decide) (by decide),
    weightAccum6_98, weightBlock6_99]
private theorem weightAccum6_100 : weightSum 25000 75500 = 1034730 := by
  rw [weight_split (a := 25000) (b := 75000) (c := 75500) (by decide) (by decide),
    weightAccum6_99, weightBlock6_100]
private theorem weightAccum6_101 : weightSum 25000 76000 = 1041226 := by
  rw [weight_split (a := 25000) (b := 75500) (c := 76000) (by decide) (by decide),
    weightAccum6_100, weightBlock6_101]
private theorem weightAccum6_102 : weightSum 25000 76500 = 1046624 := by
  rw [weight_split (a := 25000) (b := 76000) (c := 76500) (by decide) (by decide),
    weightAccum6_101, weightBlock6_102]
private theorem weightAccum6_103 : weightSum 25000 77000 = 1052121 := by
  rw [weight_split (a := 25000) (b := 76500) (c := 77000) (by decide) (by decide),
    weightAccum6_102, weightBlock6_103]
private theorem weightAccum6_104 : weightSum 25000 77500 = 1058101 := by
  rw [weight_split (a := 25000) (b := 77000) (c := 77500) (by decide) (by decide),
    weightAccum6_103, weightBlock6_104]
private theorem weightAccum6_105 : weightSum 25000 78000 = 1064424 := by
  rw [weight_split (a := 25000) (b := 77500) (c := 78000) (by decide) (by decide),
    weightAccum6_104, weightBlock6_105]
private theorem weightAccum6_106 : weightSum 25000 78500 = 1069553 := by
  rw [weight_split (a := 25000) (b := 78000) (c := 78500) (by decide) (by decide),
    weightAccum6_105, weightBlock6_106]
private theorem weightAccum6_107 : weightSum 25000 79000 = 1075163 := by
  rw [weight_split (a := 25000) (b := 78500) (c := 79000) (by decide) (by decide),
    weightAccum6_106, weightBlock6_107]
private theorem weightAccum6_108 : weightSum 25000 79500 = 1080612 := by
  rw [weight_split (a := 25000) (b := 79000) (c := 79500) (by decide) (by decide),
    weightAccum6_107, weightBlock6_108]
private theorem weightAccum6_109 : weightSum 25000 80000 = 1086660 := by
  rw [weight_split (a := 25000) (b := 79500) (c := 80000) (by decide) (by decide),
    weightAccum6_108, weightBlock6_109]
private theorem weightAccum6_110 : weightSum 25000 80500 = 1091910 := by
  rw [weight_split (a := 25000) (b := 80000) (c := 80500) (by decide) (by decide),
    weightAccum6_109, weightBlock6_110]
private theorem weightAccum6_111 : weightSum 25000 81000 = 1097625 := by
  rw [weight_split (a := 25000) (b := 80500) (c := 81000) (by decide) (by decide),
    weightAccum6_110, weightBlock6_111]
private theorem weightAccum6_112 : weightSum 25000 81500 = 1103191 := by
  rw [weight_split (a := 25000) (b := 81000) (c := 81500) (by decide) (by decide),
    weightAccum6_111, weightBlock6_112]
private theorem weightAccum6_113 : weightSum 25000 82000 = 1108970 := by
  rw [weight_split (a := 25000) (b := 81500) (c := 82000) (by decide) (by decide),
    weightAccum6_112, weightBlock6_113]
private theorem weightAccum6_114 : weightSum 25000 82500 = 1114826 := by
  rw [weight_split (a := 25000) (b := 82000) (c := 82500) (by decide) (by decide),
    weightAccum6_113, weightBlock6_114]
private theorem weightAccum6_115 : weightSum 25000 83000 = 1119801 := by
  rw [weight_split (a := 25000) (b := 82500) (c := 83000) (by decide) (by decide),
    weightAccum6_114, weightBlock6_115]
private theorem weightAccum6_116 : weightSum 25000 83500 = 1125349 := by
  rw [weight_split (a := 25000) (b := 83000) (c := 83500) (by decide) (by decide),
    weightAccum6_115, weightBlock6_116]
private theorem weightAccum6_117 : weightSum 25000 84000 = 1129909 := by
  rw [weight_split (a := 25000) (b := 83500) (c := 84000) (by decide) (by decide),
    weightAccum6_116, weightBlock6_117]
private theorem weightAccum6_118 : weightSum 25000 84500 = 1135504 := by
  rw [weight_split (a := 25000) (b := 84000) (c := 84500) (by decide) (by decide),
    weightAccum6_117, weightBlock6_118]
private theorem weightAccum6_119 : weightSum 25000 85000 = 1140245 := by
  rw [weight_split (a := 25000) (b := 84500) (c := 85000) (by decide) (by decide),
    weightAccum6_118, weightBlock6_119]
private theorem weightAccum6_120 : weightSum 25000 85500 = 1145436 := by
  rw [weight_split (a := 25000) (b := 85000) (c := 85500) (by decide) (by decide),
    weightAccum6_119, weightBlock6_120]
private theorem weightAccum6_121 : weightSum 25000 86000 = 1150233 := by
  rw [weight_split (a := 25000) (b := 85500) (c := 86000) (by decide) (by decide),
    weightAccum6_120, weightBlock6_121]
private theorem weightAccum6_122 : weightSum 25000 86500 = 1155936 := by
  rw [weight_split (a := 25000) (b := 86000) (c := 86500) (by decide) (by decide),
    weightAccum6_121, weightBlock6_122]
private theorem weightAccum6_123 : weightSum 25000 87000 = 1160456 := by
  rw [weight_split (a := 25000) (b := 86500) (c := 87000) (by decide) (by decide),
    weightAccum6_122, weightBlock6_123]
private theorem weightAccum6_124 : weightSum 25000 87500 = 1165286 := by
  rw [weight_split (a := 25000) (b := 87000) (c := 87500) (by decide) (by decide),
    weightAccum6_123, weightBlock6_124]
private theorem weightAccum6_125 : weightSum 25000 88000 = 1171127 := by
  rw [weight_split (a := 25000) (b := 87500) (c := 88000) (by decide) (by decide),
    weightAccum6_124, weightBlock6_125]
private theorem weightAccum6_126 : weightSum 25000 88500 = 1175002 := by
  rw [weight_split (a := 25000) (b := 88000) (c := 88500) (by decide) (by decide),
    weightAccum6_125, weightBlock6_126]
private theorem weightAccum6_127 : weightSum 25000 89000 = 1179748 := by
  rw [weight_split (a := 25000) (b := 88500) (c := 89000) (by decide) (by decide),
    weightAccum6_126, weightBlock6_127]
private theorem weightAccum6_128 : weightSum 25000 89500 = 1184928 := by
  rw [weight_split (a := 25000) (b := 89000) (c := 89500) (by decide) (by decide),
    weightAccum6_127, weightBlock6_128]
private theorem weightAccum6_129 : weightSum 25000 90000 = 1190304 := by
  rw [weight_split (a := 25000) (b := 89500) (c := 90000) (by decide) (by decide),
    weightAccum6_128, weightBlock6_129]
private theorem weightAccum6_130 : weightSum 25000 90500 = 1195645 := by
  rw [weight_split (a := 25000) (b := 90000) (c := 90500) (by decide) (by decide),
    weightAccum6_129, weightBlock6_130]
private theorem weightAccum6_131 : weightSum 25000 91000 = 1200188 := by
  rw [weight_split (a := 25000) (b := 90500) (c := 91000) (by decide) (by decide),
    weightAccum6_130, weightBlock6_131]
private theorem weightAccum6_132 : weightSum 25000 91500 = 1205248 := by
  rw [weight_split (a := 25000) (b := 91000) (c := 91500) (by decide) (by decide),
    weightAccum6_131, weightBlock6_132]
private theorem weightAccum6_133 : weightSum 25000 92000 = 1209515 := by
  rw [weight_split (a := 25000) (b := 91500) (c := 92000) (by decide) (by decide),
    weightAccum6_132, weightBlock6_133]
private theorem weightAccum6_134 : weightSum 25000 92500 = 1214747 := by
  rw [weight_split (a := 25000) (b := 92000) (c := 92500) (by decide) (by decide),
    weightAccum6_133, weightBlock6_134]
private theorem weightAccum6_135 : weightSum 25000 93000 = 1220047 := by
  rw [weight_split (a := 25000) (b := 92500) (c := 93000) (by decide) (by decide),
    weightAccum6_134, weightBlock6_135]
private theorem weightAccum6_136 : weightSum 25000 93500 = 1225008 := by
  rw [weight_split (a := 25000) (b := 93000) (c := 93500) (by decide) (by decide),
    weightAccum6_135, weightBlock6_136]
private theorem weightAccum6_137 : weightSum 25000 94000 = 1229288 := by
  rw [weight_split (a := 25000) (b := 93500) (c := 94000) (by decide) (by decide),
    weightAccum6_136, weightBlock6_137]
private theorem weightAccum6_138 : weightSum 25000 94500 = 1233874 := by
  rw [weight_split (a := 25000) (b := 94000) (c := 94500) (by decide) (by decide),
    weightAccum6_137, weightBlock6_138]
private theorem weightAccum6_139 : weightSum 25000 95000 = 1238538 := by
  rw [weight_split (a := 25000) (b := 94500) (c := 95000) (by decide) (by decide),
    weightAccum6_138, weightBlock6_139]
private theorem weightAccum6_140 : weightSum 25000 95500 = 1243708 := by
  rw [weight_split (a := 25000) (b := 95000) (c := 95500) (by decide) (by decide),
    weightAccum6_139, weightBlock6_140]
private theorem weightAccum6_141 : weightSum 25000 96000 = 1248538 := by
  rw [weight_split (a := 25000) (b := 95500) (c := 96000) (by decide) (by decide),
    weightAccum6_140, weightBlock6_141]
private theorem weightAccum6_142 : weightSum 25000 96500 = 1253020 := by
  rw [weight_split (a := 25000) (b := 96000) (c := 96500) (by decide) (by decide),
    weightAccum6_141, weightBlock6_142]
private theorem weightAccum6_143 : weightSum 25000 97000 = 1257284 := by
  rw [weight_split (a := 25000) (b := 96500) (c := 97000) (by decide) (by decide),
    weightAccum6_142, weightBlock6_143]
private theorem weightAccum6_144 : weightSum 25000 97500 = 1261308 := by
  rw [weight_split (a := 25000) (b := 97000) (c := 97500) (by decide) (by decide),
    weightAccum6_143, weightBlock6_144]
private theorem weightAccum6_145 : weightSum 25000 98000 = 1265737 := by
  rw [weight_split (a := 25000) (b := 97500) (c := 98000) (by decide) (by decide),
    weightAccum6_144, weightBlock6_145]
private theorem weightAccum6_146 : weightSum 25000 98500 = 1269922 := by
  rw [weight_split (a := 25000) (b := 98000) (c := 98500) (by decide) (by decide),
    weightAccum6_145, weightBlock6_146]
private theorem weightAccum6_147 : weightSum 25000 99000 = 1274614 := by
  rw [weight_split (a := 25000) (b := 98500) (c := 99000) (by decide) (by decide),
    weightAccum6_146, weightBlock6_147]
private theorem weightAccum6_148 : weightSum 25000 99500 = 1278856 := by
  rw [weight_split (a := 25000) (b := 99000) (c := 99500) (by decide) (by decide),
    weightAccum6_147, weightBlock6_148]
private theorem weightAccum6_149 : weightSum 25000 100000 = 1283401 := by
  rw [weight_split (a := 25000) (b := 99500) (c := 100000) (by decide) (by decide),
    weightAccum6_148, weightBlock6_149]
theorem weightInterval6 : weightSum 25000 100000 = 1283401 := weightAccum6_149

theorem weightEndpoint160 : weightSum 79 160 = 1314637 := by
  exact weightInterval1
theorem weightEndpoint400 : weightSum 79 400 = 2914077 := by
  rw [weight_split (a := 79) (b := 160) (c := 400) (by decide) (by decide),
    weightEndpoint160, weightInterval2]
theorem weightEndpoint1400 : weightSum 79 1400 = 4768676 := by
  rw [weight_split (a := 79) (b := 400) (c := 1400) (by decide) (by decide),
    weightEndpoint400, weightInterval3]
theorem weightEndpoint6000 : weightSum 79 6000 = 6589934 := by
  rw [weight_split (a := 79) (b := 1400) (c := 6000) (by decide) (by decide),
    weightEndpoint1400, weightInterval4]
theorem weightEndpoint25000 : weightSum 79 25000 = 8104001 := by
  rw [weight_split (a := 79) (b := 6000) (c := 25000) (by decide) (by decide),
    weightEndpoint6000, weightInterval5]
theorem weightEndpoint100000 : weightSum 79 100000 = 9387402 := by
  rw [weight_split (a := 79) (b := 25000) (c := 100000) (by decide) (by decide),
    weightEndpoint25000, weightInterval6]
theorem bitEndpoint79 : bitSum 0 79 = 91 := by
  exact bitInterval0
theorem bitEndpoint160 : bitSum 0 160 = 187 := by
  rw [bit_split (a := 0) (b := 79) (c := 160) (by decide) (by decide),
    bitEndpoint79, bitInterval1]
theorem bitEndpoint400 : bitSum 0 400 = 498 := by
  rw [bit_split (a := 0) (b := 160) (c := 400) (by decide) (by decide),
    bitEndpoint160, bitInterval2]
theorem bitEndpoint1400 : bitSum 0 1400 = 1825 := by
  rw [bit_split (a := 0) (b := 400) (c := 1400) (by decide) (by decide),
    bitEndpoint400, bitInterval3]
theorem bitEndpoint6000 : bitSum 0 6000 = 8128 := by
  rw [bit_split (a := 0) (b := 1400) (c := 6000) (by decide) (by decide),
    bitEndpoint1400, bitInterval4]
theorem bitEndpoint25000 : bitSum 0 25000 = 34472 := by
  rw [bit_split (a := 0) (b := 6000) (c := 25000) (by decide) (by decide),
    bitEndpoint6000, bitInterval5]
end BitGenusAnalyticAnchorData
