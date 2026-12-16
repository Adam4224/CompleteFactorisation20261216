module

public import NativeMainIncomingDenominator
public import NativeWeightedRoutedRooted

@[expose] public section

/-! Astra 6.2. Normalize the actual deterministic denominator density
on the printed early incoming source octaves. -/
noncomputable section
namespace NativeMainIncomingWeights
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational MainInternalPhysicalEndpoint
open FifthOwnRationalPopulation (fieldHeight)
open AuxiliaryOuterReferences (Site)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 5500000
set_option maxRecDepth 17500

def C : ℝ := AuxiliaryOuterBand.factor 1
theorem Cpos : 0<C := (exp_pos _).trans_le (le_max_left _ _)
def lowerWeight : ℝ := 1/C^2

def weighted (N : ℕ) (j : Fin 5) (q b : ℕ) : ℝ :=
  NativeMainIncomingDenominator.weight N j q b/(C*MainRoutedEarlyNormalization.density N j q)

theorem bounded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s q : ℕ),j.val<3 → Bands N j s →
      0<q → q≤childCeiling N j →
      ∀b∈childDenominators (sourceWidth N j),lowerWeight≤weighted N j q b ∧ |weighted N j q b|≤1 := by
  filter_upwards [MainOuterReferences.original rh grh 1 zero_lt_one,
    OriginalMainPhysicalVolume.integerSize,MainRoutedMarked.nonzeroRoute,actualGuards,
    MainRoutedEarlyNormalization.densityRatio rh,FifthOwnSeparated.coefficientPrices]
    with N cmp sizes internal guards density coeff
  intro j s q early band qp qY b hb
  let M := fieldHeight N
  let V := sourceWidth N j
  let e := levelBits N (route j)
  obtain ⟨elo,ehi,cut,_⟩ := internal j early
  have step : next N e (61/50)≤e := cut
  have qE : q≤2^e := qY.trans (Nat.pow_le_pow_right (by decide) cut)
  have g := guards j s band
  have mv : 0<M*V := Nat.mul_pos ((by decide : 0<32).trans_le g.fieldLarge) ((by decide : 0<32).trans_le g.widthLarge)
  let make (z : ℕ) (lo : (V:ℝ)/2≤z) (hi : z≤V) : Site M V :=
    ⟨M*V,z,0,mv,(div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)).trans_eq
      (Nat.cast_mul _ _).symm,le_rfl,lo,hi,le_rfl,zero_le_one⟩
  let a := make V (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
  have hb2 : (V:ℝ)≤2*b := by
    have z := (denominatorData hb).2.1
    exact_mod_cast (show V≤2*b by omega)
  let v := make b (by linarith only [hb2]) (denominatorLe hb)
  let o : OriginalMainCalibration.Mode e (next N e (61/50)) 1 zero_lt_one := .ordinary
  have size : 1≤2*V^2 := by
    have vp : 0<V := Nat.pos_of_mul_pos_left mv
    have one : 1≤V^2 := Nat.one_le_of_lt (pow_pos vp 2)
    omega
  have bound (u : Site M V) : u.h≤N :=
    (sizes e u.h 1 (61/50) elo ehi (by norm_num) (by norm_num) step u.pos u.high (by decide) size).1
  have h := cmp e q (61/50) a v o elo ehi (by norm_num) (by norm_num) step qp qE (bound a) coeff.2.2.1
  have k := cmp e q (61/50) v a o elo ehi (by norm_num) (by norm_num) step qp qE (bound v) coeff.2.2.1
  let d := MainRoutedEarlyNormalization.density N j q
  let z := NativeMainIncomingDenominator.weight N j q b
  have h' : z≤C*d := h
  have k' : d≤C*z := k
  have dp : 0<d := (exp_pos _).trans_le (density j s q early band qp qY).2.1
  have zp : 0≤z := nonneg_of_mul_nonneg_right (dp.le.trans k') Cpos
  constructor
  · apply (le_div_iff₀ (mul_pos Cpos dp)).mpr
    change (1/C^2)*(C*d)≤z
    rw [show (1/C^2)*(C*d)=d/C by field_simp [Cpos.ne']]
    exact (div_le_iff₀ Cpos).mpr (k'.trans_eq (mul_comm _ _))
  · change |z/(C*d)|≤1
    rw [abs_of_nonneg (div_nonneg zp (mul_pos Cpos dp).le)]
    exact (div_le_iff₀ (mul_pos Cpos dp)).mpr (by simpa only [one_mul] using h')

end NativeMainIncomingWeights
