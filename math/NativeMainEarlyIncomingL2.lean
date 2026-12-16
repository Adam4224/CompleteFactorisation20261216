module

public import NativeMainEarlyIncomingEnergy
public import NativeRoutedRelativeEnergy

@[expose] public section

/-! Astra 6.2. Vanishing original normalized mean-square error for the
physical complete count in the first three main incoming bands. -/
noncomputable section
namespace NativeMainEarlyIncomingL2
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming)
open OriginalMainLocalCount NativeMainEarlyIncomingCount NativeMainEarlyIncomingEnergy
open NativeWeightedPooledCentre (primeBias)
open NativeMainIncomingWeights (lowerWeight)
open MainRoutedEarlyResidual (capDensity closePrice)
open OriginalMainProxyConcentration (error)
open FifthIncomingPublic (markedMean originalSampler)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

local instance {N : ℕ} (q : Incoming N) : NeZero q.val :=
  ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩

def C : ℝ := 4*((240+3*closePrice)+312+156+12)

theorem constantPos : 0<C := by unfold C closePrice;norm_num

theorem rate : ∀ᶠ N : ℕ in atTop, energyPrice N≤C*(D N)^(-(1/2:ℝ)) := by
  filter_upwards [NativeRoutedRelativeEnergy.common,IntegerInputScales.geometry] with N common geo
  let v := (D N)^(-(1/2:ℝ))
  have v0 : 0≤v := rpow_nonneg (zero_le_one.trans geo.1) _
  have e : (error N)^2=v := by
    dsimp only [error,v]
    rw [←rpow_mul_natCast (zero_le_one.trans geo.1)]
    congr 1
    norm_num
  have s : (shift N)^2≤v := by
    have h : (shift N)^2=v/64 := by
      change (2*(error N/16))^2=v/64
      rw [mul_pow,div_pow,e]
      ring
    rw [h]
    linarith only [v0]
  have k : 0≤240+3*closePrice := by unfold closePrice;norm_num
  have a := mul_le_mul_of_nonneg_left common.1 k
  have b := mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ)≤156)
  have z : 12/(mesh N:ℝ)^2≤12*v :=
    (show 12/(mesh N:ℝ)^2=12*(1/(mesh N:ℝ)^2) by ring).le.trans
      (mul_le_mul_of_nonneg_left common.2 (by norm_num))
  dsimp only [energyPrice,C]
  rw [e]
  linarith only [a,b,z]

theorem normalized (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let f := fieldForm A
      let u := originalSampler N large sp
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      let c := scale N j s q.val
      0<c ∧ (1:ℝ)/8≤mass ∧
      markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>
        (count N j s q.val Q r t (f Q r) xs-c*primeBias (M N) Q)^2)/(mass*c^2)≤ε := by
  have p : 0<ε*lowerWeight^2/8 := div_pos (mul_pos εp (sq_pos_of_pos weightPos)) (by norm_num)
  filter_upwards [energy rh grh,scaleLowerActual rh grh,NativeRoutedMarkMass.lower rh grh,
    rate,NativeRoutedRelativeEnergy.small C (ε*lowerWeight^2/8) p]
    with N energy lower massBound rate small
  intro j s n early band deg rough q qY A large sp f u mass c
  have massLo : 1/8≤mass := massBound n deg q f large sp
  obtain ⟨m0,ref⟩ := lower j s early band q qY
  have c0 : 0<c := (mul_pos weightPos m0).trans_le ref
  have e := (energy j s n early band deg rough q qY A large sp).trans
    (mul_le_mul_of_nonneg_right (rate.trans small) (sq_nonneg _))
  exact ⟨c0,massLo,NativeRoutedRelativeEnergy.certified m0 weightPos c0 εp.le massLo ref e⟩

end NativeMainEarlyIncomingL2
