module

public import LateAuxiliaryTailAtFibre
public import LateInternalDepths
import all LateAuxiliaryOriginalResidual

@[expose] public section

/-! Astra 6.2. Local pricing of a physically completed auxiliary count on a
rational fibre with controlled population and number of nearly parallel pairs. -/
noncomputable section
namespace LateAuxiliaryPointwise
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryOriginalMoment
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryRealizedFloor LateAuxiliaryPhysicalSignedSquare
open LateAuxiliaryWeightedThin LateAuxiliaryResidualSites LateAuxiliaryResidualSquare
open LateAuxiliaryPhysicalCentre (siteSum points)
open OriginalMainCalibration (Mode)
open PhysicalPointTest PhysicalAuxiliaryCountLaw
open FifthOwnRationalPopulation (mesh)
open private nonnegPrices from LateAuxiliaryOriginalResidual
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 21000

private theorem squareMesh : ∀ᶠ N : ℕ in atTop,
    pairCost N/sqrt (mesh N:ℝ)≤(D N)^(-(7/2:ℝ)*B N) := by
  filter_upwards [LateAuxiliaryRates.meshPrice 1 1300000 (by norm_num) (by norm_num),
    LateAuxiliaryResidualRates.polynomial,FifthOwnRationalPopulation.meshRanges,geometry] with N h poly meshN g
  have dp := zero_lt_one.trans_le g.1
  have jp : 0<(mesh N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshN.1)
  have A := rpow_nonneg dp.le (650000:ℝ)
  have C := rpow_nonneg dp.le (-(7/2:ℝ)*B N)
  have v : ((D N)^(650000:ℝ)/sqrt (mesh N:ℝ))^2≤((D N)^(-(7/2:ℝ)*B N))^2 := by
    rw [div_pow,sq_sqrt jp.le,←Real.rpow_mul_natCast dp.le,←Real.rpow_mul_natCast dp.le]
    convert h using 1 <;> push_cast <;> ring_nf
  exact (div_le_div_of_nonneg_right poly.2 (sqrt_nonneg _)).trans
    (by nlinarith only [v,C,div_nonneg A (sqrt_nonneg (mesh N:ℝ))])

theorem prices (j : ℕ) (K : ℝ) (_kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ d : ℝ, exp (reserve j*H N)≤d →
    let η := (D N)^(-(7/2:ℝ)*B N)
    diagCost N/d≤η ∧ pairCost N/sqrt (mesh N:ℝ)≤η ∧ separatedCost N≤η ∧
      K*η≤(D N)^(-3*B N) := by
  filter_upwards [squareMesh,LateAuxiliaryResidualRates.polynomial,LateAuxiliaryResidualRates.separated,
    LateAuxiliaryRates.expPrice 1 650000 (reserve j) zero_lt_one (by norm_num) (LateAuxiliaryRows.reservePos j),
    geometry,Dtop.eventually_ge_atTop K,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 2] with N meshP poly near expP g kD B2
  intro d dl η
  have db := zero_lt_one.trans_le g.1
  have seven : (D N)^(-7*B N)≤η :=
    rpow_le_rpow_of_exponent_le g.1 (by linarith only [B2])
  have diag := div_le_div_of_nonneg_left (rpow_nonneg db.le (650000:ℝ)) (exp_pos _) dl
  rw [one_mul,neg_mul,exp_neg,←div_eq_mul_inv] at expP
  obtain ⟨_,_,s0⟩:=nonnegPrices N db.le
  have sep : separatedCost N≤(D N)^(-7*B N) := by linarith only [s0,near]
  refine ⟨((div_le_div_of_nonneg_right poly.1 ((exp_pos _).le.trans dl)).trans (diag.trans expP)).trans seven,
    meshP,sep.trans seven,?_⟩
  calc
    K*η ≤ D N*η := mul_le_mul_of_nonneg_right kD (rpow_nonneg db.le _)
    _ = (D N)^(1+(-(7/2:ℝ)*B N)) := by
      dsimp only [η]
      conv_lhs => arg 1; rw [←rpow_one (D N)]
      exact (rpow_add db _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le g.1 (by linarith only [B2])

end LateAuxiliaryPointwise
