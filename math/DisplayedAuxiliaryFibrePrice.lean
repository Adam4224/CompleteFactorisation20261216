module

public import DisplayedAuxiliaryEnergy
public import NativeAuxiliaryAcceptedDisintegrate
public import PhysicalLateAuxiliaryErrors
import all AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Astra 6.2. Original and accepted realized moments for all twenty displayed
auxiliary windows, including depleted and singleton rational fibres. -/
noncomputable section
namespace DisplayedAuxiliaryFibrePrice
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySignedScales AuxiliaryDividedAnchors
open OriginalMainCalibration PhysicalPointTest AuxiliaryFiniteTransfer
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (hits weight lowerConstant lowerConstant_pos)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open NativeAuxiliaryAcceptedInputs NativeAuxiliaryAcceptedGuards PhysicalAcceptedMoments
open FiniteExpectation OriginalFieldLaw
open DisplayedAuxiliaryEnergy
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology BigOperators
open private admissibleLabel from AuxiliaryPrintedNativeMoments
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000

private theorem atCapacity {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) {n k : ℝ}
    (kp : 0<k) (floor : k*n≤P.mean Z)
    (nn : ∀x∈P.support,0≤Z x) (upper : ∀x∈P.support,Z x≤n) :
    |LateAuxiliaryDeficientRatio.second P Z-1|≤1+1/k := by
  by_cases z : P.mean Z=0
  · simp only [LateAuxiliaryDeficientRatio.second,z,zero_pow (by decide : (2:ℕ)≠0),div_zero,zero_sub,abs_neg,abs_one]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one kp.le)
  have μ : 0<P.mean Z := (P.mean_nonneg nn).lt_of_ne (Ne.symm z)
  have square : P.mean (fun x=>(Z x)^2)≤n*P.mean Z := by
    rw [←P.mean_scale]
    exact P.mono (fun x hx=>by rw [pow_two];exact mul_le_mul_of_nonneg_right (upper x hx) (nn x hx))
  have rat : LateAuxiliaryDeficientRatio.second P Z≤1/k := by
    unfold LateAuxiliaryDeficientRatio.second
    calc
      _ ≤ (n*P.mean Z)/(P.mean Z)^2 := div_le_div_of_nonneg_right square (sq_nonneg _)
      _ = n/(P.mean Z) := by field_simp [μ.ne']
      _ ≤ _ := (div_le_div_iff₀ μ kp).mpr (by simpa only [one_mul,mul_comm] using floor)
  have r0 : 0≤LateAuxiliaryDeficientRatio.second P Z :=
    div_nonneg (P.mean_nonneg (fun x _=>sq_nonneg (Z x))) (sq_nonneg _)
  have k0 : 0≤1/k:=div_nonneg zero_le_one kp.le
  rw [abs_le]
  constructor <;> linarith only [rat,r0,k0]

theorem point {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ)
    (S k nV K w : ℝ) (good : Prop) (k0 : 0<k)
    (rn : ∀x,0≤Z x ∧ Z x≤nV) (fmean : lowerConstant*S≤P.mean Z) (kf : k*nV≤P.mean Z)
    (sp : good→0<S) (shift : P.prob A=0 ∨ P.mean Z/2≤(conditioned P A).mean Z)
    (cost : 1+1/(k/2)≤K) (wN : 0≤w) (wMax : w≤3) :
    let rhs:=if good then (1/(lowerConstant/2)^2)*(w*P.mean (fun x=>(Z x/S-1)^2)) else 3*K
    w*|LateAuxiliaryDeficientRatio.second P Z-1|≤rhs ∧
    w*P.prob A*|LateAuxiliaryDeficientRatio.second (conditioned P A) Z-1|≤rhs := by
  let z : ℝ := |LateAuxiliaryDeficientRatio.second P Z-1|
  let za : ℝ := |LateAuxiliaryDeficientRatio.second (conditioned P A) Z-1|
  let v := P.mean (fun x=>(Z x/S-1)^2)
  let u := (lowerConstant/2)^2
  have K0 : 0≤K := (add_nonneg zero_le_one (div_nonneg zero_le_one (half_pos k0).le)).trans cost
  have x : w*(v/u)=(1/u)*(w*v) := by ring
  by_cases g : good
  · have pos := sp g
    have floor : (lowerConstant/2)*S≤P.mean Z :=
      (mul_le_mul_of_nonneg_right (by linarith only [lowerConstant_pos] : lowerConstant/2≤lowerConstant) pos.le).trans fmean
    have a : z≤v/u:=LateAuxiliaryRelativeVariance.fromReference P Z pos (half_pos lowerConstant_pos) floor 1
    have b : P.prob A*za≤v/u := by
      rcases shift with h | h
      · rw [h,zero_mul]
        exact div_nonneg (P.mean_nonneg (fun _ _=>sq_nonneg _)) (sq_nonneg _)
      · have fl : (lowerConstant/2)*S≤(conditioned P A).mean Z := by nlinarith only [h,fmean]
        exact LateAuxiliaryRelativeVariance.acceptedReference P A Z pos (half_pos lowerConstant_pos) fl 1
    simp only [if_pos g]
    have raw := (mul_le_mul_of_nonneg_left a wN).trans_eq x
    have post := (mul_le_mul_of_nonneg_left b wN).trans_eq x
    exact ⟨raw,by rw [mul_assoc];exact post⟩
  · simp only [if_neg g]
    have kstep : 1+1/k≤K :=
      (add_le_add_right (div_le_div_of_nonneg_left zero_le_one (half_pos k0) (by linarith only [k0])) 1).trans cost
    have c := (atCapacity P Z k0 kf (fun x _=>(rn x).1) (fun x _=>(rn x).2)).trans kstep
    have ca : P.prob A*za≤K := by
      rcases shift with h | h
      · rw [h,zero_mul];exact K0
      · have l : (k/2)*nV≤(conditioned P A).mean Z := by nlinarith only [h,kf]
        have ae := (atCapacity (conditioned P A) Z (half_pos k0) l
          (fun x _=>(rn x).1) (fun x _=>(rn x).2)).trans cost
        have p1 : P.prob A≤1 := (P.mono (g:=fun _=>1) (fun _ _=>by split <;> norm_num)).trans_eq (P.mean_const 1)
        exact (mul_le_of_le_one_left (abs_nonneg _) p1).trans ae
    have wK := mul_le_mul_of_nonneg_right wMax K0
    exact ⟨(mul_le_mul_of_nonneg_left c wN).trans wK,by rw [mul_assoc];exact (mul_le_mul_of_nonneg_left ca wN).trans wK⟩

end DisplayedAuxiliaryFibrePrice
