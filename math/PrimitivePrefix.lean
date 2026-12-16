module

public import ImprimitiveEuler
public import SmoothPrefixTransfer

@[expose] public section

/-! Astra 6.2. The primitive-character truncated Euler product estimate,
in its source normalization, supplies the precise hypothesis of (9)
simultaneously for all smoothness thresholds and all divided moduli. -/
noncomputable section
namespace PrimitivePrefix
open CharacterPhases SmoothEulerSeries SmoothPrefixTransfer PerronKernel
open scoped Classical

def PrimitiveProductBound (C : ℝ) : Prop :=
  ∀ d : ℕ,0<d → ∀ψ : Character d,ψ≠1 → DirichletCharacter.IsPrimitive ψ → ∀(y : ℕ) (s : ℂ),s.re=sigma →
    ‖product ψ y s‖≤C*((d:ℝ)*(2+|s.im|))^eta

theorem allThresholds {C : ℝ} (cz : 0≤C) (source : PrimitiveProductBound C) :
    ∃ A : ℝ,0≤A ∧ ∀y : ℕ,SmoothPhaseBounds.PrefixBound y (1/2+loss) loss A := by
  obtain ⟨T,big⟩ := exists_nat_ge ((2:ℝ)^(1/eta))
  let K : ℝ := 2+2*Real.pi
  have kp : 0<K := by dsimp [K];positivity
  have ep : 0<eta := by norm_num [eta]
  let B : ℝ := C*K^eta*(2:ℝ)^T
  have bz : 0≤B := by dsimp [B];positivity
  refine ⟨((4*8^(2*eta))*(2/eta))*B*2,by positivity,fun y => parameters bz ?_⟩
  intro m mp χ non t
  obtain ⟨dp,dm,pnon,prim,key⟩ := ImprimitiveEuler.primitiveLift χ mp non
  let ψ := χ.primitiveCharacter
  let d := χ.conductor
  let s := PerronRamp.slope sigma t
  have sr : s.re=sigma := PerronRamp.slopeRe _ _
  have sp : 0<s.re := by rw [sr];norm_num [sigma,eta]
  have mag : 2+|s.im|≤K*weight t := by
    have im : s.im=2*Real.pi*t := by simp [s,PerronRamp.slope,Complex.mul_im]
    rw [im,abs_mul,_root_.abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    dsimp [K,weight];nlinarith only [Real.pi_pos,_root_.abs_nonneg t]
  have norm := source d dp ψ pnon prim y s sr
  have step := ImprimitiveEuler.cost mp (DirichletCharacter.conductor_dvd_level χ) ψ y sp ep big
  change ‖product (DirichletCharacter.changeLevel _ χ.primitiveCharacter) y s‖≤_ at step
  rw [←key] at step
  apply step.trans
  have power := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg d) (by positivity : 0≤2+|s.im|))
    (mul_le_mul (Nat.cast_le.mpr dm : (d:ℝ)≤m) mag (by positivity) (Nat.cast_nonneg m)) ep.le
  apply (mul_le_mul_of_nonneg_right (norm.trans (mul_le_mul_of_nonneg_left power cz))
    (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) T) (Real.rpow_nonneg (Nat.cast_nonneg m) eta))).trans_eq
  have mz := Nat.cast_nonneg (α := ℝ) m
  rw [Real.mul_rpow mz (mul_nonneg kp.le (weightPos t).le),Real.mul_rpow kp.le (weightPos t).le]
  change _=(B*(m:ℝ)^(2*eta))*(weight t)^eta
  rw [two_mul,Real.rpow_add (Nat.cast_pos.mpr mp)]
  dsimp [B];ring

end PrimitivePrefix
#print axioms PrimitivePrefix.allThresholds
