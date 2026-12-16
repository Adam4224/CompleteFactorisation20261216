-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0624
public import DZ436.P0621
public import DZ436.P0632
public import DZ436.P0627
public import DZ436.P0599
public import DZ436.P0595
public import DZ436.P0626
public import DZ436.P0607
public import DZ436.P0638
public import DZ436.P0549
public import DZ436.P0535
public import DZ436.P0388
public import DZ436.P0597

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.RootSubgroupEmbedding
section







noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open KPCplxCharacterHaar KPSmoothActualFlowData
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCLocalCovariance
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion

def actualMatrixSlot (w : InfinitePlace F) (a : ComplexGL2) : KPLiteralRaw.G F ζ hζ :=
  archimedeanInsertion F ζ hζ (fun u=>Matrix.ProjGenLinGroup.mk (Function.update (1 : InfinitePlace F → ComplexGL2) w a u))

def actualRootAdele (w : InfinitePlace F) (z : ℂ) : KPAdeles F :=
  archRootAdele F ζ hζ (Pi.single w z)

theorem actualMatrixSlot_root (w : InfinitePlace F) (z : ℂ) :
    actualMatrixSlot R w (upperUnipotent z)=
      KPGlobalTorusFunctionData.N F ζ hζ (actualRootAdele R w z) := by
  have he : Function.update (1 : InfinitePlace F → ComplexGL2) w (upperUnipotent z)=
      fun u=>upperUnipotent ((Pi.single w z : InfinitePlace F → ℂ) u) := by
    funext u
    by_cases h:u=w
    · subst u;simp
    · simp [h,Ne.symm h,upperUnipotent]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
  unfold actualMatrixSlot
  rw [he,←sectionTuple_insertion]
  exact archMatrixInsertion_upper F ζ hζ (Pi.single w z)

theorem actualRootAdele_character (w : InfinitePlace F) (z : ℂ) :
    adelicTraceQuotientCharacter F (QuotientAddGroup.mk (actualRootAdele R w z))=
      traceCharacter z := by
  have he : actualRootAdele R w z =
      ((Pi.single w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm z)),0) := by
    apply Prod.ext
    · funext u
      by_cases h:u=w
      · subst u;simp [actualRootAdele,archRootAdele]
      · simp [actualRootAdele,archRootAdele,h,Ne.symm h]
    · rfl
  change adelicTraceCharacter F (actualRootAdele R w z)=_
  rw [he,adelicTraceCharacter_arch_single,archTraceCharacter_of_isComplex w
    (KPHilbert.infinite_isComplex F ζ hζ w)]
  simp only [RingEquiv.apply_symm_apply]
  change Circle.exp (2*Real.pi*(2*z.re))=Circle.exp (((traceFrequency:ℂ)*z).re)
  apply congrArg Circle.exp
  simp [traceFrequency,Complex.mul_re]
  ring
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Evaluation.UpperUnipotentAction
section









noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open CurrentOutputExtension
local instance rootActionCoreAdd : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance rootActionCoreModule : Module ℂ complexCore := Submodule.module complexCore
local instance rootActionCoreTopology : TopologicalSpace complexCore := instTopologicalSpaceSubtype
local instance rootActionPrincipalUniform : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
  isUniformAddGroup_of_addCommGroup
local instance rootActionCoreUniform : IsUniformAddGroup complexCore :=
  complexCore.toAddSubgroup.isUniformAddGroup

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
variable (g : MomentSources.Group R)
local notation "slot" => restrictedSlotTensor R.A P C s x w hw

open KPSmoothActualFlowData KPCplxCharacterHaar
open KPContActualSphericalRightFieldIdentification KPMsClearedTruncationL2.NativeWordBridge
open HCGeneration
open scoped Matrix.Norms.Operator
open _root_.DedekindZetaZeroFree.RootDerivatives renaming exp_upper → RootDerivatives.exp_upper

theorem sourceFlow_upper_real (t : ℝ) : sourceFlow (KPSmoothActualFlowData.basisMatrix 2) t=upperUnipotent (t:ℂ) := by
  apply Units.ext
  change NormedSpace.exp ((t:ℂ) • KPSmoothActualFlowData.basisMatrix 2)=_
  have hm : (t:ℂ) • KPSmoothActualFlowData.basisMatrix 2=(!![0,(t:ℂ);0,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [KPSmoothActualFlowData.basisMatrix,sl2Matrix,Matrix.smul_apply,smul_eq_mul]
  rw [hm,RootDerivatives.exp_upper]
  rfl

theorem sourceFlow_upper_imag (t : ℝ) : sourceFlow (KPSmoothActualFlowData.basisMatrix 3) t=upperUnipotent (Complex.I*(t:ℂ)) := by
  apply Units.ext
  change NormedSpace.exp ((t:ℂ) • KPSmoothActualFlowData.basisMatrix 3)=_
  have hm : (t:ℂ) • KPSmoothActualFlowData.basisMatrix 3=(!![0,Complex.I*(t:ℂ);0,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [KPSmoothActualFlowData.basisMatrix,sl2Matrix,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rw [hm,RootDerivatives.exp_upper]
  rfl

theorem actualMatrixSlot_mul (a b : ComplexGL2) :
    actualMatrixSlot R w (a*b)=actualMatrixSlot R w a*actualMatrixSlot R w b := by
  unfold actualMatrixSlot
  rw [←(archimedean_insertion_properties F ζ hζ).2.1]
  congr 1
  funext u
  by_cases hu:u=w
  · subst u;simp
  · simp [hu]

theorem actualFlow_slot (i : Fin 6) (t : ℝ) :
    archimedeanInsertion F ζ hζ
      (flow F (wordIndexEquiv F ((actualLieIndexEquiv (F:=F)).symm (w,i))) t)=
      actualMatrixSlot R w (sourceFlow (KPSmoothActualFlowData.basisMatrix i) t) := by
  have he : wordIndexEquiv F ((actualLieIndexEquiv (F:=F)).symm (w,i))=(w,i) := by
    change actualLieIndexEquiv ((actualLieIndexEquiv (F:=F)).symm (w,i))=(w,i)
    exact Equiv.apply_symm_apply _ _
  rw [he,ResidualPrincipalSlices.flow_matrix_update]
  rfl

theorem canonicalOutput_slot_flow (i : Fin 6)
    (v : PrincipalSeries negativeParameter) (t : ℝ) :
    canonicalOutput R N P C  s x w hw (g*actualMatrixSlot R w (sourceFlow (KPSmoothActualFlowData.basisMatrix i) t)) v=
      canonicalOutput R N P C  s x w hw g
        (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (sourceFlow (KPSmoothActualFlowData.basisMatrix i) t) v) := by
  rw [←actualFlow_slot]
  exact canonicalOutput_flow_action R N P C  s x w hw i v g t

theorem canonicalOutput_upper_action (z : ℂ) (v : PrincipalSeries negativeParameter) :
    canonicalOutput R N P C  s x w hw (g*actualMatrixSlot R w (upperUnipotent z)) v=
      canonicalOutput R N P C  s x w hw g
        (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (upperUnipotent z) v) := by
  have he : upperUnipotent z=sourceFlow (KPSmoothActualFlowData.basisMatrix 2) z.re*sourceFlow (KPSmoothActualFlowData.basisMatrix 3) z.im := by
    rw [sourceFlow_upper_real,sourceFlow_upper_imag]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperUnipotent,Matrix.mul_apply,Fin.sum_univ_two]
    exact (Complex.re_add_im z).symm.trans (by ring)
  rw [he,actualMatrixSlot_mul,←mul_assoc,canonicalOutput_slot_flow,canonicalOutput_slot_flow]
  congr 1
  apply Subtype.ext
  funext a
  change v (a * _ * _)=v (a * (_ * _))
  rw [mul_assoc]
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.CompletedPeriodCovariance
section







noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open CurrentOutputExtension
local instance periodWhittakerCoreAdd : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance periodWhittakerCoreModule : Module ℂ complexCore := Submodule.module complexCore
local instance periodWhittakerCoreTopology : TopologicalSpace complexCore := instTopologicalSpaceSubtype
local instance periodWhittakerPrincipalUniform : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
  isUniformAddGroup_of_addCommGroup
local instance periodWhittakerCoreUniform : IsUniformAddGroup complexCore :=
  complexCore.toAddSubgroup.isUniformAddGroup

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
variable (g : MomentSources.Group R)
local notation "slot" => restrictedSlotTensor R.A P C s x w hw

open KPCplxCharacterHaar KPCplxActualImage KPCplxWhittakerUnique
local notation "dq" => KPWildKernelUpperBound.quotientHaar F

theorem completedPeriod_upper_action (z : ℂ) (v : PrincipalSeries negativeParameter) :
    completedPeriod R N P C  s x w hw
      (g*actualMatrixSlot R w (upperUnipotent z)) v=
    completedPeriod R N P C  s x w hw g
      (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (upperUnipotent z) v) := by
  rw [completedPeriod_integral,completedPeriod_integral]
  apply integral_congr_ae
  filter_upwards [] with q
  rw [←mul_assoc,canonicalOutput_upper_action]

theorem completedPeriod_whittaker (z : ℂ) (v : PrincipalSeries negativeParameter) :
    completedPeriod R N P C  s x w hw 1
      (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (upperUnipotent z) v)=
      (traceCharacter z:ℂ)*completedPeriod R N P C  s x w hw 1 v := by
  rw [←completedPeriod_upper_action,one_mul,actualMatrixSlot_root]
  simpa only [mul_one,actualRootAdele_character] using
    completedPeriod_left_root R N P C  s x w hw 1 (actualRootAdele R w z) v

def actualWhittakerExtension : Theta traceFrequency →L[ℂ] ℂ :=
  (completedPeriod R N P C  s x w hw 1).comp
    ⟨(imageSubmodule traceFrequency).subtype,continuous_subtype_val⟩

theorem actualWhittakerExtension_mem :
    actualWhittakerExtension R N P C  s x w hw ∈
      whittakerSpace traceFrequency traceCharacter := by
  intro z v
  change completedPeriod R N P C  s x w hw 1
    (KPCplxPrincipalSeriesCharts.pi negativeParameter (Matrix.ProjGenLinGroup.mk (upperUnipotent z)) v.val)=_
  change completedPeriod R N P C  s x w hw 1
    (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (upperUnipotent z) v.val)=_
  exact completedPeriod_whittaker R N P C  s x w hw z v.val

theorem actualWhittakerExtension_core (v : complexCore) :
    actualWhittakerExtension R N P C  s x w hw (harmonicInclusion v)=
      restrictedSlotPeriod R P C s x w hw 1 v := by
  exact completedPeriod_core R N P C  s x w hw 1 v

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.ProjectiveGroupAction
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts ComplexLines
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)

open KPContActualSphericalRightFieldIdentification KPMsClearedTruncationL2.NativeWordBridge
open KPSmoothActualFlowData
open LiteralSource HCGeneration TensorActionSource
set_option maxHeartbeats 1800000

theorem canonicalOutput_lower_action (g : MomentSources.Group R) (z : ℂ) (v : PrincipalSeries negativeParameter) :
    canonicalOutput R N P C  s x w hw (g*actualMatrixSlot R w (lowerGL z)) v=
      canonicalOutput R N P C  s x w hw g
        (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (lowerGL z) v) := by
  rw [lowerGL_flow_factor,actualMatrixSlot_mul,←mul_assoc,canonicalOutput_slot_flow,canonicalOutput_slot_flow]
  congr 1
  apply Subtype.ext
  funext a
  change v (a * _ * _)=v (a * (_ * _))
  rw [mul_assoc]

def projectiveSlot (p : KPCplxCharacterHaar.ComplexPGL2) : MomentSources.Group R :=
  archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 (Function.update 1 w p)

theorem projectiveSlot_mk (a : KPCplxCharacterHaar.ComplexGL2) :
    projectiveSlot R w (Matrix.ProjGenLinGroup.mk a)=actualMatrixSlot R w a := by
  unfold projectiveSlot actualMatrixSlot
  congr 1
  funext u
  by_cases h:u=w
  · subst u;simp
  · simp [h]

theorem projectiveSlot_mul (a b : KPCplxCharacterHaar.ComplexPGL2) :
    projectiveSlot R w (a*b)=projectiveSlot R w a*projectiveSlot R w b := by
  unfold projectiveSlot
  rw [←(archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).2.1]
  congr 1
  funext u
  by_cases h:u=w
  · subst u;simp
  · simp [h]

theorem canonicalOutput_projective_action (a : KPCplxCharacterHaar.ComplexPGL2)
    (g : MomentSources.Group R) (v : PrincipalSeries negativeParameter) :
    canonicalOutput R N P C  s x w hw (g*projectiveSlot R w a) v=
      canonicalOutput R N P C  s x w hw g (KPCplxPrincipalSeriesCharts.pi negativeParameter a v) := by
  have H : ∀a : KPCplxCharacterHaar.ComplexPGL2, ∀g v,
      canonicalOutput R N P C  s x w hw (g*projectiveSlot R w a) v=
        canonicalOutput R N P C  s x w hw g (KPCplxPrincipalSeriesCharts.pi negativeParameter a v) := by
    intro a
    apply projective_transvection_induction (fun a=>∀g v,
      canonicalOutput R N P C  s x w hw (g*projectiveSlot R w a) v=
        canonicalOutput R N P C  s x w hw g (KPCplxPrincipalSeriesCharts.pi negativeParameter a v))
    · intro i j hij z g v
      change canonicalOutput R N P C  s x w hw
        (g*projectiveSlot R w (Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij z)))) v=_
      rw [projectiveSlot_mk]
      change _ = canonicalOutput R N P C  s x w hw g
        (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter
          (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij z)) v)
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have he : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection (i:=0) (j:=1) hij z)=KPCplxCharacterHaar.upperUnipotent z := by
          apply Units.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.toGL,Matrix.SpecialLinearGroup.transvection_coe,KPCplxCharacterHaar.upperUnipotent]
        rw [he]
        exact canonicalOutput_upper_action R N P C  s x w hw g z v
      · exact canonicalOutput_lower_action R N P C  s x w hw g z v
      · exact (hij rfl).elim
    · intro a b ha hb g v
      rw [projectiveSlot_mul,←mul_assoc,hb,ha,pi_mul]
  exact H a g v
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ProjectiveAction
section







noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open CurrentOutputExtension
local instance periodProjectiveCoreAdd : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance periodProjectiveCoreModule : Module ℂ complexCore := Submodule.module complexCore
local instance periodProjectiveCoreTopology : TopologicalSpace complexCore := instTopologicalSpaceSubtype
local instance periodProjectivePrincipalUniform : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
  isUniformAddGroup_of_addCommGroup
local instance periodProjectiveCoreUniform : IsUniformAddGroup complexCore :=
  complexCore.toAddSubgroup.isUniformAddGroup

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
variable (g : MomentSources.Group R)
local notation "slot" => restrictedSlotTensor R.A P C s x w hw

open KPCplxCharacterHaar KPCplxActualImage KPCplxWhittakerUnique
local notation "dq" => KPWildKernelUpperBound.quotientHaar F

theorem completedPeriod_projective_action (a : ComplexPGL2) (v : PrincipalSeries negativeParameter) :
    completedPeriod R N P C  s x w hw (g*projectiveSlot R w a) v=
    completedPeriod R N P C  s x w hw g (KPCplxPrincipalSeriesCharts.pi negativeParameter a v) := by
  rw [completedPeriod_integral,completedPeriod_integral]
  apply integral_congr_ae
  filter_upwards [] with q
  rw [←mul_assoc,canonicalOutput_projective_action]

theorem restrictedSlotPeriod_projective (a : ComplexPGL2) (v : complexCore) :
    restrictedSlotPeriod R P C s x w hw (g*projectiveSlot R w a) v=
    completedPeriod R N P C  s x w hw g
      (KPCplxPrincipalSeriesCharts.pi negativeParameter a (smoothInclusion v)) := by
  rw [←completedPeriod_core R N P C  s x w hw]
  exact completedPeriod_projective_action R N P C  s x w hw g a (smoothInclusion v)

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.CompletedPeriodVectors
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open CurrentOutputExtension
local instance backgroundWhittakerCoreAdd : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance backgroundWhittakerCoreModule : Module ℂ complexCore := Submodule.module complexCore
local instance backgroundWhittakerCoreTopology : TopologicalSpace complexCore := instTopologicalSpaceSubtype
local instance backgroundWhittakerPrincipalUniform : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
  isUniformAddGroup_of_addCommGroup
local instance backgroundWhittakerCoreUniform : IsUniformAddGroup complexCore :=
  complexCore.toAddSubgroup.isUniformAddGroup

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
variable (g : MomentSources.Group R)
local notation "slot" => restrictedSlotTensor R.A P C s x w hw

open KPCplxCharacterHaar KPCplxActualImage KPCplxWhittakerUnique
local notation "dq" => KPWildKernelUpperBound.quotientHaar F

theorem completedPeriod_whittaker_at
    (hg : ∀z:ℂ,g*actualMatrixSlot R w (upperUnipotent z)=
      actualMatrixSlot R w (upperUnipotent z)*g)
    (z : ℂ) (v : PrincipalSeries negativeParameter) :
    completedPeriod R N P C  s x w hw g
      (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (upperUnipotent z) v)=
      (traceCharacter z:ℂ)*completedPeriod R N P C  s x w hw g v := by
  rw [←completedPeriod_upper_action,hg,actualMatrixSlot_root]
  simpa only [actualRootAdele_character] using
    completedPeriod_left_root R N P C  s x w hw g (actualRootAdele R w z) v

def actualWhittakerAt : Theta traceFrequency →L[ℂ] ℂ :=
  (completedPeriod R N P C  s x w hw g).comp
    ⟨(imageSubmodule traceFrequency).subtype,continuous_subtype_val⟩

theorem actualWhittakerAt_mem
    (hg : ∀z:ℂ,g*actualMatrixSlot R w (upperUnipotent z)=
      actualMatrixSlot R w (upperUnipotent z)*g) :
    actualWhittakerAt R N P C  s x w hw g ∈
      whittakerSpace traceFrequency traceCharacter := by
  intro z v
  change completedPeriod R N P C  s x w hw g
    (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (upperUnipotent z) v.val)=_
  exact completedPeriod_whittaker_at R N P C  s x w hw g hg z v.val

theorem actualWhittakerAt_core (v : complexCore) :
    actualWhittakerAt R N P C  s x w hw g (harmonicInclusion v)=
      restrictedSlotPeriod R P C s x w hw g v := by
  exact completedPeriod_core R N P C  s x w hw g v

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.RestrictedPeriodRatio
section







noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open CurrentOutputExtension
local instance backgroundRatioCoreAdd : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance backgroundRatioCoreModule : Module ℂ complexCore := Submodule.module complexCore
local instance backgroundRatioCoreTopology : TopologicalSpace complexCore := instTopologicalSpaceSubtype
local instance backgroundRatioPrincipalUniform : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
  isUniformAddGroup_of_addCommGroup
local instance backgroundRatioCoreUniform : IsUniformAddGroup complexCore :=
  complexCore.toAddSubgroup.isUniformAddGroup

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
variable (g : MomentSources.Group R)
local notation "slot" => restrictedSlotTensor R.A P C s x w hw

open KPCplxCharacterHaar KPCplxActualImage KPCplxWhittakerUnique
local notation "dq" => KPWildKernelUpperBound.quotientHaar F

open _root_.DedekindZetaZeroFree.KPWildComplexWhittakerDictionary renaming continuousWhittaker_comparison → KPWildComplexWhittakerDictionary.continuousWhittaker_comparison

include N  in
theorem restrictedSlotPeriod_background_ratio
    (hg : ∀z:ℂ,g*actualMatrixSlot R w (upperUnipotent z)=
      actualMatrixSlot R w (upperUnipotent z)*g)
    (M : Theta traceFrequency →L[ℂ] ℂ)
    (hM : M ∈ whittakerSpace traceFrequency traceCharacter)
    (v0 : complexCore) (hv0 : M (harmonicInclusion v0) ≠ 0)
    (a : ComplexPGL2) :
    restrictedSlotPeriod R P C s x w hw (g*projectiveSlot R w a) v0=
      (M (imageAction traceFrequency a (harmonicInclusion v0))/M (harmonicInclusion v0))*
        restrictedSlotPeriod R P C s x w hw g v0 := by
  let L := actualWhittakerAt R N P C  s x w hw g
  have hL : L∈whittakerSpace traceFrequency traceCharacter :=
    actualWhittakerAt_mem R N P C  s x w hw g hg
  have he := KPWildComplexWhittakerDictionary.continuousWhittaker_comparison
    traceFrequency traceCharacter traceCharacter_continuous traceCharacter_ne_one
    L M hL hM v0 hv0
  rw [restrictedSlotPeriod_projective R N P C ]
  rw [←actualWhittakerAt_core R N P C  s x w hw g v0]
  change L (imageAction traceFrequency a (harmonicInclusion v0))=
    (M (imageAction traceFrequency a (harmonicInclusion v0))/M (harmonicInclusion v0))*
      L (harmonicInclusion v0)
  rw [he]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [hv0]
  <;> ring

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.DisjointArchimedeanActions
section






noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open MomentSources KPSmoothActualFlowData
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem projectiveSlot_commute_of_projection_one (w : InfinitePlace F)
    (g : MomentSources.Group R)
    (hg : PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g w = 1)
    (a : KPCplxCharacterHaar.ComplexPGL2) : Commute g (projectiveSlot R w a) := by
  obtain ⟨E,hE,hp,_⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F R.A.zeta12 R.A.primitive_zeta12
  have he : E (Function.update (1 : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) w a,1) = projectiveSlot R w a := by
    rw [hE]
    exact mul_one _
  have hw : (E.symm g).1 w = 1 := (congrFun (hp g) w).trans hg
  have hc : Commute (E.symm g) (Function.update (1 : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) w a,1) := by
    change (E.symm g) * (Function.update (1 : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) w a,1) = (Function.update (1 : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) w a,1) * (E.symm g)
    apply Prod.ext
    · funext u
      by_cases hu : u = w
      · subst u
        simp [hw]
      · simp [hu]
    · simp
  have hh := hc.map E.toMonoidHom
  change Commute (E (E.symm g)) (E (Function.update (1 : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) w a,1)) at hh
  rw [E.apply_symm_apply,he] at hh
  exact hh

theorem raw_arch_projection_one
    (a : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (w : InfinitePlace F) (ha : a (Sum.inl w) = 1) :
    PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 a)) w = 1 := by
  rw [PGLComplex.AdelicSlicesRaw.archProjection_restricted_eval,ha]
  simp

end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorRatiosAndDetection
section








noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration TensorActionSource KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CurrentOutputExtension KPCplxActualImage KPCplxWhittakerUnique

theorem actualSlot_period_ratio (N : TraceHaarTransport R)

    (s : RestrictedTensorSimple.Level E) (x : ∀j : s.val,W j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) (g : Group R)
    (hg : PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g w = 1)
    (M : Theta traceFrequency →L[ℂ] ℂ)
    (hM : M ∈ whittakerSpace traceFrequency traceCharacter)
    (v0 : complexCore) (hv0 : M (harmonicInclusion v0) ≠ 0)
    (a : KPCplxCharacterHaar.ComplexPGL2) :
    fourier R (KPWildKernelUpperBound.quotientHaar F)
      (actualCoreResidue R P C μ hμ N (actualSlotTensor R P C μ hμ s x w hw v0))
      (g*projectiveSlot R w a) =
    (M (imageAction traceFrequency a (harmonicInclusion v0))/M (harmonicInclusion v0))*
      fourier R (KPWildKernelUpperBound.quotientHaar F)
        (actualCoreResidue R P C μ hμ N (actualSlotTensor R P C μ hμ s x w hw v0)) g := by
  obtain ⟨y,hy⟩ := actualSlot_period_lift R P C μ hμ N s x w hw
  have hc : ∀z:ℂ,g*actualMatrixSlot R w (KPCplxCharacterHaar.upperUnipotent z)=
      actualMatrixSlot R w (KPCplxCharacterHaar.upperUnipotent z)*g := by
    intro z
    rw [←projectiveSlot_mk]
    exact (projectiveSlot_commute_of_projection_one R w g hg _).eq
  exact (hy (g*projectiveSlot R w a) v0).trans
    ((restrictedSlotPeriod_background_ratio R N P C  s y w hw g hc M hM v0 hv0 a).trans
      (congrArg (fun z:ℂ => (M (imageAction traceFrequency a (harmonicInclusion v0))/M (harmonicInclusion v0))*z)
        (hy g v0).symm))

theorem actualStage_detector (N : TraceHaarTransport R)

    (s : RestrictedTensorSimple.Level E) (x : ∀j : s.val,W j.val)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (actualCoreResidue R P C μ hμ N
        (RestrictedTensorSimple.stageInclusion W e E s (PiTensorProduct.tprod ℂ x))) 1 ≠ 0)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃M : Theta traceFrequency →L[ℂ] ℂ,
      M ∈ whittakerSpace traceFrequency traceCharacter ∧
      M (harmonicInclusion (x ⟨Sum.inl w,hw⟩)) ≠ 0 := by
  obtain ⟨y,hy⟩ := actualSlot_period_lift R P C μ hμ N s x w hw
  refine ⟨actualWhittakerExtension R N P C  s y w hw,
    actualWhittakerExtension_mem R N P C  s y w hw,?_⟩
  rw [actualWhittakerExtension_core,←hy]
  simpa [actualSlotTensor,MultilinearMap.toLinearMap_apply] using hx

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.ArchimedeanPartialProducts
section






noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open MomentSources KPSmoothActualFlowData
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def archPartial (t : Finset (InfinitePlace F))
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) : MomentSources.Group R :=
  archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 (fun w => if w ∈ t then a w else 1)

theorem archPartial_empty (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) :
    archPartial R ∅ a = 1 := by
  simp only [archPartial,Finset.notMem_empty,ite_false]
  exact (archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).1

theorem archPartial_insert (t : Finset (InfinitePlace F)) (w : InfinitePlace F) (hw : w ∉ t)
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) :
    archPartial R (insert w t) a = archPartial R t a * projectiveSlot R w (a w) := by
  unfold archPartial projectiveSlot
  rw [←(archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).2.1]
  congr 1
  funext u
  by_cases hu : u = w
  · subst u
    simp [hw]
  · simp [hu]

theorem archPartial_projection_not_mem (t : Finset (InfinitePlace F)) (w : InfinitePlace F)
    (hw : w ∉ t) (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) :
    PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12
      (archPartial R t a) w = 1 := by
  change PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12
    (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
      (fun u => if u ∈ t then a u else 1)) w = 1
  rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
  simp [hw]

theorem archPartial_univ (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) :
    archPartial R Finset.univ a = archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 a := by
  simp [archPartial]

end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ArchimedeanTensorProduct
section







noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration TensorActionSource KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CurrentOutputExtension KPCplxActualImage KPCplxWhittakerUnique

def actualStagePeriod (N : TraceHaarTransport R) (s : RestrictedTensorSimple.Level E)
    (x : ∀j : s.val,W j.val) (g : Group R) : ℂ :=
  fourier R (KPWildKernelUpperBound.quotientHaar F)
    (actualCoreResidue R P C μ hμ N
      (RestrictedTensorSimple.stageInclusion W e E s (PiTensorProduct.tprod ℂ x))) g

theorem actualStage_period_ratio (N : TraceHaarTransport R)

    (s : RestrictedTensorSimple.Level E) (x : ∀j : s.val,W j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) (g : Group R)
    (hg : PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g w = 1)
    (M : Theta traceFrequency →L[ℂ] ℂ)
    (hM : M ∈ whittakerSpace traceFrequency traceCharacter)
    (hv0 : M (harmonicInclusion (x ⟨Sum.inl w,hw⟩)) ≠ 0)
    (a : KPCplxCharacterHaar.ComplexPGL2) :
    actualStagePeriod R P C μ hμ N s x (g*projectiveSlot R w a) =
    (M (imageAction traceFrequency a (harmonicInclusion (x ⟨Sum.inl w,hw⟩)))/
      M (harmonicInclusion (x ⟨Sum.inl w,hw⟩)))*actualStagePeriod R P C μ hμ N s x g := by
  simpa [actualStagePeriod,actualSlotTensor,MultilinearMap.toLinearMap_apply] using
    actualSlot_period_ratio R P C μ hμ N  s x w hw g hg M hM (x ⟨Sum.inl w,hw⟩) hv0 a

theorem actualStage_arch_product (N : TraceHaarTransport R)

    (s : RestrictedTensorSimple.Level E) (x : ∀j : s.val,W j.val)
    (hw : ∀w : InfinitePlace F, Sum.inl w∈s.val)
    (M : InfinitePlace F → Theta traceFrequency →L[ℂ] ℂ)
    (hM : ∀w, M w ∈ whittakerSpace traceFrequency traceCharacter)
    (hv : ∀w, M w (harmonicInclusion (x ⟨Sum.inl w,hw w⟩)) ≠ 0)
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2)
    (t : Finset (InfinitePlace F)) (g : Group R)
    (hg : ∀w, PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g w = 1) :
    actualStagePeriod R P C μ hμ N s x (g*archPartial R t a) =
    (∏w∈t, (M w (imageAction traceFrequency (a w) (harmonicInclusion (x ⟨Sum.inl w,hw w⟩)))/
      M w (harmonicInclusion (x ⟨Sum.inl w,hw w⟩)))) *
      actualStagePeriod R P C μ hμ N s x g := by
  induction t using Finset.induction_on with
  | empty => simp [archPartial_empty]
  | @insert w t hwt ih =>
    have hb : PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12
        (g*archPartial R t a) w = 1 := by
      rw [map_mul]
      rw [Pi.mul_apply,hg w,archPartial_projection_not_mem R t w hwt a,one_mul]
    rw [archPartial_insert R t w hwt a,←mul_assoc,
      actualStage_period_ratio R P C μ hμ N  s x w (hw w) (g*archPartial R t a) hb (M w) (hM w) (hv w) (a w),
      ih,Finset.prod_insert hwt]
    exact (mul_assoc _ _ _).symm

theorem actualStage_arch_background (N : TraceHaarTransport R)

    (s : RestrictedTensorSimple.Level E) (x : ∀j : s.val,W j.val)
    (hx : actualStagePeriod R P C μ hμ N s x 1 ≠ 0)
    (hw : ∀w : InfinitePlace F, Sum.inl w∈s.val)
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) :
    ∃c : ℂ, ∀y : ∀j : s.val,W j.val,
      (∀w, y ⟨Sum.inl w,hw w⟩ = x ⟨Sum.inl w,hw w⟩) →
      ∀g : Group R,
      (∀w, PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g w = 1) →
      actualStagePeriod R P C μ hμ N s y
        (g*KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 a) =
        c*actualStagePeriod R P C μ hμ N s y g := by
  let M : InfinitePlace F → Theta traceFrequency →L[ℂ] ℂ := fun w =>
    Classical.choose (actualStage_detector R P C μ hμ N  s x hx w (hw w))
  have hM : ∀w, M w ∈ whittakerSpace traceFrequency traceCharacter := fun w =>
    (Classical.choose_spec (actualStage_detector R P C μ hμ N  s x hx w (hw w))).1
  have hv : ∀w, M w (harmonicInclusion (x ⟨Sum.inl w,hw w⟩)) ≠ 0 := fun w =>
    (Classical.choose_spec (actualStage_detector R P C μ hμ N  s x hx w (hw w))).2
  refine ⟨∏w, (M w (imageAction traceFrequency (a w) (harmonicInclusion (x ⟨Sum.inl w,hw w⟩)))/
      M w (harmonicInclusion (x ⟨Sum.inl w,hw w⟩))),?_⟩
  intro y hy g hg
  have hvy : ∀w, M w (harmonicInclusion (y ⟨Sum.inl w,hw w⟩)) ≠ 0 := by
    intro w
    simpa only [hy] using hv w
  simpa only [archPartial_univ,hy] using
    actualStage_arch_product R P C μ hμ N  s y hw M hM hvy a Finset.univ g hg

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.ArchimedeanCentralAction
section






noncomputable section
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRawArchCenter
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open _root_.DedekindZetaZeroFree.KPContFlatLogNormSmooth renaming sectionTuple → KPContFlatLogNormSmooth.sectionTuple
open _root_.DedekindZetaZeroFree.KPContFlatLogNormSmooth renaming sectionTuple_insertion → KPContFlatLogNormSmooth.sectionTuple_insertion

def archMatrices (h : RestrictedCover F ζ hζ) (w : InfinitePlace F) :=
  Matrix.GeneralLinearGroup.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
    (h (Sum.inl w)).g

theorem section_g (h : RestrictedCover F ζ hζ) (hf : ∀q:KPFinitePlace F,h (Sum.inr q)=1)
    (v : KPHilbert.Place F) :
    (KPContFlatLogNormSmooth.sectionTuple F ζ hζ (archMatrices F ζ hζ h) v).g=(h v).g := by
  cases v with
  | inl w =>
    change Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ _) = _
    rw [←MonoidHom.comp_apply,←Matrix.GeneralLinearGroup.map_comp]
    simp
  | inr q => simp [KPContFlatLogNormSmooth.sectionTuple,hf]

theorem projection_section (h : RestrictedCover F ζ hζ) (hf : ∀q:KPFinitePlace F,h (Sum.inr q)=1) :
    restrictedProjection F ζ hζ (KPContFlatLogNormSmooth.sectionTuple F ζ hζ (archMatrices F ζ hζ h))=
    restrictedProjection F ζ hζ h := by
  apply Units.ext
  ext i j
  apply Prod.ext
  · funext w
    exact congrArg (fun g=>g i j) (section_g F ζ hζ h hf (Sum.inl w))
  · apply RestrictedProduct.ext
    intro q
    exact congrArg (fun g=>g i j) (section_g F ζ hζ h hf (Sum.inr q))

theorem raw_arch_center (h : RestrictedCover F ζ hζ) (hf : ∀q:KPFinitePlace F,h (Sum.inr q)=1) :
    ∃ε : rootsOfUnity 3 F,
    scalarQuotient F ζ hζ (amalgamation F ζ hζ h)=
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ h))) *
      pglCentralInjection F ζ hζ ε := by
  let g := scalarQuotient F ζ hζ (amalgamation F ζ hζ h)
  let a := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g)
  have hi : scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (KPContFlatLogNormSmooth.sectionTuple F ζ hζ (archMatrices F ζ hζ h)))=a := by
    rw [KPContFlatLogNormSmooth.sectionTuple_insertion]
    apply congrArg (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ)
    funext w
    exact (PGLComplex.AdelicSlicesRaw.archProjection_restricted_eval F ζ hζ h w).symm
  have hp : pglProjection F ζ hζ g=pglProjection F ζ hζ a := by
    rw [←hi]
    change (QuotientGroup.mk' (scalarSubgroup F)) (projection F ζ hζ (amalgamation F ζ hζ h))=
      (QuotientGroup.mk' (scalarSubgroup F)) (projection F ζ hζ (amalgamation F ζ hζ _))
    rw [projection_amalgamation,projection_amalgamation,projection_section F ζ hζ h hf]
  have hk : a⁻¹*g ∈ (pglCentralInjection F ζ hζ).range := by
    rw [pglCentralInjection_kernel]
    change pglProjection F ζ hζ (a⁻¹*g)=1
    rw [map_mul,map_inv,hp,inv_mul_cancel]
  obtain ⟨ε,he⟩ := hk
  refine ⟨ε,?_⟩
  change g=a*pglCentralInjection F ζ hζ ε
  rw [he,mul_inv_cancel_left]
end DedekindZetaZeroFree.FourierContinuation.CurrentRawArchCenter

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ArchimedeanFourierCenter
section






noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRawArchCenter
open KPAdelicCoverRestrictedProduct MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S:SArithmeticData F} {η:RayClassCharacter F S.modulus}
variable (R:PrincipalMellin.ActualRecipe S η)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem fourier_center (dq:Measure (KPAdditiveQuotient F)) (f:Functions R)
    (hf:f∈regularResidualFunctions R) (ε:rootsOfUnity 3 F) (g:Group R) :
    fourier R dq f (pglCentralInjection F ζ hζ ε*g)=
      (KPGlobalTorusFunctionData.iota F ζ hζ ε:ℂ)*fourier R dq f g := by
  have hc : ∀a:Group R,a*pglCentralInjection F ζ hζ ε=pglCentralInjection F ζ hζ ε*a :=
    Subgroup.mem_center_iff.mp (pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩)
  unfold MomentSources.fourier
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  rw [←mul_assoc,hc,mul_assoc,hf.2.2 ε]
  ring

theorem raw_arch_fourier (h:RestrictedCover F ζ hζ)
    (hh:∀q:KPFinitePlace F,h (Sum.inr q)=1) :
    ∃ε:rootsOfUnity 3 F,∀(dq:Measure (KPAdditiveQuotient F))(f:Functions R),
    f∈regularResidualFunctions R → ∀a:Group R,
    fourier R dq f (scalarQuotient F ζ hζ (amalgamation F ζ hζ h)*a)=
      (KPGlobalTorusFunctionData.iota F ζ hζ ε:ℂ)*
      fourier R dq f (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ h)))*a) := by
  obtain ⟨ε,he⟩ := raw_arch_center F ζ hζ h hh
  refine ⟨ε,?_⟩
  intro dq f hf a
  conv_lhs => rw [he]
  have hc : ∀b:Group R,b*pglCentralInjection F ζ hζ ε=pglCentralInjection F ζ hζ ε*b :=
    Subgroup.mem_center_iff.mp (pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩)
  rw [hc,mul_assoc]
  exact fourier_center R dq f hf ε _
end DedekindZetaZeroFree.FourierContinuation.CurrentRawArchCenter

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SphericalFactorizationForms
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory MomentSources FourierContinuation FourierContinuation.ComplexLines
open KPCplxActualImage KPCplxWhittakerUnique
open KPActualReflectionData.StandardLocalSource
open KPReferenceChange.StandardComplexImage
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

 theorem factorization_complex_ell (D : TensorLocalLines R N) (w : InfinitePlace F) :
    D.factorization.ell (Sum.inl w)=D.localEll (Sum.inl w) := by
  letI : DecidableEq (KPHilbert.Place F) := FourierContinuation.instDecidableEqPlace
  dsimp only [TensorLocalLines.factorization]
  exact Function.update_of_ne (by simp) _ _

theorem traceWhittaker_actual (w : InfinitePlace F)
    (L : Theta traceFrequency →L[ℂ] ℂ)
    (hL : L ∈ whittakerSpace traceFrequency traceCharacter) :
    L ∈ localWhittakerSpace _ (Theta frequency) (complexRootAction R.A w)
      (complexRawPsi w).toAddChar.toMonoidHom := by
  intro t v
  change L (complexRootAction R.A w (Multiplicative.ofAdd t.toAdd) v)=
    (complexRawPsi w).toAddChar t.toAdd*L v
  rw [complexRootAction_apply,complexRawPsi_trace,trace_character]
  exact hL (coordinate R.A w t.toAdd) v

theorem factorization_smooth_forms (D : TensorLocalLines R N)
    (hline : ∀w, D.toTensorHC.sliceLine (Sum.inl w)≤traceLine) :
    ∃ L : ∀w:InfinitePlace F, Theta frequency →L[ℂ] ℂ,
      (∀w v,L w (coreInStandardImage v)=D.factorization.ell (Sum.inl w) v) ∧
      (∀w,L w∈localWhittakerSpace _ (Theta frequency) (complexRootAction R.A w)
        (complexRawPsi w).toAddChar.toMonoidHom) ∧
      (∀w,L w sphericalSeed ≠ 0) := by
  have hex (w : InfinitePlace F) : ∃L:Theta traceFrequency →L[ℂ] ℂ,
      L∈whittakerSpace traceFrequency traceCharacter ∧
      restriction L=D.localEll (Sum.inl w) := by
    exact Submodule.mem_map.mp (hline w (D.localEll_mem (Sum.inl w)))
  choose L hL he using hex
  have hr (w : InfinitePlace F) (v : KPGlobalResidualConstruction.complexCore) :
      L w (coreInStandardImage v)=D.factorization.ell (Sum.inl w) v := by
    rw [factorization_complex_ell]
    exact LinearMap.congr_fun (he w) v
  have hw (w : InfinitePlace F) := traceWhittaker_actual (R:=R) w (L w) (hL w)
  refine ⟨L,hr,hw,?_⟩
  intro w
  have hn : L w ≠ 0 := by
    intro hz
    apply D.localEll_ne (Sum.inl w)
    rw [←he w,hz,map_zero]
  have h := continuous_whittaker_sphericalCore_ne_zero R.A w (L w) (hw w) hn
  simpa only [coreInStandardImage_spherical] using h
theorem factorization_trace_forms (D : TensorLocalLines R N)
    (hline : ∀w, D.toTensorHC.sliceLine (Sum.inl w)≤traceLine) :
    ∃ L : ∀w:InfinitePlace F, Theta frequency →L[ℂ] ℂ,
      (∀w v,L w (coreInStandardImage v)=D.factorization.ell (Sum.inl w) v) ∧
      (∀w,L w∈whittakerSpace traceFrequency traceCharacter) ∧
      (∀w,L w sphericalSeed ≠ 0) := by
  have hex (w : InfinitePlace F) : ∃L:Theta traceFrequency →L[ℂ] ℂ,
      L∈whittakerSpace traceFrequency traceCharacter ∧
      restriction L=D.localEll (Sum.inl w) := by
    exact Submodule.mem_map.mp (hline w (D.localEll_mem (Sum.inl w)))
  choose L hL he using hex
  have hr (w : InfinitePlace F) (v : KPGlobalResidualConstruction.complexCore) :
      L w (coreInStandardImage v)=D.factorization.ell (Sum.inl w) v := by
    rw [factorization_complex_ell]
    exact LinearMap.congr_fun (he w) v
  have hw (w : InfinitePlace F) := traceWhittaker_actual (R:=R) w (L w) (hL w)
  refine ⟨L,hr,hL,?_⟩
  intro w
  have hn : L w ≠ 0 := by
    intro hz
    apply D.localEll_ne (Sum.inl w)
    rw [←he w,hz,map_zero]
  have h := continuous_whittaker_sphericalCore_ne_zero R.A w (L w) (hw w) hn
  simpa only [coreInStandardImage_spherical] using h
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.CovariantExtension
section






noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CovariantAssembly
open MomentSources NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

theorem update_instances {ι : Type} {β : ι → Type} (d e : DecidableEq ι)
    (f : ∀ i, β i) (i : ι) (b : β i) :
    @Function.update ι β d f i b = @Function.update ι β e f i b :=
  congrArg (fun deq => @Function.update ι β deq f i b) (Subsingleton.elim d e)

def add_finite (D : Generated R N) (h : ∀ q (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (s : RestrictedTensorSimple.Level D.bad) (hq : Sum.inr q ∈ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) g,
    D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
          (D.finiteData q).haar (D.finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩))))) g =
    D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x))
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a))) : FiniteCovariant R N where
  toGenerated := D
  finite_intertwining := by
    intro q a s hq x g
    let value : actualLocal R D.finiteData (Sum.inr q) :=
      KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
        (x ⟨Sum.inr q,hq⟩)
    have hu := update_instances
      (@Subtype.instDecidableEq (KPHilbert.Place F) (fun j => j ∈ s.val)
        NonDegenerate.instDecidableEqPlace)
      (inferInstance : DecidableEq s.val) x ⟨Sum.inr q,hq⟩ value
    exact (congrArg (fun y : ∀ j : s.val, actualLocal R D.finiteData j.val =>
      D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
        (PiTensorProduct.tprod ℂ y)) g) hu).trans (h q a s hq x g)

def add_complex (D : FiniteCovariant R N) (h : ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (s : RestrictedTensorSimple.Level D.bad) (hw : Sum.inl w ∈ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) g,
    D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w, hw⟩
        (KPGlobalResidualConstruction.complexCoreSU2Action k (x ⟨Sum.inl w, hw⟩))))) g =
    D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x))
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k)) : ComplexCovariant R N where
  toFiniteCovariant := D
  complex_intertwining := by
    have hd : (NonDegenerate.instDecidableEqPlace : DecidableEq (KPHilbert.Place F)) =
        (inferInstance : DecidableEq (KPHilbert.Place F)) := Subsingleton.elim _ _
    rw [hd]
    exact h

end DedekindZetaZeroFree.FourierContinuation.CovariantAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.ComplexSlices
section












noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

include μ hμ in
def canonicalCovariantNative
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0) :
    NonDegenerate.ComplexCovariant R N := by
  let t : RestrictedTensorSimple.Level (bad R.A P C) := ⟨bad R.A P C,le_rfl⟩
  let x := RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
    (bad R.A P C) t (PiTensorProduct.tprod ℂ u)
  let Q := repeatedCoreSources R P C x hspherical
  let S05 : JointRootAlignedSources R N := ⟨hR,N,rfl,Q⟩
  let T := Classical.choice (SharedSource.selected_realization_exists  R S05)
  have hD : ∀ v, T.theta v = coreResidue R P C x := by
    intro v
    exact ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).residue_selected T v).symm
  let D : NonDegenerate.PeriodSource R N := {
    toJointRealizedFlatSources := ⟨S05,T⟩
    probe := 1
    coefficient := fourier R Q.dq (T.theta 1) 1
    coefficient_ne := by rw [hD]; exact hx
    period_limit := fourier_residue_tendsto T 1 1 }
  let y : ∀ j : t.val, MomentSources.actualLocal R (actualImageData R P C μ hμ) j.val :=
    fun j => TensorActionSource.sourceQuotient R (actualImageData R P C μ hμ) j.val (u j)
  have hy : TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ)
      t.val (PiTensorProduct.tprod ℂ u) = PiTensorProduct.tprod ℂ y :=
    PiTensorProduct.map_tprod _ u
  let B : NonDegenerate.Faithful R N := {
    toDictionary := {
      toPeriodSource := D
      finiteData := actualImageData R P C μ hμ
      references := actualReference R P C μ hμ
      bad := bad R.A P C
      bad_exact := by
        intro p
        cases p <;> simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad,hC]
      scalarSlot := TensorSeedSource.scalarSlot R
      coreMap := actualCoreResidue R P C μ hμ N
      selected := fun _ => RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ y)
      selected_eq := by
        intro v
        rw [← hy,actualCoreResidue_source_stage]
        exact (hD v).symm
      selected_frozen_stage := fun _ => ⟨t,y,rfl,rfl⟩ }
    core_injective := actualCoreResidue_injective R P C μ hμ N hC
    regular := actualCoreResidue_regular R P C μ hμ N }
  have hn : HCGeneration.NativeSlotComparisons B :=
    actualCoreResidue_native_slots R P C μ hμ N
  let G := HCGeneration.faithfulGeneratedOfNativeSlots B hn
  let Df := CovariantAssembly.add_finite G (by
    dsimp only [G, HCGeneration.faithfulGeneratedOfNativeSlots, B]
    exact actual_finite_covariance R P C μ hμ N)
  let DC := CovariantAssembly.add_complex Df (by
    dsimp only [Df, CovariantAssembly.add_finite, G, HCGeneration.faithfulGeneratedOfNativeSlots, B]
    exact actual_complex_covariance R P C μ hμ N)
  exact DC

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

theorem canonicalCovariantNative_native :
    RootDerivatives.NativeLieComparison R (DC).finiteData (DC).references (DC).bad (DC).coreMap := by
  change RootDerivatives.NativeLieComparison R (actualImageData R P C μ hμ)
    (actualReference R P C μ hμ) (bad R.A P C) (actualCoreResidue R P C μ hμ N)
  exact RootDerivatives.actualCoreResidue_nativeLie R P C μ hμ N

def canonicalComplexSlice (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀j : s.val,actualLocal R H j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) (g : Group R) :
    KPGlobalResidualConstruction.complexCore →ₗ[ℂ] ℂ :=
  (coreStageMultilinear (actualLocal R (HC).finiteData) (HC).references (HC).bad
    ((HC).literalPeriod g) s).toLinearMap x ⟨Sum.inl w,hw⟩

theorem canonicalComplexSlice_source_lift
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀j : s.val,actualLocal R H j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃y : ∀j : s.val,Plus R.A P C j.val, ∀g : Group R,
      ∀v : KPGlobalResidualConstruction.complexCore,
      canonicalComplexSlice R P C μ hμ  hR N hC u hspherical hx s x w hw g v =
        ComplexLines.restrictedSlotPeriod R P C s y w hw g v := by
  obtain ⟨y,hy⟩ := ComplexLines.actualSlot_period_lift R P C μ hμ N s x w hw
  exact ⟨y,hy⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Sources.CovariantConstruction
section










noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

include μ hμ in
theorem exists_covariant_from_initial_plus
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0) :
    Nonempty (NonDegenerate.ComplexCovariant R N) := by
  let t : RestrictedTensorSimple.Level (bad R.A P C) := ⟨bad R.A P C,le_rfl⟩
  let x := RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
    (bad R.A P C) t (PiTensorProduct.tprod ℂ u)
  obtain ⟨D,hD,hflat⟩ := exists_repeated_core_period_source R P C  hR N x hspherical hx
  let y : ∀ j : t.val, MomentSources.actualLocal R (actualImageData R P C μ hμ) j.val :=
    fun j => TensorActionSource.sourceQuotient R (actualImageData R P C μ hμ) j.val (u j)
  have hy : TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ)
      t.val (PiTensorProduct.tprod ℂ u) = PiTensorProduct.tprod ℂ y :=
    PiTensorProduct.map_tprod _ u
  let B : NonDegenerate.Faithful R N := {
    toDictionary := {
      toPeriodSource := D
      finiteData := actualImageData R P C μ hμ
      references := actualReference R P C μ hμ
      bad := bad R.A P C
      bad_exact := by
        intro p
        cases p <;> simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad,hC]
      scalarSlot := TensorSeedSource.scalarSlot R
      coreMap := actualCoreResidue R P C μ hμ N
      selected := fun _ => RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ y)
      selected_eq := by
        intro v
        rw [← hy,actualCoreResidue_source_stage]
        exact (hD v).symm
      selected_frozen_stage := fun _ => ⟨t,y,rfl,rfl⟩ }
    core_injective := actualCoreResidue_injective R P C μ hμ N hC
    regular := actualCoreResidue_regular R P C μ hμ N }
  have hn : HCGeneration.NativeSlotComparisons B :=
    actualCoreResidue_native_slots R P C μ hμ N
  let G := HCGeneration.faithfulGeneratedOfNativeSlots B hn
  let Df := CovariantAssembly.add_finite G (by
    dsimp only [G, HCGeneration.faithfulGeneratedOfNativeSlots, B]
    exact actual_finite_covariance R P C μ hμ N)
  refine ⟨CovariantAssembly.add_complex Df ?_⟩
  dsimp only [Df, CovariantAssembly.add_finite, G, HCGeneration.faithfulGeneratedOfNativeSlots, B]
  exact actual_complex_covariance R P C μ hμ N

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.WildArchimedeanFactors
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

open KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod WildCurrentGlobalMap
local notation "D" => (DC).tensorDetected.toTensorActions

def canonicalWildPeriod (T : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level (D).bad) (hT : places T ⊆ s.val)
    (x : ∀j : s.val,actualLocal R (D).finiteData j) (g : Group R) :
    AmbientTensor F T (fiber (D) T) →ₗ[ℂ] ℂ :=
  ((D).toTensorHC.literalPeriod g).comp
    ((RestrictedTensorSimple.stageInclusion _ (D).references (D).bad s).comp
      ((RestrictedTensorSimple.insert _ (fullFiller (D) s x)
        (places T) s.val hT).comp (reindex (D) T).toLinearMap))

theorem canonicalWildPeriod_eq (T : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level (D).bad) (hT : places T ⊆ s.val)
    (x : ∀j : s.val,actualLocal R (D).finiteData j) (g : Group R)
    (z : AmbientTensor F T (fiber (D) T)) :
    canonicalWildPeriod R P C μ hμ  hR N hC u hspherical hx T s hT x g z =
    fourier R (D).sources.dq (globalMap (D) T s hT x z) g := rfl

theorem canonicalWild_arch_background (T : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level (D).bad) (hT : places T ⊆ s.val)
    (x : ∀j : s.val,actualLocal R (D).finiteData j)
    (hdet : coreStageMultilinear _ (D).references (D).bad ((D).toTensorHC.literalPeriod 1) s x ≠ 0)
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) :
    ∃c : ℂ, ∀g : Group R,
      (∀w, PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g w = 1) →
      ∀z : AmbientTensor F T (fiber (D) T),
      fourier R (D).sources.dq (globalMap (D) T s hT x z)
        (g*KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 a) =
      c*fourier R (D).sources.dq (globalMap (D) T s hT x z) g := by
  have hw : ∀w : InfinitePlace F, Sum.inl w∈s.val := fun w =>
    s.property (show Sum.inl w ∈ bad R.A P C from by
      simp [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad])
  obtain ⟨c,hc⟩ := ComplexLines.actualStage_arch_background R P C μ hμ N  s x hdet hw a
  refine ⟨c,?_⟩
  intro g hg z
  have hp : ∀y : ∀q : T,fiber (D) T q,
      fourier R (D).sources.dq (globalMap (D) T s hT x (PiTensorProduct.tprod ℂ y))
        (g*KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 a) =
      c*fourier R (D).sources.dq (globalMap (D) T s hT x (PiTensorProduct.tprod ℂ y)) g := by
    intro y
    have he : ∀w, stageTuple (D) T s x y ⟨Sum.inl w,hw w⟩ = x ⟨Sum.inl w,hw w⟩ := by
      intro w
      simp [stageTuple,places]
    have hh := hc (stageTuple (D) T s x y) he g hg
    rw [globalMap_pure]
    exact hh
  change canonicalWildPeriod R P C μ hμ  hR N hC u hspherical hx T s hT x
      (g*KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 a) z =
    c*canonicalWildPeriod R P C μ hμ  hR N hC u hspherical hx T s hT x g z
  induction z using PiTensorProduct.induction_on with
  | smul_tprod b y =>
    simp only [map_smul,smul_eq_mul,canonicalWildPeriod_eq]
    rw [hp y]
    ring
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add,h₁,h₂,mul_add]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.ComplexSliceRank
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
open KPCplxActualImage KPCplxWhittakerUnique
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

theorem canonicalComplexSlice_whittaker
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀j : s.val,actualLocal R H j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃L : KPCplxActualImage.Theta ComplexLines.traceFrequency →L[ℂ] ℂ,
      L ∈ whittakerSpace ComplexLines.traceFrequency ComplexLines.traceCharacter ∧
      ∀v : KPGlobalResidualConstruction.complexCore,
      L (ComplexLines.harmonicInclusion v) =
        canonicalComplexSlice R P C μ hμ  hR N hC u hspherical hx s x w hw 1 v := by
  obtain ⟨y,hy⟩ := canonicalComplexSlice_source_lift R P C μ hμ  hR N hC u hspherical hx s x w hw
  refine ⟨ComplexLines.actualWhittakerExtension R N P C  s y w hw,
    ComplexLines.actualWhittakerExtension_mem R N P C  s y w hw,?_⟩
  intro v
  exact (ComplexLines.actualWhittakerExtension_core R N P C  s y w hw v).trans (hy 1 v).symm

theorem canonicalCovariantNative_slice_le (w : InfinitePlace F) :
    (HC).sliceLine (Sum.inl w) ≤ ComplexLines.traceLine := by
  apply Submodule.span_le.mpr
  rintro l ⟨s,x,hw,rfl⟩
  obtain ⟨L,hL,he⟩ := canonicalComplexSlice_whittaker R P C μ hμ  hR N hC u hspherical hx s x w hw
  apply ComplexLines.mem_traceLine_of_extension _ L hL
  intro v
  convert he v using 1 <;> simp only [canonicalComplexSlice,MultilinearMap.toLinearMap_apply]
  apply congrArg _
  funext j
  by_cases hj : j = ⟨Sum.inl w,hw⟩
  · subst j
    simp
  · simp [hj]

theorem canonicalCovariantNative_complex_rank (w : InfinitePlace F) :
    Module.rank ℂ ((HC).sliceLine (Sum.inl w)) ≤ 1 := by
  apply ComplexLines.slice_rank_of_extensions (HC) w
  intro s x hw
  obtain ⟨L,hL,he⟩ := canonicalComplexSlice_whittaker R P C μ hμ  hR N hC u hspherical hx s x w hw
  refine ⟨L,hL,?_⟩
  intro v
  convert he v using 1 <;> simp only [canonicalComplexSlice,MultilinearMap.toLinearMap_apply]
  apply congrArg _
  funext j
  by_cases hj : j = ⟨Sum.inl w,hw⟩
  · subst j
    simp
  · simp [hj]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.JointArchimedeanExterior
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

open KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod WildCurrentGlobalMap
open WildFiniteExteriorAssembly KPAdelicCoverRestrictedProduct
local notation "D" => (DC).tensorDetected.toTensorActions

theorem archInsertion_commute_projection_one (g : Group R)
    (hg : ∀w, PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g w = 1)
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexPGL2) :
    Commute g (KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 a) := by
  obtain ⟨E,hE,hp,hs,hk,_⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F R.A.zeta12 R.A.primitive_zeta12
  have hm : g ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F R.A.zeta12 R.A.primitive_zeta12 := by
    rw [←hk]
    change PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 g = 1
    funext w
    exact hg w
  exact (RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F R.A.zeta12 R.A.primitive_zeta12 a ⟨g,hm⟩).symm

theorem canonicalJointArchExterior (T : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level (D).bad) (hT : places T ⊆ s.val)
    (x : ∀j : s.val,actualLocal R (D).finiteData j)
    (hdet : coreStageMultilinear _ (D).references (D).bad ((D).toTensorHC.literalPeriod 1) s x ≠ 0) :
    JointArchExterior (D) T s hT x := by
  intro h hh a ha
  let b := PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12 (rawGlobal (R := R) h)
  obtain ⟨ε,hε⟩ := CurrentRawArchCenter.raw_arch_fourier R h hh
  obtain ⟨c,hc⟩ := canonicalWild_arch_background R P C μ hμ  hR N hC u hspherical hx T s hT x hdet b
  let χ : ℂ := KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 ε
  refine ⟨χ*c,?_⟩
  intro z
  have hg : ∀w, PGLComplex.AdelicSlicesRaw.archProjection F R.A.zeta12 R.A.primitive_zeta12
      (rawGlobal (R := R) a) w = 1 := fun w => CurrentOutputExtension.raw_arch_projection_one R a w (ha w)
  have hcomm := (archInsertion_commute_projection_one R (rawGlobal (R := R) a) hg b).eq.symm
  have hreg : globalMap (D) T s hT x z ∈ regularResidualFunctions R := by
    dsimp only [globalMap,LinearMap.comp_apply]
    exact (D).regular _
  have hcenter := hε (D).sources.dq (globalMap (D) T s hT x z) hreg (rawGlobal (R := R) a)
  have harch := hc (rawGlobal (R := R) a) hg z
  calc
    _ = χ * fourier R (D).sources.dq (globalMap (D) T s hT x z)
      (KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 b * rawGlobal (R := R) a) := hcenter
    _ = χ * fourier R (D).sources.dq (globalMap (D) T s hT x z)
      (rawGlobal (R := R) a * KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 b) :=
      congrArg (fun t => χ * fourier R (D).sources.dq (globalMap (D) T s hT x z) t) hcomm
    _ = χ * (c * fourier R (D).sources.dq (globalMap (D) T s hT x z) (rawGlobal (R := R) a)) :=
      congrArg (fun t:ℂ => χ*t) harch
    _ = _ := (mul_assoc _ _ _).symm

theorem canonicalJointForm_injective (T : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level (D).bad) (hT : places T ⊆ s.val)
    (x : ∀j : s.val,actualLocal R (D).finiteData j)
    (hdet : coreStageMultilinear _ (D).references (D).bad ((D).toTensorHC.literalPeriod 1) s x ≠ 0)
    (ht : ∀q : KPFinitePlace F, Sum.inr q ∉ places T → WildCurrentTameExterior.tameSlot (Sum.inr q))
    (q : T) : Function.Injective (WildCurrentJointForm.jointForm (D) T s hT x) :=
  jointForm_injective_of_arch_exterior (DC).tensorDetected T s hT x hdet ht
    (canonicalJointArchExterior R P C μ hμ  hR N hC u hspherical hx T s hT x hdet) q

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.FiniteRank
section









noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

open KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod WildCurrentGlobalMap
open WildFiniteExteriorAssembly KPAdelicCoverRestrictedProduct
local notation "D" => (DC).tensorDetected.toTensorActions

theorem canonicalFinite_coefficient_rank (T : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level (D).bad) (hT : places T ⊆ s.val)
    (x : ∀j : s.val,actualLocal R (D).finiteData j)
    (hdet : coreStageMultilinear _ (D).references (D).bad ((D).toTensorHC.literalPeriod 1) s x ≠ 0)
    (ht : ∀q : KPFinitePlace F, Sum.inr q ∉ places T → WildCurrentTameExterior.tameSlot (Sum.inr q))
    (q : T) : Module.rank ℂ (ActualKirillov.coefficient F R.A.zeta12 R.A.primitive_zeta12 q.val
      ((D).finiteData q.val).inducing ((D).finiteData q.val).inducing.polarization
      ((D).finiteData q.val).haar ((D).finiteData q.val).haar_integer) ≤ 1 := by
  have hJ := canonicalJointForm_injective R P C μ hμ  hR N hC u hspherical hx T s hT x hdet ht q
  have hd : WildCurrentJointForm.jointForm (D) T s hT x
      (PiTensorProduct.tprod ℂ (detectedJacquetTuple (D) T s hT x))≠0 := by
    rw [detectedJacquet_pure]
    exact hdet
  exact WildTensorRankPure.local_rank_le_one_of_detected
    (Jacquet F R.A.zeta12 R.A.primitive_zeta12 T (character T) (fiber (D) T) (action (D) T))
    (detectedJacquetTuple (D) T s hT x) (WildCurrentJointForm.jointForm (D) T s hT x) hJ hd q

theorem canonicalFinite_slice_rank (T : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level (D).bad) (hT : places T ⊆ s.val)
    (x : ∀j : s.val,actualLocal R (D).finiteData j)
    (hdet : coreStageMultilinear _ (D).references (D).bad ((D).toTensorHC.literalPeriod 1) s x ≠ 0)
    (ht : ∀q : KPFinitePlace F, Sum.inr q ∉ places T → WildCurrentTameExterior.tameSlot (Sum.inr q))
    (q : T) : Module.rank ℂ ((D).toTensorHC.sliceLine (Sum.inr q.val))≤1 := by
  exact TensorActions.finite_slice_rank_le_one_of_coefficient_rank (D) q.val
    (canonicalFinite_coefficient_rank R P C μ hμ  hR N hC u hspherical hx T s hT x hdet ht q)
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Sources.CovariantExistence
section








noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem current_covariant_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) : Nonempty (NonDegenerate.ComplexCovariant R N) := by
  obtain ⟨P,C,hP,hC⟩ := EisensteinReferenceSections.FrozenFibers.exists_model_fibers R.A R.classKilled
  obtain ⟨u,hu⟩ := exists_initial_plus_fourier_ne_zero_normalized R P C N hC
  let μ := fun q : KPFinitePlace F => Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  letI : ∀ q, (μ q).IsAddHaarMeasure := fun q => inferInstance
  exact exists_covariant_from_initial_plus R P C μ
    (fun _ => Measure.addHaarMeasure_self)  hR N hC u
    (coreFlatInsertion_initial_exterior_spherical R P C hC (PiTensorProduct.tprod ℂ u)) hu

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NonzeroTensor.FiniteCoverCovariance
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation.NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detected_finite_covariant_dictionary_exists
    (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
    (prior : Nonempty (Generated R N)) :
    ∃ D : FiniteCovariant R N, D.coreMap (D.selected D.probe) ≠ 0 := by
  suffices h : Nonempty (FiniteCovariant R N) by
    obtain ⟨D⟩ := h
    exact ⟨D, D.toDictionary.image_ne⟩
  obtain ⟨D⟩ := prior
  obtain ⟨E⟩ := FourierContinuation.LiteralSource.current_covariant_nonempty  R D.aligned N
  exact ⟨E.toFiniteCovariant⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NonzeroTensor.SU2Covariance
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation.NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detected_complex_covariant_dictionary_exists
    (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
    (prior : Nonempty (FiniteCovariant R N)) :
    ∃ D : ComplexCovariant R N, D.coreMap (D.selected D.probe) ≠ 0 := by
  suffices h : Nonempty (ComplexCovariant R N) by
    obtain ⟨D⟩ := h
    exact ⟨D, D.toDictionary.image_ne⟩
  obtain ⟨D⟩ := prior
  exact FourierContinuation.LiteralSource.current_covariant_nonempty  R D.aligned N

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.UpperCurveDifferentiation
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem integrand_joint_continuous (f : Functions R) (hf : Continuous f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g) :
    Continuous (fun p : Group R × KPAdditiveQuotient F =>
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out p.2) * p.1) *
        star (adelicTraceQuotientCharacter F p.2 : ℂ)) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  have hc : Continuous (fun p : Group R × KPAdditiveQuotient F =>
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out p.2) * p.1)) := by
    apply ((IsOpenQuotientMap.id (X := Group R)).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AdeleRing.principalSubgroup (𝓞 F) F))).continuous_comp_iff.mp
    convert hf.comp (((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F R.A.zeta12 R.A.primitive_zeta12).comp continuous_snd).mul continuous_fst) using 1
    funext p
    exact integrand_mk R f hr p.2 p.1
  exact hc.mul (continuous_star.comp (continuous_subtype_val.comp
    ((continuous_adelicTraceQuotientCharacter F).comp continuous_snd)))

theorem upperCurve_continuous (w : InfinitePlace F) (b : Bool) : Continuous (upperCurve R w b) := by
  unfold upperCurve
  have he : (fun t : ℝ => KPRationalAdelicSplitting.localAdele F (Sum.inl w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
        upperLieDirection R w b)) = fun t : ℝ =>
    (Pi.single w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
      upperLieDirection R w b), 0) := rfl
  have hlocal : Continuous (fun t : ℝ => KPRationalAdelicSplitting.localAdele F (Sum.inl w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
        upperLieDirection R w b)) := by
    rw [he]
    apply Continuous.prodMk _ continuous_const
    apply continuous_pi; intro v
    by_cases hv : v = w
    · subst v
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)
      have hi : Isometry e := InfinitePlace.Completion.isometry_extensionEmbedding w
      have hs : Isometry e.symm := by
        intro x y
        simpa only [RingEquiv.apply_symm_apply] using (hi (e.symm x) (e.symm y)).symm
      convert ((hs.continuous.comp Complex.continuous_ofReal).mul
        (continuous_const (y := upperLieDirection R w b))) using 1
      funext t; exact Pi.single_eq_same w _
    · simp only [Pi.single_eq_of_ne hv]; exact continuous_const
  exact (KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
    F R.A.zeta12 R.A.primitive_zeta12).comp hlocal

theorem fourier_upperCurve_hasDeriv (dq : Measure (KPAdditiveQuotient F)) (hprob : dq Set.univ = 1)
    (f : Functions R) (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (w : InfinitePlace F) (b : Bool) (g : Group R) :
    HasDerivAt (fun t => fourier R dq f (g * upperCurve R w b t))
      (fourier R dq (upperLieDerivative R w b f) g) 0 := by
  letI : IsProbabilityMeasure dq := ⟨hprob⟩
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  let P : ℝ → KPAdditiveQuotient F → ℂ := fun t q =>
    f ((KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
      upperCurve R w b t) * star (adelicTraceQuotientCharacter F q : ℂ)
  let P' : ℝ → KPAdditiveQuotient F → ℂ := fun t q =>
    upperLieDerivative R w b f
      ((KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        upperCurve R w b t) * star (adelicTraceQuotientCharacter F q : ℂ)
  have hpair : Continuous (fun p : ℝ × KPAdditiveQuotient F => (g * upperCurve R w b p.1, p.2)) :=
    (continuous_const.mul ((upperCurve_continuous R w b).comp continuous_fst)).prodMk continuous_snd
  have hP : Continuous (Function.uncurry P) := by
    convert (integrand_joint_continuous R f hf.1 hr).comp hpair using 1
    funext p; simp only [Function.uncurry, Function.comp_def, P, mul_assoc]
  have hP' : Continuous (Function.uncurry P') := by
    convert (integrand_joint_continuous R _ (upperLieDerivative_smooth R w b f hf).1
      (fun γ => upperLieDerivative_left_invariant R w b f _ (hr γ))).comp hpair using 1
    funext p; simp only [Function.uncurry, Function.comp_def, P', mul_assoc]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (KPAdditiveQuotient F)))).exists_bound_of_continuousOn hP'.continuousOn
  have hd (t : ℝ) (q : KPAdditiveQuotient F) : HasDerivAt (fun s => P s q) (P' t q) t :=
    (upperCurve_hasDerivAt R w b f hf _ t).mul_const _
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := dq) (F := P) (F' := P') (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall (fun t => (hP.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    (by
      have he : P 0 = fun q => f (KPGlobalTorusFunctionData.N F R.A.zeta12
        R.A.primitive_zeta12 (Quotient.out q) * g) * star (adelicTraceQuotientCharacter F q : ℂ) := by
        funext q; simp only [P, upperCurve_zero, mul_one]
      rw [he]; exact fourier_integrable R dq hprob f hf.1 hr g)
    ((hP'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall (fun q t ht => hC (t,q) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ q⟩))
    (integrable_const C) (Eventually.of_forall (fun q t _ => hd t q))
  convert hi.2 using 1
  · funext t; simp only [MomentSources.fourier, P, mul_assoc]
  · simp only [MomentSources.fourier, P', upperCurve_zero, mul_one]

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.UpperTranslation
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem integrand_out_add (f : Functions R)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (x : KPAdeles F) (q : KPAdditiveQuotient F) (g : Group R) :
    f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q + x) * g) =
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out (q + QuotientAddGroup.mk x : KPAdditiveQuotient F)) * g) := by
  have he : (QuotientAddGroup.mk (Quotient.out q + x) : KPAdditiveQuotient F) =
      q + QuotientAddGroup.mk x := by
    change QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) (Quotient.out q + x) = _
    rw [map_add]; congr 1; exact Quotient.out_eq q
  simpa only [he] using (integrand_mk R f hr (Quotient.out q + x) g).symm

theorem fourier_upper_translation (dq : Measure (KPAdditiveQuotient F))
    (hHaar : dq.IsAddHaarMeasure) (hprob : dq Set.univ = 1) (f : Functions R)
    (hf : Continuous f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (x : KPAdeles F) (g : Group R) :
    MomentSources.fourier R dq f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) =
      (adelicTraceCharacter F x : ℂ) * MomentSources.fourier R dq f g := by
  letI := hHaar
  have hi := fourier_integrable R dq hprob f hf hr g
  have hit := fourier_integrable R dq hprob f hf hr
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)
  let a : KPAdditiveQuotient F := QuotientAddGroup.mk x
  have hχ : (adelicTraceQuotientCharacter F a : ℂ) = (adelicTraceCharacter F x : ℂ) := rfl
  have he (q : KPAdditiveQuotient F) : star (adelicTraceQuotientCharacter F q : ℂ) =
      (adelicTraceCharacter F x : ℂ) * star (adelicTraceQuotientCharacter F (q + a) : ℂ) := by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, star_mul, hχ]
    have hn : (adelicTraceCharacter F x : ℂ) * star (adelicTraceCharacter F x : ℂ) = 1 := by
      have h := Complex.mul_conj' (adelicTraceCharacter F x : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_pow] at h
      exact h
    calc
      _ = 1 * star (adelicTraceQuotientCharacter F q : ℂ) := (one_mul _).symm
      _ = _ := by rw [← hn]; ring
  unfold MomentSources.fourier
  have harg (q : KPAdditiveQuotient F) :
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)) =
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (q+a)) * g) := by
    rw [← mul_assoc, ← KPGlobalTorusFunctionData.N_add]
    exact integrand_out_add R f hr x q g
  calc
    _ = ∫ q, (adelicTraceCharacter F x : ℂ) •
      (f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (q+a)) * g) *
        star (adelicTraceQuotientCharacter F (q+a) : ℂ)) ∂dq := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [harg q, he q]
      simp only [smul_eq_mul]; ring
    _ = _ := by
      rw [integral_smul, smul_eq_mul]
      congr 1
      exact integral_add_right_eq_self (fun q : KPAdditiveQuotient F =>
        f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
          star (adelicTraceQuotientCharacter F q : ℂ)) a

theorem diagonal_upper (y : KPAdelicCoverRestrictedProduct.Ideles F) (x : KPAdeles F) :
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12 y *
      KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12 x =
    KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12 ((y : KPAdeles F) * x) *
      KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12 y := by
  have h := KPRationalAdelicSplitting.quotient_upper_diagonal F R.A.zeta12 R.A.primitive_zeta12
    ((y : KPAdeles F) * x) y
  have he : (y : KPAdeles F) * x * (↑y⁻¹ : KPAdeles F) = x := by
    rw [mul_comm (y : KPAdeles F) x, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [he] at h
  exact h.symm

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ArchimedeanDerivativeMultipliers
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped NumberField Classical Topology
open NumberField MeasureTheory
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources ThetaExpansion KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem localIdele_arch (y : R.A.G) (w : InfinitePlace F) :
    adeleEval F (Sum.inl w) (MomentSources.localIdele R y : KPAdeles F) = (y.1 w : w.Completion) := by
  change (Units.map (adeleEval F (Sum.inl w)).toMonoidHom (MomentSources.localIdele R y)).val = _
  unfold MomentSources.localIdele
  simp only [map_mul, map_prod]
  have he (v : KPHilbert.Place F) (z : (KPHilbert.Completion F v)ˣ) :
      Units.map (adeleEval F (Sum.inl w)).toMonoidHom (KPRationalAdelicSplitting.localIdele F v z) =
      Pi.mulSingle (M := fun v : KPHilbert.Place F => (KPHilbert.Completion F v)ˣ) v z (Sum.inl w) :=
    eval_localIdele F v (Sum.inl w) z
  simp_rw [he]
  have hinf : (∏ v : InfinitePlace F,
      Pi.mulSingle (M := fun v : KPHilbert.Place F => (KPHilbert.Completion F v)ˣ)
        (Sum.inl v) (y.1 v) (Sum.inl w)) = y.1 w := by
    rw [Finset.prod_eq_single w]
    · simp
    · intro v _ hv; simp [Pi.mulSingle_apply, Sum.inl_injective.ne hv]
    · simp
  have hfin : (∏ p : R.A.Sf,
      Pi.mulSingle (M := fun v : KPHilbert.Place F => (KPHilbert.Completion F v)ˣ)
        (Sum.inr p.val) (y.2 p) (Sum.inl w)) = 1 := by
    apply Finset.prod_eq_one; intro p _; simp
  rw [hinf, hfin, mul_one]

theorem idele_mul_localAdele (y : R.A.G) (w : InfinitePlace F) (z : w.Completion) :
    (MomentSources.localIdele R y : KPAdeles F) * KPRationalAdelicSplitting.localAdele F (Sum.inl w) z =
      KPRationalAdelicSplitting.localAdele F (Sum.inl w) ((y.1 w : w.Completion) * z) := by
  apply Prod.ext
  · funext v
    change (MomentSources.localIdele R y : KPAdeles F).1 v * Pi.single w z v =
      Pi.single w ((y.1 w : w.Completion) * z) v
    by_cases hv : v = w
    · subst v
      simp only [Pi.single_eq_same]
      have h := localIdele_arch R y w
      change (MomentSources.localIdele R y : KPAdeles F).1 w = _ at h
      rw [h]
    · simp [Pi.single_eq_of_ne hv]
  · change (MomentSources.localIdele R y : KPAdeles F).2 * 0 = 0
    simp

def complexCoordinate {R : PrincipalMellin.ActualRecipe S η} (y : R.A.G) (w : InfinitePlace F) : ℂ :=
  InfinitePlace.Completion.extensionEmbedding w (y.1 w : w.Completion)

theorem trace_upperCurve (y : R.A.G) (w : InfinitePlace F) (b : Bool) (t : ℝ) :
    (adelicTraceCharacter F ((MomentSources.localIdele R y : KPAdeles F) *
      KPRationalAdelicSplitting.localAdele F (Sum.inl w)
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
          upperLieDirection R w b)) : ℂ) =
      Complex.exp (Complex.I * (4 * Real.pi : ℂ) *
        (t : ℂ) * ((complexCoordinate y w * direction b).re : ℂ)) := by
  rw [idele_mul_localAdele]
  rw [KPRationalAdelicSplitting.localAdele, adelicTraceCharacter_arch_single,
    archTraceCharacter_of_isComplex w (R.A.complex_place w), Circle.coe_exp]
  simp only [map_mul, RingEquiv.apply_symm_apply]
  have he : InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)
      (upperLieDirection R w b) = direction b := by cases b <;> simp [upperLieDirection, direction]
  rw [he]
  change Complex.exp ((2 * Real.pi * (2 * (complexCoordinate y w * ((t : ℂ) * direction b)).re) : ℝ) * Complex.I) = _
  congr 1
  have hr : (complexCoordinate y w * ((t : ℂ) * direction b)).re =
      t * (complexCoordinate y w * direction b).re := by
    rw [show complexCoordinate y w * ((t : ℂ) * direction b) =
      (t : ℂ) * (complexCoordinate y w * direction b) by ring]
    simp [Complex.mul_re]
  rw [hr]
  push_cast
  ring

theorem fourier_upperLieDerivative (dq : Measure (KPAdditiveQuotient F))
    (hHaar : dq.IsAddHaarMeasure) (hprob : dq Set.univ = 1) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (w : InfinitePlace F) (b : Bool) (y : R.A.G) :
    MomentSources.fourier R dq (upperLieDerivative R w b f) (diagonal R y) =
      Complex.I * (4 * Real.pi : ℂ) * ((complexCoordinate y w * direction b).re : ℂ) *
        MomentSources.fourier R dq f (diagonal R y) := by
  have hcurve (t : ℝ) : MomentSources.fourier R dq f (diagonal R y * upperCurve R w b t) =
      Complex.exp (Complex.I * (4 * Real.pi : ℂ) * (t : ℂ) *
        ((complexCoordinate y w * direction b).re : ℂ)) * MomentSources.fourier R dq f (diagonal R y) := by
    rw [diagonal, upperCurve, diagonal_upper]
    change MomentSources.fourier R dq f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 _ * _) = _
    rw [fourier_upper_translation R dq hHaar hprob f hf.1 hr, trace_upperCurve R y w b t]
  have hd := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
    (Complex.I * (4 * Real.pi : ℂ))).mul_const
      ((complexCoordinate y w * direction b).re : ℂ)).cexp.mul_const
        (MomentSources.fourier R dq f (diagonal R y))
  have hd' := fourier_upperCurve_hasDeriv R dq hprob f hf hr w b (diagonal R y)
  have hfuns : (fun t => MomentSources.fourier R dq f (diagonal R y * upperCurve R w b t)) =
      fun t : ℝ => Complex.exp (Complex.I * (4 * Real.pi : ℂ) * (t : ℂ) *
        ((complexCoordinate y w * direction b).re : ℂ)) * MomentSources.fourier R dq f (diagonal R y) := funext hcurve
  rw [hfuns] at hd'
  have hh := hd'.unique hd
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, Complex.ofReal_one, mul_one] using hh

theorem angular_multiplier (y : R.A.G) (w : InfinitePlace F) (e : ℤ) (he : e = 1 ∨ e = -1) :
    (‖(y.1 w : w.Completion)‖ : ℂ) * DHCubic.angular (complexCoordinate y w) ^ e =
      if e = 1 then complexCoordinate y w else star (complexCoordinate y w) := by
  have hn : ‖complexCoordinate y w‖ = ‖(y.1 w : w.Completion)‖ := by
    have h := (InfinitePlace.Completion.isometry_extensionEmbedding w).dist_eq
      (y.1 w : w.Completion) 0
    simpa only [map_zero, dist_zero_right, complexCoordinate] using h
  have hz : complexCoordinate y w ≠ 0 := by
    intro hz
    have he := (InfinitePlace.Completion.isometry_extensionEmbedding w).injective
    have hzero : InfinitePlace.Completion.extensionEmbedding w (0 : w.Completion) = 0 := map_zero _
    exact (y.1 w).ne_zero (he (hz.trans hzero.symm))
  have hnorm : (‖complexCoordinate y w‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [← hn]
  rcases he with rfl | rfl
  · simp only [DHCubic.angular, zpow_one, ite_true]
    field_simp
  · simp only [DHCubic.angular, zpow_neg_one, show (-1 : ℤ) ≠ 1 by norm_num, ite_false]
    have hm := Complex.mul_conj' (complexCoordinate y w)
    field_simp
    exact hm.symm

theorem fourier_firstRootLocalDerivative (dq : Measure (KPAdditiveQuotient F))
    (hHaar : dq.IsAddHaarMeasure) (hprob : dq Set.univ = 1) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (w : InfinitePlace F) (e : ℤ) (he : e = 1 ∨ e = -1) (y : R.A.G) :
    MomentSources.fourier R dq (firstRootLocalDerivative R w e f) (diagonal R y) =
      ((‖(y.1 w : w.Completion)‖ : ℂ) * DHCubic.angular (complexCoordinate y w) ^ e) *
        MomentSources.fourier R dq f (diagonal R y) := by
  have hR := upperLieDerivative_smooth R w false f hf
  have hI := upperLieDerivative_smooth R w true f hf
  have hiR := fourier_integrable R dq hprob _ hR.1
    (fun γ => upperLieDerivative_left_invariant R w false f _ (hr γ)) (diagonal R y)
  have hiI := fourier_integrable R dq hprob _ hI.1
    (fun γ => upperLieDerivative_left_invariant R w true f _ (hr γ)) (diagonal R y)
  have hlin : MomentSources.fourier R dq (firstRootLocalDerivative R w e f) (diagonal R y) =
    (Complex.I * (4 * Real.pi : ℂ))⁻¹ *
      (MomentSources.fourier R dq (upperLieDerivative R w false f) (diagonal R y) +
        (if e = 1 then -Complex.I else Complex.I) *
          MomentSources.fourier R dq (upperLieDerivative R w true f) (diagonal R y)) := by
    unfold MomentSources.fourier firstRootLocalDerivative
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [integral_const_mul]
    congr 1
    calc
      _ = _ := integral_add hiR (hiI.const_mul _)
      _ = _ := by rw [integral_const_mul]; rfl
  rw [hlin, fourier_upperLieDerivative R dq hHaar hprob f hf hr,
    fourier_upperLieDerivative R dq hHaar hprob f hf hr, angular_multiplier R y w e he]
  simp only [direction, Bool.false_eq_true, if_false, if_true, mul_one, Complex.mul_I_re,
    Complex.ofReal_neg]
  have hpi : (4 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hparts := Complex.re_add_im (complexCoordinate y w)
  rcases he with rfl | rfl
  · simp only [ite_true]
    field_simp
    linear_combination (MomentSources.fourier R dq f (diagonal R y)) * hparts
  · simp only [show (-1 : ℤ) ≠ 1 by norm_num, ite_false]
    have hp := congrArg star hparts
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I] at hp
    simp only [Complex.star_def]
    field_simp
    linear_combination (MomentSources.fourier R dq f (diagonal R y)) * hp

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.RootDerivativePeriods
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem fourier_firstRootList (dq : Measure (KPAdditiveQuotient F))
    (hHaar : dq.IsAddHaarMeasure) (hprob : dq Set.univ = 1)
    (B : FirstRootCutoffs R) (l : List (InfinitePlace F))
    (f : Functions R) (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (y : R.A.G) :
    MomentSources.fourier R dq
      (l.foldr (fun w h => firstRootLocalDerivative R w (B.exponent w) h) f) (diagonal R y) =
      (l.map (fun w => (‖(y.1 w : w.Completion)‖ : ℂ) *
        DHCubic.angular (complexCoordinate y w) ^ B.exponent w)).prod *
          MomentSources.fourier R dq f (diagonal R y) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hreg := firstRootList_regular R B l f hf hr
    rw [List.foldr_cons, fourier_firstRootLocalDerivative R dq hHaar hprob _ hreg.1
      hreg.2 w (B.exponent w) (B.sign w), ih]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

theorem fourier_firstRootDerivatives (dq : Measure (KPAdditiveQuotient F))
    (hHaar : dq.IsAddHaarMeasure) (hprob : dq Set.univ = 1)
    (B : FirstRootCutoffs R) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (y : R.A.G) :
    MomentSources.fourier R dq (firstRootDerivatives R B f) (diagonal R y) =
      firstRootMultiplier R B y * MomentSources.fourier R dq f (diagonal R y) := by
  unfold firstRootDerivatives
  rw [fourier_firstRootList R dq hHaar hprob B _ f hf hr]
  unfold firstRootMultiplier
  congr 1
  exact Finset.prod_map_toList _ _

theorem firstRootDerivatives_period (N : TraceHaarTransport R)
    (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R) (J : FirstRootProjected R N A B)
    (v : R.A.UnitQuotient) (y : R.A.G) :
    MomentSources.fourier R J.base.sources.dq
      (firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) (diagonal R y) =
      firstRootMultiplier R J.cutoffs y *
        MomentSources.fourier R J.base.sources.dq (J.base.realization.theta v) (diagonal R y) := by
  have ha := J.base.realization.automorphic v
  exact fourier_firstRootDerivatives R J.base.sources.dq J.base.sources.quotientHaar
    J.base.sources.probability J.cutoffs (J.base.realization.theta v) ha.1 ha.2.1 y

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.ReflectedPeriodAveraging
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem reverse_digit_period {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (i : OrbitIndex R) (y : R.A.G)
    (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    Integrable (orbitFrequencyIntegrand R C.sources C.realization v i
      (signedArgument R m false y d)) C.sources.dq ∧
    orbitFrequencyValue R C.sources C.realization v i (signedArgument R m false y d) =
      fourier R C.sources.dq (C.realization.theta v)
        (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
          (Units.map (algebraMap F (KPAdeles F)).toMonoidHom ((Quotient.out i.1) * i.2.val)) *
          (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R y *
            KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d))) := by
  refine ⟨C.absolute.orbit_period_integrable v i _, ?_⟩
  rw [orbitFrequencyValue_eq_fourier]
  rfl

theorem orbitSheet_reverse_period_word {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (i : OrbitIndex R) (l : PositiveAxis) (z : Sheet R.A l) :
    orbitSheet R C v m false i l z =
      (if QuotientGroup.mk' R.A.sixthPowers z.val ∈ R.probe.correction.B then 1 else 0) *
        (C.packet.branch v z.val)⁻¹ *
        ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
          digitWeight R m d * fourier R C.sources.dq (C.realization.theta v)
            (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
              (Units.map (algebraMap F (KPAdeles F)).toMonoidHom ((Quotient.out i.1) * i.2.val)) *
              (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R z.val *
                KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d))) := by
  unfold orbitSheet
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [(reverse_digit_period R C v i z.val m d).2]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.DisjointPlaceWeylCommutation
section







noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_rationalUnit → eval_rationalUnit
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

abbrev restrictedLift : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 →* Group R :=
  (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12)

theorem restrictedLift_commute_single
    (a : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (p : KPFinitePlace F) (ha : a (Sum.inr p) = 1)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    Commute (restrictedLift R a) (finitePeriodLift R p b) := by
  change Commute (restrictedLift R a)
    (restrictedLift R (KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) b))
  apply Commute.map
  change a * _ = _ * a
  apply RestrictedProduct.ext
  intro w
  change a w * Pi.mulSingle (Sum.inr p) b w = Pi.mulSingle (Sum.inr p) b w * a w
  by_cases hw : w = Sum.inr p
  · subst w; simp [ha]
  · simp [Pi.mulSingle_eq_of_ne hw]

def sWeylTuple : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
  ⟨fun w => match w with
    | Sum.inl u => KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl u)
    | Sum.inr p => if p ∈ R.A.Sf then KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) else 1,
    by
      have h := KPRationalAdelicSplitting.WCoordinates_restricted F R.A.zeta12 R.A.primitive_zeta12
      filter_upwards [h] with w hw
      cases w with
      | inl w => exact hw
      | inr p =>
        dsimp only
        split_ifs <;> first | exact hw | exact (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)).one_mem⟩

def exteriorWeylTuple : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
  (sWeylTuple R)⁻¹ * KPRationalAdelicSplitting.WTuple F R.A.zeta12 R.A.primitive_zeta12

theorem exteriorWeylTuple_mem (w : KPHilbert.Place F) :
    exteriorWeylTuple R w ∈ DigitMasks.exteriorFactor R w := by
  cases w with
  | inl w =>
    change (KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))⁻¹ * _ ∈ (⊥ : Subgroup _)
    simp
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · simp [exteriorWeylTuple, sWeylTuple, DigitMasks.exteriorFactor, hp]
    · change (if p ∈ R.A.Sf then KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) else 1)⁻¹ *
        KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) ∈ _
      rw [if_neg hp, inv_one, one_mul]
      simp only [DigitMasks.exteriorFactor, dif_pos hp]
      refine ⟨KPStandardLocalRootLifts.integralW F p, ?_⟩
      change KPLocalCover.CubicGL2Raw.mk _ _ = _
      exact (KPStandardLocalRootLifts.W_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p
        (fun h3 => DigitMasks.exterior_not_bad R p hp (Or.inr h3))).symm

theorem sDiagonal_exterior (y : R.A.G) (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y) (Sum.inr p) = 1 := by
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) _ = 1
  have he := DigitMasks.localIdele_exterior R y p hp
  have he' : Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p)).toMonoidHom (localIdele R y) = 1 := he
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)
    (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p)).toMonoidHom (localIdele R y)) = 1
  rw [he', KPStandardLocalRootLifts.A_one]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorSlotExtraction
section






noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField
open _root_.DedekindZetaZeroFree.RestrictedTensorSimple renaming inclusion_insert → inclusion_insert
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)
local notation "V" => actualLocal R D.finiteData

theorem exterior_three_unit (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    (3 : (ValuativeRel.valuation (p.adicCompletion F)).integer) ∉
      IsLocalRing.maximalIdeal (ValuativeRel.valuation (p.adicCompletion F)).integer := by
  have h6 : IsUnit (6 : KPTameCompact.O F p) :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation (p.adicCompletion F)))).mpr
        (by rw [map_ofNat]; exact ExteriorWhittakerValues.exterior_good_six (R := R) ⟨p, hp⟩)
  have h3 : IsUnit (3 : KPTameCompact.O F p) := by
    apply isUnit_of_mul_isUnit_right (x := (2 : KPTameCompact.O F p))
    convert h6 using 1 <;> norm_num
  exact fun h => (IsLocalRing.mem_maximalIdeal _).mp h h3

theorem selected_stage_with_exterior (v : R.A.UnitQuotient)
    (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    ∃ (s : RestrictedTensorSimple.Level D.bad) (hq : Sum.inr p ∈ s.val)
      (x : ∀ w : s.val, V w),
      D.coreMap (RestrictedTensorSimple.stageInclusion V D.references D.bad s
        (PiTensorProduct.tprod ℂ x)) = T.theta v ∧
      x ⟨Sum.inr p, hq⟩ = D.references (Sum.inr p) := by
  obtain ⟨s, x, hs, hx⟩ := D.selected_frozen_stage v
  have hn : Sum.inr p ∉ s.val := by
    rw [hs, D.bad_exact]
    simp only [Sum.inr_ne_inl, false_and, exists_false, Sum.inr.injEq, false_or]
    rintro ⟨q, hq, hmem⟩
    subst q
    exact hp hmem
  let t : RestrictedTensorSimple.Level D.bad :=
    ⟨insert (Sum.inr p) s.val, s.property.trans (Finset.subset_insert _ _)⟩
  let y : ∀ w : t.val, V w := fun w =>
    if h : w.val ∈ s.val then x ⟨w.val, h⟩ else D.references w
  have he : RestrictedTensorSimple.stageInclusion V D.references D.bad t (PiTensorProduct.tprod ℂ y) =
      RestrictedTensorSimple.stageInclusion V D.references D.bad s (PiTensorProduct.tprod ℂ x) := by
    have h := LinearMap.congr_fun (inclusion_insert V D.references D.bad s t (Finset.subset_insert _ _))
      (PiTensorProduct.tprod ℂ x)
    simp only [LinearMap.comp_apply, RestrictedTensorSimple.insert_pure] at h
    refine Eq.trans ?_ h
    congr 2
    funext w
    dsimp only [y]
    split_ifs <;> rfl
  refine ⟨t, Finset.mem_insert_self _ _, y, ?_, ?_⟩
  · rw [he, ← hx, D.selected_eq]
  · simp [y, hn]

theorem fourier_exterior_single (v : R.A.UnitQuotient) (p : KPFinitePlace F)
    (hp : p ∉ R.A.Sf)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (g : Group R)
    (hg : ∀ t : p.adicCompletion F, Commute g (finitePeriodLift R p
      (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) t))) :
    fourier R Q.dq (T.theta v) (g * finitePeriodLift R p a) =
      D.ell (Sum.inr p)
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
          (D.finiteData p).haar (D.finiteData p).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a)
          (D.references (Sum.inr p))) * fourier R Q.dq (T.theta v) g := by
  obtain ⟨s, hq, x, hx, href⟩ := selected_stage_with_exterior R D v p hp
  have hn : Sum.inr p ∉ D.bad := by
    rw [D.bad_exact]
    simp only [Sum.inr_ne_inl, false_and, exists_false, Sum.inr.injEq, false_or]
    rintro ⟨q, hq, hmem⟩
    subst q
    exact hp hmem
  let b := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
    (D.finiteData p).haar (D.finiteData p).haar_integer
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a)
    (D.references (Sum.inr p))
  have he := finiteSlotPeriod_exterior R D s x p hq (exterior_three_unit R p hp)
    (D.reference_value _ hn) g hg b
  have hu : Function.update x ⟨Sum.inr p, hq⟩ (D.references (Sum.inr p)) = x := by
    rw [← href, Function.update_eq_self]
  have ht := tensor_finite_translate R D s x p hq a g
  rw [href, hx] at ht
  rw [← ht]
  change finiteSlotPeriod R D s x p hq g b = _
  rw [he]
  simp only [finiteSlotPeriod, LinearMap.comp_apply, tensorPeriod, LinearMap.coe_mk,
    AddHom.coe_mk, MultilinearMap.toLinearMap_apply, hu, hx]
  rfl

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteExteriorProduct
section






noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

abbrev exteriorSlotValue (p : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) : ℂ :=
  D.ell (Sum.inr p)
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
      (D.finiteData p).haar (D.finiteData p).haar_integer
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a)
      (D.references (Sum.inr p)))

def exteriorFiniteTuple (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (a : ∀ p : ThetaBranch.ExteriorPrime R.A,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
  ⟨fun w => match w with
    | Sum.inl _ => 1
    | Sum.inr p => if hp : p ∉ R.A.Sf then
        if (⟨p, hp⟩ : ThetaBranch.ExteriorPrime R.A) ∈ P then a ⟨p, hp⟩ else 1
      else 1,
    by
      have he : ∀ᶠ w : KPHilbert.Place F in Filter.cofinite,
          w ∉ P.image (fun p => Sum.inr p.val) := (P.image _).finite_toSet.compl_mem_cofinite
      filter_upwards [he] with w hw
      cases w with
      | inl w => exact (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)).one_mem
      | inr p =>
        dsimp only
        by_cases hp : p ∉ R.A.Sf
        · rw [dif_pos hp, if_neg (fun hm => hw (Finset.mem_image.mpr ⟨⟨p, hp⟩, hm, rfl⟩))]
          exact (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)).one_mem
        · rw [dif_neg hp]
          exact (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)).one_mem⟩

theorem exteriorFiniteTuple_off (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (a : ∀ p : ThetaBranch.ExteriorPrime R.A,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (w : KPHilbert.Place F) (hw : ∀ p ∈ P, w ≠ Sum.inr p.val) :
    exteriorFiniteTuple R P a w = 1 := by
  cases w with
  | inl w => rfl
  | inr p =>
    change (if hp : p ∉ R.A.Sf then if (⟨p, hp⟩ : ThetaBranch.ExteriorPrime R.A) ∈ P then a ⟨p, hp⟩ else 1 else 1) = (1 : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    by_cases hp : p ∉ R.A.Sf
    · rw [dif_pos hp, if_neg (fun hm => hw ⟨p, hp⟩ hm rfl)]
    · rw [dif_neg hp]

theorem fourier_exterior_finite (v : R.A.UnitQuotient)
    (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (a : ∀ p : ThetaBranch.ExteriorPrime R.A,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (g : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (hg : ∀ p : ThetaBranch.ExteriorPrime R.A, g (Sum.inr p.val) = 1) :
    fourier R Q.dq (T.theta v) (restrictedLift R g * restrictedLift R (exteriorFiniteTuple R P a)) =
      (∏ p ∈ P, exteriorSlotValue R D p.val (a p)) * fourier R Q.dq (T.theta v) (restrictedLift R g) := by
  induction P using Finset.induction_on with
  | empty =>
    have he : exteriorFiniteTuple R ∅ a = 1 := by
      apply RestrictedProduct.ext
      intro w
      cases w <;> simp [exteriorFiniteTuple]
    rw [he, map_one, mul_one, Finset.prod_empty, one_mul]
  | @insert p P hp ih =>
    have hc : Commute (KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (a p))
        (exteriorFiniteTuple R P a) := by
      apply Commute.symm
      change exteriorFiniteTuple R P a * _ = _ * exteriorFiniteTuple R P a
      apply RestrictedProduct.ext
      intro w
      change exteriorFiniteTuple R P a w * Pi.mulSingle (Sum.inr p.val) (a p) w =
        Pi.mulSingle (Sum.inr p.val) (a p) w * exteriorFiniteTuple R P a w
      by_cases hw : w = Sum.inr p.val
      · subst w
        rw [exteriorFiniteTuple_off R P a _ (by
          intro q hq he
          apply hp
          have he' : p = q := Subtype.ext (Sum.inr_injective he)
          exact he' ▸ hq)]
        simp
      · change _ = Pi.mulSingle (Sum.inr p.val) (a p) w * exteriorFiniteTuple R P a w
        simp [Pi.mulSingle_eq_of_ne hw]
    have ho : exteriorFiniteTuple R P a (Sum.inr p.val) = 1 :=
      exteriorFiniteTuple_off R P a _ (by
        intro q hq he
        exact hp ((Subtype.ext (Sum.inr_injective he) : p = q) ▸ hq))
    have hroot (t : p.val.adicCompletion F) : Commute
        (restrictedLift R g * restrictedLift R (exteriorFiniteTuple R P a))
        (finitePeriodLift R p.val (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) t)) := by
      rw [← map_mul]
      apply restrictedLift_commute_single
      rw [RestrictedProduct.mul_apply, hg, ho, one_mul]
    have htuple : exteriorFiniteTuple R (insert p P) a = exteriorFiniteTuple R P a *
        KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (a p) := by
      apply RestrictedProduct.ext
      intro w
      change exteriorFiniteTuple R (insert p P) a w = exteriorFiniteTuple R P a w * Pi.mulSingle (Sum.inr p.val) (a p) w
      cases w with
      | inl w => simp [exteriorFiniteTuple]
      | inr q =>
        by_cases hq : q = p.val
        · subst q
          rw [ho]
          simp only [Pi.mulSingle_eq_same, one_mul]
          change (if h : p.val ∉ R.A.Sf then if (⟨p.val, h⟩ : ThetaBranch.ExteriorPrime R.A) ∈ insert p P then a ⟨p.val, h⟩ else 1 else 1) = a p
          simp [p.property]
        · have hqp : (Sum.inr q : KPHilbert.Place F) ≠ Sum.inr p.val := Sum.inr_injective.ne hq
          rw [Pi.mulSingle_eq_of_ne hqp, mul_one]
          change (if h : q ∉ R.A.Sf then if (⟨q, h⟩ : ThetaBranch.ExteriorPrime R.A) ∈ insert p P then a ⟨q, h⟩ else 1 else 1) =
            ((if h : q ∉ R.A.Sf then if (⟨q, h⟩ : ThetaBranch.ExteriorPrime R.A) ∈ P then a ⟨q, h⟩ else 1 else 1) : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
          by_cases h : q ∉ R.A.Sf
          · rw [dif_pos h, dif_pos h]
            have hn : (⟨q, h⟩ : ThetaBranch.ExteriorPrime R.A) ≠ p := fun he => hq (congrArg Subtype.val he)
            simp only [Finset.mem_insert, hn, false_or]
          · rw [dif_neg h, dif_neg h]
    rw [htuple, map_mul, ← mul_assoc]
    change fourier R Q.dq (T.theta v) ((_ * _) * finitePeriodLift R p.val (a p)) = _
    rw [fourier_exterior_single R D v p.val p.property (a p) _ hroot, ih, Finset.prod_insert hp]
    rw [mul_assoc]

theorem exteriorFiniteTuple_at (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (a : ∀ p : ThetaBranch.ExteriorPrime R.A,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (p : ThetaBranch.ExteriorPrime R.A) :
    exteriorFiniteTuple R P a (Sum.inr p.val) = if p ∈ P then a p else 1 := by
  change (if hp : p.val ∉ R.A.Sf then if (⟨p.val, hp⟩ : ThetaBranch.ExteriorPrime R.A) ∈ P then a ⟨p.val, hp⟩ else 1 else 1) = (if p ∈ P then a p else 1)
  rw [dif_pos p.property]

theorem exteriorSlotValue_compact (p : ThetaBranch.ExteriorPrime R.A)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (ha : a ∈ DigitMasks.exteriorFactor R (Sum.inr p.val)) :
    exteriorSlotValue R D p.val a = 1 := by
  unfold exteriorSlotValue
  rw [(D.spherical_reference p.val p.property).2 a
    (DigitMasks.exteriorFactor_le_compact R _ ha)]
  apply D.reference_value
  rw [D.bad_exact]
  simp only [Sum.inr_ne_inl, false_and, exists_false, Sum.inr.injEq, false_or]
  rintro ⟨q, hq, hmem⟩
  subst q
  exact p.property hmem

theorem fourier_exterior_tuple (v : R.A.UnitQuotient)
    (a g : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (hg : ∀ p : ThetaBranch.ExteriorPrime R.A, g (Sum.inr p.val) = 1)
    (ha : ∀ w, (¬ ∃ p : ThetaBranch.ExteriorPrime R.A, w = Sum.inr p.val) → a w = 1)
    (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (hP : ∀ p : ThetaBranch.ExteriorPrime R.A, p ∉ P → a (Sum.inr p.val) ∈ DigitMasks.exteriorFactor R (Sum.inr p.val)) :
    Function.HasFiniteMulSupport (fun p : ThetaBranch.ExteriorPrime R.A => exteriorSlotValue R D p.val (a (Sum.inr p.val))) ∧
    fourier R Q.dq (T.theta v) (restrictedLift R g * restrictedLift R a) =
      (∏ᶠ p : ThetaBranch.ExteriorPrime R.A, exteriorSlotValue R D p.val (a (Sum.inr p.val))) *
        fourier R Q.dq (T.theta v) (restrictedLift R g) := by
  let b := exteriorFiniteTuple R P (fun p => a (Sum.inr p.val))
  let k := b⁻¹ * a
  have hk (w : KPHilbert.Place F) : k w ∈ DigitMasks.exteriorFactor R w := by
    change (b⁻¹ * a) w ∈ _
    rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply]
    by_cases hw : ∃ p : ThetaBranch.ExteriorPrime R.A, w = Sum.inr p.val
    · obtain ⟨p, rfl⟩ := hw
      change (exteriorFiniteTuple R P (fun p => a (Sum.inr p.val)) (Sum.inr p.val))⁻¹ * a (Sum.inr p.val) ∈ _
      rw [exteriorFiniteTuple_at]
      by_cases hp : p ∈ P
      · rw [if_pos hp, inv_mul_cancel]
        exact (DigitMasks.exteriorFactor R _).one_mem
      · rw [if_neg hp, inv_one, one_mul]
        exact hP p hp
    · rw [ha w hw]
      have hb : b w = 1 := exteriorFiniteTuple_off R P _ w (fun p _ he => hw ⟨p, he⟩)
      rw [hb, inv_one, one_mul]
      exact (DigitMasks.exteriorFactor R _).one_mem
  have hsupport : Function.mulSupport (fun p : ThetaBranch.ExteriorPrime R.A => exteriorSlotValue R D p.val (a (Sum.inr p.val))) ⊆ P := by
    intro p hp
    by_contra hn
    exact hp (exteriorSlotValue_compact R D p _ (hP p hn))
  have hs : Function.HasFiniteMulSupport (fun p : ThetaBranch.ExteriorPrime R.A => exteriorSlotValue R D p.val (a (Sum.inr p.val))) :=
    P.finite_toSet.subset hsupport
  refine ⟨hs, ?_⟩
  have he : b * k = a := mul_inv_cancel_left b a
  have hi (q : KPAdditiveQuotient F) := DigitMasks.theta_full_exterior R T v k hk
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * (restrictedLift R g * restrictedLift R b))
  have hfourier : fourier R Q.dq (T.theta v) (restrictedLift R g * restrictedLift R a) =
      fourier R Q.dq (T.theta v) (restrictedLift R g * restrictedLift R b) := by
    unfold MomentSources.fourier
    apply integral_congr_ae
    filter_upwards [] with q
    have h := hi q
    change T.theta v ((_ * (restrictedLift R g * restrictedLift R b)) * restrictedLift R k) = _ at h
    rw [mul_assoc, mul_assoc, ← map_mul, he] at h
    rw [h]
  rw [hfourier, fourier_exterior_finite R D v P _ g hg]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupport]

theorem exterior_tuple_finite_exceptional
    (a : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) :
    ∃ P : Finset (ThetaBranch.ExteriorPrime R.A), ∀ p ∉ P,
      a (Sum.inr p.val) ∈ DigitMasks.exteriorFactor R (Sum.inr p.val) := by
  have hf : {w : KPHilbert.Place F | a w ∉ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 w}.Finite := by
    have h := a.property
    rw [Filter.eventually_cofinite] at h
    exact h
  have he : Function.Injective (fun p : ThetaBranch.ExteriorPrime R.A => (Sum.inr p.val : KPHilbert.Place F)) := by
    intro p q h
    exact Subtype.ext (Sum.inr_injective h)
  have hp := hf.preimage he.injOn
  refine ⟨hp.toFinset, ?_⟩
  intro p hn
  have hmem : a (Sum.inr p.val) ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_setOf_eq, not_not] using hn
  simpa only [DigitMasks.exteriorFactor, dif_pos p.property,
    KPAdelicCoverRestrictedProduct.compact, KPAdelicCoverRestrictedProduct.finiteCompact,
    dif_neg (DigitMasks.exterior_not_bad R p.val p.property)] using hmem

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.AdelicPlaceDecomposition
section






noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_rationalUnit → eval_rationalUnit
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def restrictTuple (E : Set (KPHilbert.Place F)) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 →*
    KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 where
  toFun a := ⟨fun w => if w ∈ E then a w else 1, by
    filter_upwards [a.property] with w hw
    change (if w ∈ E then a w else 1) ∈ _
    split_ifs
    · exact hw
    · exact (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 w).one_mem⟩
  map_one' := by apply RestrictedProduct.ext; intro w; simp
  map_mul' a b := by
    apply RestrictedProduct.ext
    intro w
    change (if w ∈ E then a w * b w else 1) = (if w ∈ E then a w else 1) * (if w ∈ E then b w else 1)
    split_ifs <;> simp

def exteriorPlaces : Set (KPHilbert.Place F) := {w | ∃ p : ThetaBranch.ExteriorPrime R.A, w = Sum.inr p.val}
abbrev exteriorRestriction := restrictTuple R (exteriorPlaces R)
abbrev sRestriction := restrictTuple R (exteriorPlaces R)ᶜ

@[simp] theorem restrictTuple_eval (E : Set (KPHilbert.Place F))
    (a : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (w : KPHilbert.Place F) : restrictTuple R E a w = if w ∈ E then a w else 1 := rfl

@[simp] theorem exteriorPlaces_arch (w : InfinitePlace F) : Sum.inl w ∉ exteriorPlaces R := by
  rintro ⟨p, h⟩; cases h
@[simp] theorem exteriorPlaces_finite (p : KPFinitePlace F) : Sum.inr p ∈ exteriorPlaces R ↔ p ∉ R.A.Sf := by
  constructor
  · rintro ⟨q, h⟩
    have he : p = q.val := Sum.inr_injective h
    exact he.symm ▸ q.property
  · intro hp; exact ⟨⟨p, hp⟩, rfl⟩

theorem splitTuple (a : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) :
    a = sRestriction R a * exteriorRestriction R a := by
  apply RestrictedProduct.ext
  intro w
  rw [RestrictedProduct.mul_apply]
  simp only [sRestriction, exteriorRestriction, restrictTuple_eval]
  by_cases hw : w ∈ exteriorPlaces R <;> simp [hw]

def reverseTuple (x : Fˣ) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :=
  KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom x) *
    (KPRationalAdelicSplitting.WTuple F R.A.zeta12 R.A.primitive_zeta12 *
      KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y) *
      KPRationalAdelicSplitting.NTuple F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d))

theorem reverseTuple_exterior (x : Fˣ) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaBranch.ExteriorPrime R.A) :
    reverseTuple R x y m d (Sum.inr p.val) =
      KPRationalAdelicSplitting.ACoordinates F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
          (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) (Sum.inr p.val) *
        KPRationalAdelicSplitting.WCoordinates F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
        KPRationalAdelicSplitting.NCoordinates F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d) (Sum.inr p.val) := by
  unfold reverseTuple
  simp only [RestrictedProduct.mul_apply]
  rw [sDiagonal_exterior R y p.val p.property, mul_one]
  rw [← mul_assoc]
  congr 2
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) _ =
    KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) _
  have hr := eval_rationalUnit F (Sum.inr p.val) x
  have hl := eval_localIdele F (Sum.inr p.val) (Sum.inr p.val)
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
  simp only [Pi.mulSingle_eq_same] at hl
  exact congrArg (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) (hr.trans hl.symm)

theorem reverseTuple_period {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x : Fˣ) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    Function.HasFiniteMulSupport (ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d) ∧
    fourier R C.sources.dq (C.realization.theta v) (restrictedLift R (reverseTuple R x y m d)) =
      (∏ᶠ p : ThetaBranch.ExteriorPrime R.A, ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d p) *
      fourier R C.sources.dq (C.realization.theta v)
        (restrictedLift R (sRestriction R (reverseTuple R x y m d))) := by
  let b := reverseTuple R x y m d
  let a := exteriorRestriction R b
  let g := sRestriction R b
  obtain ⟨P, hP⟩ := exterior_tuple_finite_exceptional R a
  have h := fourier_exterior_tuple R C.factorization v a g
    (by intro p; simp [g, sRestriction, p.property])
    (by intro w hw; exact if_neg hw) P hP
  have he (p : ThetaBranch.ExteriorPrime R.A) : exteriorSlotValue R C.factorization p.val (a (Sum.inr p.val)) =
      ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d p := by
    have ha : a (Sum.inr p.val) = b (Sum.inr p.val) := by simp [a, p.property]
    rw [ha]
    change exteriorSlotValue R C.factorization p.val (reverseTuple R x y m d (Sum.inr p.val)) = _
    rw [reverseTuple_exterior]
    rfl
  simp_rw [he] at h
  refine ⟨h.1, ?_⟩
  have hb := congrArg (restrictedLift R) (splitTuple R b)
  rw [map_mul] at hb
  rw [hb]
  exact h.2

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.SPlaceWeylRestriction
section






noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_rationalUnit → eval_rationalUnit
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

abbrev sDiagonalTuple (y : R.A.G) :=
  KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y)

theorem sRestriction_diagonal (y : R.A.G) :
    sRestriction R (sDiagonalTuple R y) = sDiagonalTuple R y := by
  apply RestrictedProduct.ext
  intro w
  simp only [sRestriction, restrictTuple_eval, Set.mem_compl_iff]
  by_cases hw : w ∈ exteriorPlaces R
  · rw [if_neg (not_not.mpr hw)]
    obtain ⟨p, rfl⟩ := hw
    exact (sDiagonal_exterior R y p.val p.property).symm
  · rw [if_pos hw]

theorem sRestriction_rational (x : Fˣ) :
    sRestriction R (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom x)) = sDiagonalTuple R (R.A.diagonal x) := by
  apply RestrictedProduct.ext
  intro w
  cases w with
  | inl w =>
    simp only [sRestriction, restrictTuple_eval, Set.mem_compl_iff, exteriorPlaces_arch, if_true]
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _ =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _
    have hr := eval_rationalUnit F (Sum.inl w) x
    have hs := DigitMasks.localIdele_arch R (R.A.diagonal x) w
    exact congrArg (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)) (hr.trans hs.symm)
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · simp only [sRestriction, restrictTuple_eval, Set.mem_compl_iff, exteriorPlaces_finite, not_not, hp, if_true]
      change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) _ =
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) _
      have hr := eval_rationalUnit F (Sum.inr p) x
      have hs := DigitMasks.localIdele_finite R (R.A.diagonal x) p hp
      exact congrArg (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) (hr.trans hs.symm)
    · simp only [sRestriction, restrictTuple_eval, Set.mem_compl_iff, exteriorPlaces_finite, not_not, hp, if_false]
      exact (sDiagonal_exterior R (R.A.diagonal x) p hp).symm

theorem sRestriction_weyl :
    sRestriction R (KPRationalAdelicSplitting.WTuple F R.A.zeta12 R.A.primitive_zeta12) = sWeylTuple R := by
  apply RestrictedProduct.ext
  intro w
  cases w with
  | inl w => simp [sRestriction, sWeylTuple]
  | inr p => simp [sRestriction, sWeylTuple]

theorem sRestriction_digit (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    sRestriction R (KPRationalAdelicSplitting.NTuple F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d)) = 1 := by
  apply RestrictedProduct.ext
  intro w
  cases w with
  | inl w =>
    simp only [sRestriction, restrictTuple_eval, Set.mem_compl_iff, exteriorPlaces_arch, if_true]
    change KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _ = 1
    rw [DigitMasks.digitParameter_arch, KPStandardLocalRootLifts.N_zero]
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · simp only [sRestriction, restrictTuple_eval, Set.mem_compl_iff, exteriorPlaces_finite, not_not, hp, if_true]
      change KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) _ = 1
      rw [DigitMasks.digitParameter_S R m d p hp, KPStandardLocalRootLifts.N_zero]
    · simp [sRestriction, hp]

theorem sReverseTuple_eq (x : Fˣ) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    sRestriction R (reverseTuple R x y m d) =
      sDiagonalTuple R (R.A.diagonal x) * sWeylTuple R * sDiagonalTuple R y := by
  simp only [reverseTuple, map_mul, sRestriction_rational, sRestriction_weyl,
    sRestriction_diagonal, sRestriction_digit, mul_one, mul_assoc]

theorem tuples_commute_of_disjoint
    (a b : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (h : ∀ w, a w = 1 ∨ b w = 1) : Commute a b := by
  change a * b = b * a
  apply RestrictedProduct.ext
  intro w
  rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply]
  rcases h w with h | h <;> simp [h]

theorem exteriorWeyl_commute_diagonal (y : R.A.G) :
    Commute (exteriorWeylTuple R) (sDiagonalTuple R y) := by
  apply tuples_commute_of_disjoint
  intro w
  cases w with
  | inl w => left; simp [exteriorWeylTuple, sWeylTuple]
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · left; simp [exteriorWeylTuple, sWeylTuple, hp]
    · right; exact sDiagonal_exterior R y p hp

theorem sReverseTuple_period {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (x : Fˣ) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    fourier R Q.dq (T.theta v) (restrictedLift R (sRestriction R (reverseTuple R x y m d))) =
      fourier R Q.dq (T.theta v)
        (diagonal R (R.A.diagonal x) * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R y) := by
  rw [sReverseTuple_eq, map_mul, map_mul]
  have hW : KPRationalAdelicSplitting.WTuple F R.A.zeta12 R.A.primitive_zeta12 =
      sWeylTuple R * exteriorWeylTuple R := by simp [exteriorWeylTuple]
  have hc := (exteriorWeyl_commute_diagonal R y).map (restrictedLift R)
  have he : diagonal R (R.A.diagonal x) * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R y =
      (restrictedLift R (sDiagonalTuple R (R.A.diagonal x)) * restrictedLift R (sWeylTuple R) *
        restrictedLift R (sDiagonalTuple R y)) * restrictedLift R (exteriorWeylTuple R) := by
    change restrictedLift R (sDiagonalTuple R (R.A.diagonal x)) *
      restrictedLift R (KPRationalAdelicSplitting.WTuple F R.A.zeta12 R.A.primitive_zeta12) *
      restrictedLift R (sDiagonalTuple R y) = _
    rw [hW, map_mul, mul_assoc, mul_assoc, hc.eq, ← mul_assoc, ← mul_assoc]
  rw [he]
  symm
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with q
  rw [← mul_assoc]
  have h := DigitMasks.theta_full_exterior R T v (exteriorWeylTuple R) (exteriorWeylTuple_mem R)
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
      (restrictedLift R (sDiagonalTuple R (R.A.diagonal x)) * restrictedLift R (sWeylTuple R) * restrictedLift R (sDiagonalTuple R y)))
  exact congrArg (fun z : ℂ => z * star (adelicTraceQuotientCharacter F q : ℂ)) h

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.DiagonalFourierPhases
section






noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField
open _root_.DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw renaming centralSingle → centralSingle
open _root_.DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw renaming centralProduct_single → centralProduct_single
open _root_.DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw renaming centralTupleMap_single → centralTupleMap_single
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem restrictedLift_centralTuple (e : KPAdelicCoverRestrictedProduct.CentralTuples F) :
    restrictedLift R (KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 e) =
      KPAdelicCoverRestrictedProduct.pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.centralProduct F e) := by
  let s := centralSingle F (KPAdelicCoverRestrictedProduct.distinguishedPlace F)
    (KPAdelicCoverRestrictedProduct.centralProduct F e)
  have he : KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 s) =
      KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 e) := by
    apply div_eq_one.mp
    rw [← map_div, ← map_div]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨s / e, ?_, rfl⟩
    change KPAdelicCoverRestrictedProduct.centralProduct F (s / e) = 1
    rw [map_div]
    change KPAdelicCoverRestrictedProduct.centralProduct F
      (centralSingle F _ (KPAdelicCoverRestrictedProduct.centralProduct F e)) / _ = 1
    change KPAdelicCoverCertificatesRaw.centralProduct F
      (centralSingle F _ (KPAdelicCoverRestrictedProduct.centralProduct F e)) / _ = 1
    rw [centralProduct_single]
    exact div_self' _
  have hs : KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 s =
      KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.distinguishedPlace F)
        (KPLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.distinguishedPlace F) (KPAdelicCoverRestrictedProduct.centralProduct F e)) :=
    centralTupleMap_single F R.A.zeta12 R.A.primitive_zeta12 _ _
  rw [hs] at he
  exact (congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12) he).symm

def sDiagonalDefect (x y : R.A.G) : KPAdelicCoverRestrictedProduct.CentralTuples F :=
  ∏ p : R.A.Sf, centralSingle F (Sum.inr p.val)
    (KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (x.2 p) (y.2 p) ^ 2)

theorem sDiagonalDefect_finite (x y : R.A.G) (p : KPFinitePlace F) (hp : p ∈ R.A.Sf) :
    sDiagonalDefect R x y (Sum.inr p) =
      KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (x.2 ⟨p,hp⟩) (y.2 ⟨p,hp⟩) ^ 2 := by
  unfold sDiagonalDefect
  change (RestrictedProduct.evalMonoidHom _ (Sum.inr p)) _ = _
  rw [map_prod]
  simp only [RestrictedProduct.evalMonoidHom_apply]
  rw [Finset.prod_eq_single (⟨p,hp⟩ : R.A.Sf)]
  · exact RestrictedProduct.mulSingle_eq_same _ _ _
  · intro q _ hq
    apply RestrictedProduct.mulSingle_eq_of_ne
    exact fun he => hq (Subtype.ext (Sum.inr_injective he.symm))
  · simp

theorem sDiagonalDefect_off (x y : R.A.G) (w : KPHilbert.Place F)
    (hw : ∀ p : R.A.Sf, w ≠ Sum.inr p.val) : sDiagonalDefect R x y w = 1 := by
  unfold sDiagonalDefect
  change (RestrictedProduct.evalMonoidHom _ w) _ = 1
  rw [map_prod]
  simp only [RestrictedProduct.evalMonoidHom_apply]
  apply Finset.prod_eq_one
  intro p _
  exact RestrictedProduct.mulSingle_eq_of_ne _ _ (hw p)

theorem sDiagonalTuple_mul (x y : R.A.G) :
    sDiagonalTuple R x * sDiagonalTuple R y =
      KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 (sDiagonalDefect R x y) *
        sDiagonalTuple R (x * y) := by
  apply RestrictedProduct.ext
  intro w
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
      (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F w).toMonoidHom (localIdele R x)) *
    KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
      (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F w).toMonoidHom (localIdele R y)) =
    KPLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12 w (sDiagonalDefect R x y w) *
    KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
      (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F w).toMonoidHom (localIdele R (x * y)))
  rw [IdeleInsertion.localIdele_mul, map_mul, KPStandardLocalRootLifts.A_mul]
  congr 2
  cases w with
  | inl w =>
    rw [sDiagonalDefect_off R x y _ (by intro p h; cases h)]
    simp [KPHilbert.B3, KPHilbert.B6_infinite]
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · rw [sDiagonalDefect_finite R x y p hp]
      have hx := DigitMasks.localIdele_finite R x p hp
      have hy := DigitMasks.localIdele_finite R y p hp
      change Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p)).toMonoidHom (localIdele R x) = _ at hx
      change Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p)).toMonoidHom (localIdele R y) = _ at hy
      rw [hx, hy]
    · rw [sDiagonalDefect_off R x y _ (by
        intro q he
        exact hp ((Sum.inr_injective he : p = q.val).symm ▸ q.property)),
        DigitMasks.localIdele_exterior R x p hp, DigitMasks.localIdele_exterior R y p hp]
      have he := (KPHilbert.B6_laws F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)).2.2.2.2.1 (1 : (p.adicCompletion F)ˣ) 1
      simp only [one_pow] at he
      simp only [KPHilbert.B3, he.1, map_one, one_pow]

theorem sDiagonalDefect_scalar {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N) (x y : R.A.G) :
    (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.centralProduct F (sDiagonalDefect R x y)) : ℂ) =
      (R.σ ((R.A.H_S x y : Fˣ) : F) ^ 2)⁻¹ := by
  have hp : KPAdelicCoverRestrictedProduct.centralProduct F (sDiagonalDefect R x y) =
      ∏ p : R.A.Sf, KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (x.2 p) (y.2 p) ^ 2 := by
    unfold sDiagonalDefect
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p _
    change KPAdelicCoverCertificatesRaw.centralProduct F (centralSingle F _ _) = _
    exact centralProduct_single F _ _
  rw [hp, map_prod, Units.coe_prod]
  change (∏ p : R.A.Sf, KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (x.2 p) (y.2 p)) = _
  rw [KPSourceConvention.prod_sourceC_arithmetic]
  have heq_aux : ∀ (a s : F) (ha : IsPrimitiveRoot a 12) (hs : IsPrimitiveRoot s 12),
      a = s → KPLocalCover.coefficientEmbedding F a ha = KPLocalCover.coefficientEmbedding F s hs := by
    intro a s ha hs h
    subst a
    rfl
  rw [heq_aux R.A.zeta12 S.zeta12 R.A.primitive_zeta12 S.primitive_zeta12 R.sameRoot,
    ← C.aligned (R.A.H_S x y)]
  simp [zpow_neg, zpow_ofNat]

theorem fourier_left_central {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (e : rootsOfUnity 3 F) (g : Group R) :
    fourier R Q.dq (T.theta v)
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 e * g) =
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 e : ℂ) * fourier R Q.dq (T.theta v) g := by
  have hc (a : Group R) : Commute a
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 e) := by
    exact ((Subgroup.mem_center_iff.mp (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F R.A.zeta12 R.A.primitive_zeta12 ⟨e,rfl⟩)) a)
  unfold MomentSources.fourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  rw [← mul_assoc, (hc _).eq, mul_assoc]
  have h := (T.automorphic v).2.2 e
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)
  change T.theta v (_ * _) = _ at h
  rw [h, mul_assoc]
  rfl

theorem fourier_diagonal_mul {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x y : R.A.G) (g : Group R) :
    fourier R C.sources.dq (C.realization.theta v) (diagonal R x * diagonal R y * g) =
      (R.σ ((R.A.H_S x y : Fˣ) : F) ^ 2)⁻¹ *
        fourier R C.sources.dq (C.realization.theta v) (diagonal R (x * y) * g) := by
  have he := congrArg (restrictedLift R) (sDiagonalTuple_mul R x y)
  simp only [map_mul, restrictedLift_centralTuple] at he
  change diagonal R x * diagonal R y =
    KPAdelicCoverRestrictedProduct.pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.centralProduct F (sDiagonalDefect R x y)) * diagonal R (x * y) at he
  rw [he, mul_assoc, fourier_left_central, sDiagonalDefect_scalar R C]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.WeylPeriodExtraction
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

 theorem localIdele_one : localIdele R (1 : R.A.G) = 1 := by
  simp [MomentSources.localIdele, KPRationalAdelicSplitting.localIdele]

 theorem localIdele_inv (y : R.A.G) : localIdele R y⁻¹ = (localIdele R y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← IdeleInsertion.localIdele_mul, inv_mul_cancel, localIdele_one]

 theorem globalWeyl_diagonal (y : R.A.G) :
    KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R y =
      diagonal R y⁻¹ * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 := by
  unfold MomentSources.diagonal
  rw [localIdele_inv, KPRationalAdelicSplitting.quotient_weyl_diagonal]

theorem reverse_s_period {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x : Fˣ) (y : R.A.G) :
    fourier R C.sources.dq (C.realization.theta v)
      (diagonal R (R.A.diagonal x) * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R y) =
    (R.σ ((R.probe.correction.H
      (QuotientGroup.mk' R.A.sixthPowers (R.A.diagonal x))
      (QuotientGroup.mk' R.A.sixthPowers y⁻¹) : Fˣ) : F) ^ 2)⁻¹ *
      fourier R C.sources.dq (C.realization.theta v)
        (diagonal R (R.A.diagonal x / y) * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12) := by
  rw [mul_assoc, globalWeyl_diagonal, ← mul_assoc, fourier_diagonal_mul]
  rw [correction_pairing_eq, R.A.H_S6_on_representatives]
  rfl

theorem reverse_digit_extracted {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x : Fˣ) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    fourier R C.sources.dq (C.realization.theta v) (restrictedLift R (reverseTuple R x y m d)) =
      (∏ᶠ p : ThetaBranch.ExteriorPrime R.A, ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d p) *
      (R.σ ((R.probe.correction.H
        (QuotientGroup.mk' R.A.sixthPowers (R.A.diagonal x))
        (QuotientGroup.mk' R.A.sixthPowers y⁻¹) : Fˣ) : F) ^ 2)⁻¹ *
      fourier R C.sources.dq (C.realization.theta v)
        (diagonal R (R.A.diagonal x / y) * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12) := by
  rw [(reverseTuple_period R C v x y m d).2, sReverseTuple_period, reverse_s_period, mul_assoc]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.GammaInvariantCoefficients
section







noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open ThetaExpansion.SignedExpansion
open scoped Classical NumberField
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_rationalUnit → eval_rationalUnit
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

private theorem value_right_fixed {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ) (r : V) (a b k : G)
    (h : a = b * k) (hk : ρ k r = r) : ell (ρ a r) = ell (ρ b r) := by
  rw [h, map_mul, Module.End.mul_apply, hk]

 theorem exteriorDigitFactor_eq_slot {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaBranch.ExteriorPrime R.A) :
    exteriorDigitFactor R C m x d p = exteriorSlotValue R C.factorization p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) *
       KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
         (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val) (digitParameter R m d))) := by
  unfold exteriorDigitFactor exteriorSlotValue
  congr 3
  congr 1
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) _ * _ * _ = _
  have h := eval_localIdele F (Sum.inr p.val) (Sum.inr p.val)
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
  simp only [Pi.mulSingle_eq_same] at h
  change Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val)).toMonoidHom
    (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) = _ at h
  exact congrArg (fun z => KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z *
    KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
    KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val) (digitParameter R m d))) h

 theorem exteriorDigitFactor_reindex {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (m : ThetaReflectionData.Row R.A) (x : Fˣ) (u : R.A.U)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaBranch.ExteriorPrime R.A) :
    exteriorDigitFactor R C m (u.val ^ 6 * x) (DigitMasks.digitReindex R m u d) p =
      exteriorDigitFactor R C m x d p := by
  rw [exteriorDigitFactor_eq_slot, exteriorDigitFactor_eq_slot]
  let v : KPHilbert.Place F := Sum.inr p.val
  let a := Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x
  let b := Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom u.val
  let n := KPAdelicCoverRestrictedProduct.adeleEval F v (digitParameter R m d)
  let n' := KPAdelicCoverRestrictedProduct.adeleEval F v (digitParameter R m (DigitMasks.digitReindex R m u d))
  let k := DigitMasks.digitRightTuple R m u (1 : R.A.G) d v
  let P := KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 v
  let A := fun z => KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 v z
  let W := KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 v
  let N := fun z => KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 v z
  have hk : P k = (N n')⁻¹ * A (b ^ 6) * N n := by
    change P (DigitMasks.digitRightTuple R m u 1 d (Sum.inr p.val)) = _
    unfold DigitMasks.digitRightTuple
    rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
      RestrictedProduct.mul_apply, RestrictedProduct.mul_apply]
    unfold DigitMasks.diagonalTuple
    rw [sDiagonal_exterior R _ p.val p.property, sDiagonal_exterior R _ p.val p.property]
    simp only [one_mul, map_mul, map_inv]
    congr 2
    change P (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v _) = _
    have he := eval_rationalUnit F v (u.val ^ 6)
    change Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val)).toMonoidHom
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u.val ^ 6)) = _ at he
    have he' := congrArg (fun z => P (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v z)) he
    exact he'.trans (congrArg A (map_pow _ u.val 6))
  have hA (z : (p.val.adicCompletion F)ˣ) : A (b ^ 6 * z) = A (b ^ 6) * A z := by
    change KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 v _ = _
    unfold KPPGLLocalCover.A
    rw [DigitMasks.local_A_pow_six_mul, map_mul]
    rfl
  have hcomm : A (b ^ 6) * A a = A a * A (b ^ 6) := by
    rw [← hA]
    change A _ = A a * A (b ^ 6)
    rw [mul_comm (b ^ 6) a, KPPGLLocalCover.A_mul]
    have hh := ((KPHilbert.B3_laws F R.A.zeta12 R.A.primitive_zeta12 v).2.2.2.2.1 a (b ^ 2)).2
    rw [← pow_mul] at hh
    norm_num only at hh
    rw [hh, one_pow, map_one, one_mul]
  have hW : A (b ^ 6) * W = W * A ((b ^ 6)⁻¹) := by
    have h := KPCorrectedBruhatLifts.quotient_weyl_diagonal F R.A.zeta12 R.A.primitive_zeta12 v (b ^ 6)⁻¹
    simpa only [inv_inv] using h.symm
  have hInv : A ((b ^ 6)⁻¹) = (A (b ^ 6))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hA, mul_inv_cancel]
    exact congrArg P (KPStandardLocalRootLifts.A_one F R.A.zeta12 R.A.primitive_zeta12 v)
  have he : A (b ^ 6 * a) * W * N n' = (A a * W * N n) * P k⁻¹ := by
    rw [hA, hcomm, mul_assoc (A a) (A (b ^ 6)) W, hW, hInv, map_inv, hk]
    generalize A a = aa, W = ww, A (b ^ 6) = bb, N n = nn, N n' = mm
    group
  let ρ := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    p.val (C.factorization.finiteData p.val).inducing (C.factorization.finiteData p.val).inducing.polarization
    (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer
  have hfix : ρ (P k⁻¹) (C.factorization.references v) = C.factorization.references v :=
    (C.factorization.spherical_reference p.val p.property).2 _
      (DigitMasks.exteriorFactor_le_compact R v ((DigitMasks.exteriorFactor R v).inv_mem
        (DigitMasks.digitRightTuple_exterior R m u 1 d p.val p.property)))
  have hv := value_right_fixed ρ (C.factorization.ell v) (C.factorization.references v)
    (A (b ^ 6 * a) * W * N n') (A a * W * N n) (P k⁻¹) he hfix
  have hl : P (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom (u.val ^ 6 * x)) *
      KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 v *
      KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 v n') = A (b ^ 6 * a) * W * N n' := by
    rw [map_mul, map_mul, map_mul, map_pow]
    rfl
  have hr : P (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v a *
      KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 v *
      KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 v n) = A a * W * N n := by
    rw [map_mul, map_mul]
    rfl
  exact (congrArg (fun g => C.factorization.ell v (ρ g (C.factorization.references v))) hl).trans
    (hv.trans (congrArg (fun g => C.factorization.ell v (ρ g (C.factorization.references v))) hr).symm)

 theorem exteriorDigitCoefficient_sixth {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (m : ThetaReflectionData.Row R.A) (x : Fˣ) (u : R.A.U) :
    exteriorDigitCoefficient R C m (u.val ^ 6 * x) = exteriorDigitCoefficient R C m x := by
  unfold exteriorDigitCoefficient
  rw [← (DigitMasks.digitReindex R m u).sum_comp]
  simp_rw [DigitMasks.digitWeight_reindex, exteriorDigitFactor_reindex]

 theorem exteriorDigitCoefficient_gamma {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (m : ThetaReflectionData.Row R.A) (x : Fˣ) (γ : ThetaReflectionData.rationalGamma R.A) :
    exteriorDigitCoefficient R C m (γ.val * x) = exteriorDigitCoefficient R C m x := by
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp γ.property
  rw [← he]
  exact exteriorDigitCoefficient_sixth R C m x ⟨u, hu⟩

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ReverseOrbitEvaluation
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem orbitSheet_reverse_extraction {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (γ : ThetaReflectionData.rationalGamma R.A)
    (l : PositiveAxis) (y : Sheet R.A l) :
    orbitSheet R C v m false (ξ, γ) l y =
      exteriorDigitCoefficient R C m (Quotient.out ξ) *
        reverseSheetWord R C.realization C.packet v (Quotient.out ξ) γ y.val := by
  rw [orbitSheet_reverse_period_word]
  have hword (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
      KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (Quotient.out ξ * γ.val)) *
        (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R y.val *
          KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d)) =
      restrictedLift R (reverseTuple R (γ.val * Quotient.out ξ) y.val m d) := by
    rw [mul_comm (Quotient.out ξ) γ.val]
    rfl
  simp_rw [hword, reverse_digit_extracted]
  simp only [← mul_assoc, ← Finset.sum_mul]
  change (_ * _ * exteriorDigitCoefficient R C m (γ.val * Quotient.out ξ)) * _ * _ = _
  rw [exteriorDigitCoefficient_gamma]
  unfold reverseSheetWord
  ring

theorem reverse_orbit_evaluation_clean {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun ξ => ‖actualReflectedTerm R C v m Z ξ‖) ∧
    HasSum (actualReflectedTerm R C v m Z)
      (∑' i : OrbitIndex R, orbitTerm R C v m false Z hZ i) := by
  apply reverse_orbit_evaluation_of_pointwise_extraction R C hx v m Z hZ
  intro ξ γ l
  filter_upwards [] with y
  exact orbitSheet_reverse_extraction R C v m ξ γ l y

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ReverseOrbitIntegration
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem reverse_orbit_evaluation {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun ξ => ‖actualReflectedTerm R C v m Z ξ‖) ∧
    HasSum (actualReflectedTerm R C v m Z)
      (∑' i : OrbitIndex R, orbitTerm R C v m false Z hZ i) := by
  exact DedekindZetaZeroFree.OrbitExpansion.reverse_orbit_evaluation_clean R C hx v m Z hZ

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ReflectedFrequencyExpansion
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open BranchCoordinateSeries
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def numericalReflectedTerm {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (Z : ℝ)
    (ξ : ThetaReflectionData.Frequency R.A) : ℂ :=
  ThetaBranch.exteriorFrequencyCoefficient R.A R.probe.allowed R.σ (Characters.psi R) m D ξ *
    (sourceFrequencyCharacter R (Characters.psi R) (Characters.L R) (Characters.compatible R) v ξ)⁻¹ *
      C.realization.H C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
        (Z * ThetaReflectionData.frequencyNorm R.A ξ)

theorem numerical_frequency_dictionary {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun ξ => ‖numericalReflectedTerm R C v m D Z ξ‖) ∧
    (∑' ξ, numericalReflectedTerm R C v m D Z ξ) =
      RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps R.σ
        (Characters.psi R) (Characters.L R v) (C.realization.H C.packet v) D.h D.d Z := by
  have hrec : ThetaPhaseSeparation.SquarefreeGeneratorReciprocity R.A R.probe.allowed R.σ :=
    PrincipalMellinSource.squarefree_source_generator_reciprocity R
  have hs := separated_summand_norm_summable R.A R.probe.allowed R.probe.unitReps R.σ
    (Characters.psi R) (Characters.primitive R) (Characters.L R v) (Characters.norm_one R v)
    (C.realization.H C.packet) (finite_profiles_of_same_residue R C.profiles) v D.h D.d Z hZ
  have hb := branchCoordinateSummand_norm_summable_of_separated R.A R.probe.allowed
    R.probe.unitReps R.σ (Characters.psi R) (Characters.primitive R)
    (Characters.L R v) (Characters.norm_one R v) hrec (C.realization.H C.packet v) m D Z hs
  obtain ⟨hf, hfreq⟩ := branchCoordinateSeries_eq_frequencySeries R
    (Characters.psi R) (Characters.L R) (Characters.primitive R) (Characters.compatible R)
    (C.realization.H C.packet v) v m D Z hb
  have hsep := (branch_coordinate_series_eq_expansion R.A R.probe.allowed R.probe.unitReps R.σ
    (Characters.psi R) (Characters.primitive R) (Characters.L R v) (Characters.norm_one R v)
    hrec (C.realization.H C.packet v) m D Z hb)
  exact ⟨hf, hfreq.symm.trans hsep⟩

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SignedIdentityFromEvaluations
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion.SignedUnfoldingSub7
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem dyadic_row_factorization (u : R.A.Rˣ) (h d : R.A.Exterior)
    (hh : Powerful h.val) (hd : Squarefree d.val) (hcop : h.val ⊔ d.val = ⊤) :
    ∃ D : ThetaBranch.RowFactorization R.A R.probe.allowed
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d), D.h = h ∧ D.d = d := by
  let m := ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d
  let I := ExteriorIdealEuler.mul h d
  have hm : R.A.Generates I m.val := by
    constructor
    · exact m.property
    · change Ideal.span {((u : R.A.R) * R.probe.coefficients.generator h *
        R.probe.coefficients.generator d)} = _
      rw [← Ideal.span_singleton_mul_span_singleton]
      have hu : Ideal.span {((u : R.A.R) * R.probe.coefficients.generator h)} =
          Ideal.span {R.probe.coefficients.generator h} :=
        Ideal.span_singleton_eq_span_singleton.mpr
          (associated_unit_mul_left _ _ (Units.isUnit u))
      rw [hu, (R.probe.coefficients.generates h).2, (R.probe.coefficients.generates d).2]
      exact (Ideal.map_mul _ _ _).symm
  have hI : ActualRowTransfer.rowIdeal R.A m = I := by
    apply R.A.exteriorIdealEquiv.injective
    apply Subtype.ext
    rw [R.A.exteriorIdealEquiv_apply, R.A.exteriorIdealEquiv_apply]
    exact (ActualRowTransfer.span_rowIdeal R.A m).symm.trans hm.2
  obtain ⟨eps, heps⟩ := ActualRowTransfer.exists_unit_mul_generator R.A R.probe.coefficients m
  rw [hI] at heps
  let epsilon : R.A.U := R.A.unitEquiv.symm eps
  have hrow : ThetaReflectionData.rowUnit R.A m = epsilon.val * R.probe.allowed.generator I := by
    apply Units.ext
    change (m.val : F) = (epsilon.val : F) * (R.probe.allowed.generator I : F)
    rw [R.probe.sameGenerator]
    have hv : (epsilon.val : F) = ((eps : R.A.R) : F) := by
      simp [epsilon, SArithmeticData.unitEquiv, Set.unitEquivUnitsInteger]
    rw [hv, heps]
    exact map_mul (algebraMap R.A.R F) _ _
  exact ⟨⟨I, h, d, hh, hd, hcop, rfl, hm, epsilon, hrow⟩, rfl, rfl⟩

theorem forward_of_evaluation {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (u : R.A.Rˣ) (h d : R.A.Exterior)
    (Z : ℝ) (hZ : 0 < Z)
    (he : HasSum (orbitTerm R C (rowClass R u)
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z hZ)
      (ThetaReflectionData.forwardB R.A R.probe.coefficients
        (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z)) :
    ThetaReflectionData.forwardB R.A R.probe.coefficients
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z =
      smoothedTheta R C.transport C.sources C.realization C.packet (rowClass R u)
        (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z -
      mainTerm R C.transport C.sources C.realization C.packet (rowClass R u)
        (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z := by
  exact he.unique (hx (rowClass R u) _ true Z hZ).2.2.2.1

theorem reflected_term_eq_of_coefficient {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (Z : ℝ)
    (hc : ∀ x : Fˣ, exteriorDigitCoefficient R C m x =
      ThetaBranch.exteriorCoefficient R.A R.probe.allowed R.σ (Characters.psi R) m D x)
    (ξ : ThetaReflectionData.Frequency R.A) :
    actualReflectedTerm R C v m Z ξ = numericalReflectedTerm R C v m D Z ξ := by
  have hmk : (QuotientGroup.mk (Quotient.out ξ) : ThetaReflectionData.Frequency R.A) = ξ :=
    Quotient.out_eq ξ
  have hchar : ThetaExpansion.BranchCoordinateSeries.sourceFrequencyCharacter R (Characters.psi R)
      (Characters.L R) (Characters.compatible R) v ξ = Characters.L R v (Quotient.out ξ) := by
    exact (congrArg (ThetaExpansion.BranchCoordinateSeries.sourceFrequencyCharacter R (Characters.psi R)
      (Characters.L R) (Characters.compatible R) v) hmk).symm
  have hext : ThetaBranch.exteriorCoefficient R.A R.probe.allowed R.σ (Characters.psi R)
      m D (Quotient.out ξ) =
      ThetaBranch.exteriorFrequencyCoefficient R.A R.probe.allowed R.σ (Characters.psi R) m D ξ := by
    conv_rhs => rw [← hmk]
    rfl
  simp only [actualReflectedTerm, numericalReflectedTerm, hc, hext, hchar]

theorem reverse_of_evaluation {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (Z : ℝ) (hZ : 0 < Z)
    (hc : ∀ x : Fˣ, exteriorDigitCoefficient R C m x =
      ThetaBranch.exteriorCoefficient R.A R.probe.allowed R.σ (Characters.psi R) m D x)
    (he : HasSum (actualReflectedTerm R C v m Z)
      (∑' i : OrbitIndex R, orbitTerm R C v m false Z hZ i)) :
    RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps R.σ
      (Characters.psi R) (Characters.L R v) (C.realization.H C.packet v) D.h D.d Z =
      smoothedTheta R C.transport C.sources C.realization C.packet v m false Z -
        mainTerm R C.transport C.sources C.realization C.packet v m false Z := by
  calc
    _ = ∑' ξ, numericalReflectedTerm R C v m D Z ξ :=
      (numerical_frequency_dictionary R C v m D Z hZ).2.symm
    _ = ∑' ξ, actualReflectedTerm R C v m Z ξ :=
      tsum_congr (fun ξ => (reflected_term_eq_of_coefficient R C v m D Z hc ξ).symm)
    _ = ∑' i : OrbitIndex R, orbitTerm R C v m false Z hZ i := he.tsum_eq
    _ = _ := (hx v m false Z hZ).2.2.2.1.tsum_eq

def signedUnfolding_of_analytic_evaluations {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C)
    (hf : ∀ (u : R.A.Rˣ) (h d : R.A.Exterior),
      Powerful h.val → Squarefree d.val → h.val ⊔ d.val = ⊤ →
      ∀ (Z : ℝ) (hZ : 0 < Z),
      HasSum (orbitTerm R C (rowClass R u)
        (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z hZ)
        (ThetaReflectionData.forwardB R.A R.probe.coefficients
          (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z))
    (hc : ∀ (m : ThetaReflectionData.Row R.A)
      (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (x : Fˣ),
      exteriorDigitCoefficient R C m x =
        ThetaBranch.exteriorCoefficient R.A R.probe.allowed R.σ (Characters.psi R) m D x)
    (hr : ∀ (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
      (Z : ℝ) (hZ : 0 < Z), HasSum (actualReflectedTerm R C v m Z)
        (∑' i : OrbitIndex R, orbitTerm R C v m false Z hZ i)) :
    SignedUnfolding R C.transport C.sources C.realization C.packet := by
  let Ur := (PrincipalMellinGrowth.exists_sixth_unit_representatives R.A).choose
  have hUr := (PrincipalMellinGrowth.exists_sixth_unit_representatives R.A).choose_spec
  refine {
    Ur := Ur
    units := hUr
    row_class := rowClass R
    forward_smoothing_integrable := ?_
    reverse_smoothing_integrable := ?_
    forward_unfolding := ?_
    reverse_unfolding := ?_
  }
  · intro u hu h d hh hd hcop Z hZ
    exact (hx (rowClass R u) _ true Z hZ).2.2.2.2
  · intro u hu h d hh hd hcop Z hZ
    exact (hx (rowClass R u) _ false Z hZ).2.2.2.2
  · intro u hu h d hh hd hcop Z hZ
    exact forward_of_evaluation R C hx u h d Z hZ (hf u h d hh hd hcop Z hZ)
  · intro u hu h d hh hd hcop Z hZ
    obtain ⟨D, hDh, hDd⟩ := dyadic_row_factorization R u h d hh hd hcop
    have he := reverse_of_evaluation R C hx (rowClass R u)
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) D Z hZ
      (hc _ D) (hr _ _ Z hZ)
    simpa only [hDh, hDd] using he

end DedekindZetaZeroFree.OrbitExpansion.SignedUnfoldingSub7

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RationalOrbitFrequencies
section









noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def rationalCharacter (_R : PrincipalMellin.ActualRecipe S η) (a : Fˣ) (q : KPAdditiveQuotient F) : Circle :=
  adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * Quotient.out q)

lemma rationalCharacter_eq (a : Fˣ) (q : KPAdditiveQuotient F) :
    rationalCharacter R a q =
      KPAdelicQuotient.rationalTraceQuotientCharacter F (a : F) q := by
  have h := KPAdelicQuotient.rationalTraceQuotientCharacter_mk F (a : F) (Quotient.out q)
  have hq : KPAdelicQuotient.quotientMap F (Quotient.out q) = q := Quotient.out_eq q
  rw [hq] at h
  exact h.symm

theorem rationalCharacter_continuous (a : Fˣ) : Continuous (rationalCharacter R a) := by
  have he : rationalCharacter R a = KPAdelicQuotient.rationalTraceQuotientCharacter F (a : F) :=
    funext (rationalCharacter_eq R a)
  rw [he]
  exact KPAdelicQuotient.continuous_rationalTraceQuotientCharacter F (a : F)

def rationalIntegrand {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) (q : KPAdditiveQuotient F) : ℂ :=
  T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (Quotient.out q) * g) * star (rationalCharacter R a q : ℂ)

def rationalValue {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) : ℂ :=
  ∫ q, rationalIntegrand R T v a g q ∂Q.dq

theorem rationalIntegrand_joint_continuous {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (a : Fˣ) :
    Continuous (fun p : KPAdditiveQuotient F × Group R =>
      rationalIntegrand R T v a p.2 p.1) := by
  exact (SheetRescaling.theta_quotient_joint_continuous T v).mul
    (((continuous_subtype_val.comp (rationalCharacter_continuous R a)).star).comp continuous_fst)

theorem rationalIntegrand_integrable {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) :
    Integrable (rationalIntegrand R T v a g) Q.dq := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  have hc := (rationalIntegrand_joint_continuous R T v a).comp
    (continuous_id.prodMk (continuous_const (y := g)))
  simpa [Function.comp_def] using
    hc.continuousOn.integrableOn_compact' (μ := Q.dq) isCompact_univ MeasurableSet.univ

theorem rationalValue_continuous {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (a : Fˣ) :
    Continuous (rationalValue R T v a) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
  · exact ((rationalIntegrand_joint_continuous R T v a).comp continuous_swap).continuousOn
  · intro p x hp hx
    exact False.elim (hx (Set.mem_univ x))

theorem frequencyIntegrand_integrable {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient)
    (ξ : ThetaReflectionData.Frequency R.A) (g : Group R) :
    Integrable (frequencyIntegrand R Q T v ξ g) Q.dq :=
  rationalIntegrand_integrable R T v (Quotient.out ξ) g

theorem orbitFrequencyIntegrand_integrable {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (g : Group R) : Integrable (orbitFrequencyIntegrand R Q T v i g) Q.dq :=
  rationalIntegrand_integrable R T v ((Quotient.out i.1) * i.2.val) g

theorem frequencyValue_continuous {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient)
    (ξ : ThetaReflectionData.Frequency R.A) :
    Continuous (frequencyValue R Q T v ξ) :=
  rationalValue_continuous R T v (Quotient.out ξ)

theorem orbitFrequencyValue_continuous {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A) :
    Continuous (orbitFrequencyValue R Q T v i) :=
  rationalValue_continuous R T v ((Quotient.out i.1) * i.2.val)

end DedekindZetaZeroFree.OrbitFrequencies

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.FiniteDetection
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources WildCurrentReindex
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem exists_detected_stage (D : TensorDetected R N) (T : Finset (KPFinitePlace F)) :
    ∃s : RestrictedTensorSimple.Level D.bad, places T ⊆ s.val ∧
      ∃x : ∀p:s.val,actualLocal R D.finiteData p,
      coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0 := by
  obtain ⟨v,hv⟩ := D.detected
  obtain ⟨s,x,hs,hx⟩ := D.selected_frozen_stage v
  have hd : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0 := by
    change fourier R D.sources.dq
      (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x))) 1 ≠ 0
    rw [←hx,D.selected_eq]
    exact hv
  let t : RestrictedTensorSimple.Level D.bad := ⟨s.val ∪ places T,s.property.trans Finset.subset_union_left⟩
  refine ⟨t,Finset.subset_union_right,extendTuple D.toTensorActions s t x,?_⟩
  rw [stage_extend D.toTensorActions s t Finset.subset_union_left x]
  exact hd

end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteRankOneTensorLines
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

open KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod WildCurrentGlobalMap
open WildFiniteExteriorAssembly KPAdelicCoverRestrictedProduct
local notation "D" => (DC).tensorDetected.toTensorActions

theorem canonicalFinite_all_rank (q : KPFinitePlace F) :
    Module.rank ℂ ((D).toTensorHC.sliceLine (Sum.inr q))≤1 := by
  by_cases hq : (3:𝓞 F)∈q.asIdeal
  · have hfin : {p:KPFinitePlace F | (3:𝓞 F)∈p.asIdeal}.Finite := by
      have h3 : (3:𝓞 F)≠0 := by norm_num
      simpa only [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using
        (Ideal.finite_factors (I:=Ideal.span {(3:𝓞 F)}) (by
          intro h
          apply h3
          exact Ideal.span_singleton_eq_bot.mp h))
    let T := hfin.toFinset
    have hqT : q∈T := by simpa [T] using hq
    obtain ⟨s,hT,x,hdet⟩ := exists_detected_stage (DC).tensorDetected T
    have ht : ∀p:KPFinitePlace F,Sum.inr p∉places T → WildCurrentTameExterior.tameSlot (Sum.inr p) := by
      intro p hp
      change (3:𝓞 F)∉p.asIdeal
      intro he
      apply hp
      simp [places,T,he]
    exact canonicalFinite_slice_rank R P C μ hμ  hR N hC u hspherical hx T s hT x hdet ht ⟨q,hqT⟩
  · exact TensorActions.finite_slice_rank_le_one_of_three_not_mem (D) q hq

def canonicalTensorFiniteLines : TensorFiniteLines R N where
  toTensorSpherical := (DC).tensorDetected.spherical
  finite_rank := canonicalFinite_all_rank R P C μ hμ  hR N hC u hspherical hx

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.LocalLines
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

open KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod WildCurrentGlobalMap
open WildFiniteExteriorAssembly KPAdelicCoverRestrictedProduct
local notation "D" => (DC).tensorDetected.toTensorActions

def canonicalTensorLocalLines : TensorLocalLines R N where
  toTensorFiniteLines := canonicalTensorFiniteLines R P C μ hμ  hR N hC u hspherical hx
  complex_rank := canonicalCovariantNative_complex_rank R P C μ hμ  hR N hC u hspherical hx

theorem canonicalTensorLocalLines_trace (w:InfinitePlace F) :
    (canonicalTensorLocalLines R P C μ hμ  hR N hC u hspherical hx).toTensorHC.sliceLine (Sum.inl w) ≤ ComplexLines.traceLine :=
  canonicalCovariantNative_slice_le R P C μ hμ  hR N hC u hspherical hx w
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Sources.LocalLineExistence
section









noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem current_local_lines_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) : Nonempty (TensorLocalLines R N) := by
  obtain ⟨P,C,hP,hC⟩ := EisensteinReferenceSections.FrozenFibers.exists_model_fibers R.A R.classKilled
  obtain ⟨u,hu⟩ := exists_initial_plus_fourier_ne_zero_normalized R P C N hC
  let μ := fun q : KPFinitePlace F => Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  letI : ∀ q, (μ q).IsAddHaarMeasure := fun q => inferInstance
  exact ⟨canonicalTensorLocalLines R P C μ
    (fun _ => Measure.addHaarMeasure_self)  hR N hC u
    (coreFlatInsertion_initial_exterior_spherical R P C hC (PiTensorProduct.tprod ℂ u)) hu⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RankOne.ComplexSliceSpans
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem tensorLocalLines_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (TensorFiniteLines R N)) :
    Nonempty (TensorLocalLines R N) := by
  exact FourierContinuation.LiteralSource.current_local_lines_nonempty  R hR N
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RankOne.FiniteSliceSpans
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem tensorFiniteLines_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (TensorSpherical R N)) :
    Nonempty (TensorFiniteLines R N) := by
  obtain ⟨D⟩ := FourierContinuation.LiteralSource.current_local_lines_nonempty  R hR N
  exact ⟨D.toTensorFiniteLines⟩
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RepeatedProbeFamily
section






noncomputable section
namespace DedekindZetaZeroFree.FourierContinuation.DetectedDictionary
open MomentSources NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def probeSources (D : PeriodSource R N) : AdmissibleFlatSources R :=
  { D.sources with
    flat := fun _ => D.sources.flat D.probe
    common_level := fun _ => D.sources.common_level D.probe
    ordinary := fun _ => D.sources.ordinary D.probe
    exterior_spherical := fun _ => D.sources.exterior_spherical D.probe }

def probeRealization (D : PeriodSource R N) : Realization R (probeSources D) :=
  { D.realization with
    E := fun _ => D.realization.E D.probe
    meromorphic := fun _ => D.realization.meromorphic D.probe
    chamber := fun _ => D.realization.chamber D.probe
    cleared := fun _ => D.realization.cleared D.probe
    clears := fun _ => D.realization.clears D.probe
    smooth := fun _ => D.realization.smooth D.probe
    common_cleared_level := fun _ => D.realization.common_cleared_level D.probe
    analytic := fun _ => D.realization.analytic D.probe
    coefficients := fun _ => D.realization.coefficients D.probe
    coefficients_smooth := fun _ => D.realization.coefficients_smooth D.probe
    compact_smooth_taylor := fun _ => D.realization.compact_smooth_taylor D.probe
    automorphic := fun _ => D.realization.automorphic D.probe }

def repeatedProbe (D : PeriodSource R N) : PeriodSource R N :=
  { D with
    sources := probeSources D
    realization := probeRealization D }

@[simp] theorem repeatedProbe_theta (D : PeriodSource R N) (v : R.A.UnitQuotient) :
    (repeatedProbe D).realization.theta v = D.realization.theta D.probe := rfl

end DedekindZetaZeroFree.FourierContinuation.DetectedDictionary

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.QuotientRealizations.RankOneProbeMap
section








noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.DetectedDictionary
open MomentSources TensorActionSource NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def probeSourceStage (D : PeriodSource R N) (M : ∀ q, LocalImageData R q)
    (bad : Finset (KPHilbert.Place F)) (s : RestrictedTensorSimple.Level bad) :
    RestrictedTensorSimple.Stage (plusLocal R M) s.val →ₗ[ℂ]
      SharedSource.flatScalarStage (repeatedProbe D).sources :=
  (FourierContinuation.stageFunctional (plusLocal R M) (sourceReferenceForm R M) s.val).smulRight
    ⟨(D.sources.flat D.probe).val 0, Submodule.subset_span ⟨D.probe, rfl⟩⟩

theorem probeSourceStage_insertion (D : PeriodSource R N) (M : ∀ q, LocalImageData R q)
    (bad : Finset (KPHilbert.Place F))
    (s t : RestrictedTensorSimple.Level bad) (hst : s ≤ t) (x) :
    probeSourceStage D M bad t
        (RestrictedTensorSimple.transition (plusLocal R M) (referenceSource R M) bad s t hst x) =
      probeSourceStage D M bad s x := by
  have h := LinearMap.congr_fun (FourierContinuation.stageFunctional_insert (plusLocal R M)
    (referenceSource R M) bad (sourceReferenceForm R M)
    (fun p _ => sourceReferenceForm_reference R M p) s t hst) x
  simp only [probeSourceStage, LinearMap.smulRight_apply]
  exact congrArg (fun c : ℂ => c •
    (⟨(D.sources.flat D.probe).val 0, Submodule.subset_span ⟨D.probe, rfl⟩⟩ :
      SharedSource.flatScalarStage (repeatedProbe D).sources)) h

theorem probeSourceStage_kernel (D : PeriodSource R N) (M : ∀ q, LocalImageData R q)
    (bad : Finset (KPHilbert.Place F)) (s : RestrictedTensorSimple.Level bad)
    (x : ∀ p : s.val, plusLocal R M p) (p : s.val)
    (hp : sourceQuotient R M p (x p) = 0) :
    probeSourceStage D M bad s (PiTensorProduct.tprod ℂ x) = 0 := by
  have hz : sourceReferenceForm R M p (x p) = 0 := sourceReferenceForm_kernel R M p _ hp
  simp only [probeSourceStage, LinearMap.smulRight_apply, FourierContinuation.stageFunctional_pure]
  have hprod : (∏ j : s.val, sourceReferenceForm R M j (x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ p) hz
  rw [hprod, zero_smul]

theorem probeSourceStage_reference (D : PeriodSource R N) (M : ∀ q, LocalImageData R q)
    (bad : Finset (KPHilbert.Place F)) (v : R.A.UnitQuotient) :
    probeSourceStage D M bad ⟨bad, le_rfl⟩
      (PiTensorProduct.tprod ℂ (fun p : bad => referenceSource R M p)) =
        (⟨((repeatedProbe D).sources.flat v).val 0,
          Submodule.subset_span ⟨v, rfl⟩⟩ : SharedSource.flatScalarStage (repeatedProbe D).sources) := by
  simp only [probeSourceStage, LinearMap.smulRight_apply, FourierContinuation.stageFunctional_pure,
    sourceReferenceForm_reference, Finset.prod_const_one, one_smul]
  rfl

theorem dictionary_for_named_probe (D : PeriodSource R N) :
    ∃ B : Dictionary R N, B.toPeriodSource = repeatedProbe D ∧
      B.coreMap (B.selected B.probe) ≠ 0 := by
  let M := TensorSeedSource.localData R
  let bad := TensorSeedSource.bad R
  exact dictionary_of_realized_source_stages
    (repeatedProbe D) M (referenceSource R M) bad (TensorSeedSource.bad_exact R)
    (TensorSeedSource.scalarSlot R) (probeSourceStage D M bad)
    (probeSourceStage_insertion D M bad)
    (by
      intro s x p hp
      rw [probeSourceStage_kernel D M bad s x p hp, map_zero]
      rfl)
    (fun _ p => referenceSource R M p)
    (probeSourceStage_reference D M bad)

theorem detected_dictionary_exists (prior : Nonempty (PeriodSource R N)) :
    ∃ B : Dictionary R N, B.coreMap (B.selected B.probe) ≠ 0 := by
  obtain ⟨D⟩ := prior
  obtain ⟨B, _, hB⟩ := dictionary_for_named_probe D
  exact ⟨B, hB⟩

end DedekindZetaZeroFree.FourierContinuation.DetectedDictionary

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NonzeroTensor.LocalRealization
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation.NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detected_dictionary_exists
    (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
    (prior : Nonempty (PeriodSource R N)) :
    ∃ D : Dictionary R N, D.coreMap (D.selected D.probe) ≠ 0 := by
  exact FourierContinuation.DetectedDictionary.detected_dictionary_exists prior

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorRealization.NonzeroTraceDetection
section











noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem tensorDetected_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (TensorActions R N)) :
    Nonempty (TensorDetected R N) := by
  obtain ⟨P⟩ := prior
  obtain ⟨D₁, _, _⟩ := detected_period_source_exists  R hR N ⟨P.toJointRealizedFlatSources⟩
  obtain ⟨D₂, _⟩ := detected_dictionary_exists  R N ⟨D₁⟩
  obtain ⟨D₃, _⟩ := detected_faithful_dictionary_exists  R N ⟨D₂⟩
  obtain ⟨D₄, _⟩ := detected_hc_generated_dictionary_exists  R N ⟨D₃⟩
  obtain ⟨D₅, _⟩ := detected_finite_covariant_dictionary_exists  R N ⟨D₄⟩
  obtain ⟨D₆, _⟩ := detected_complex_covariant_dictionary_exists  R N ⟨D₅⟩
  exact ⟨D₆.tensorDetected R N⟩
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NonzeroTensorProductDetection
section












namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

end DedekindZetaZeroFree.ThetaExpansion

section

namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detected_period_factorization
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (JointRealizedFlatSources R N)) :
    Nonempty (JointHaarFactorizedSources R N) := by
  have h1 := tensorSeed_nonempty  R hR N prior
  have h2 := tensorHC_nonempty  R hR N h1
  have h3 := tensorActions_nonempty  R hR N h2
  have h4 := tensorDetected_nonempty  R hR N h3
  have h5 := tensorSpherical_nonempty  R hR N h4
  have h6 := tensorFiniteLines_nonempty  R hR N h5
  obtain ⟨D⟩ := tensorLocalLines_nonempty  R hR N h6
  exact ⟨FourierContinuation.jointHaarFactorizedSources_of_factorization D.toJointRealizedFlatSources D.factorization⟩
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorCoefficients
section









noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField ValuativeRel
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem exterior_whittaker_value_generator_pow (R : PrincipalMellin.ActualRecipe S η)
    (hR : RootAligned R) {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N)
    (hW : ExteriorWhittakerEquivariance R C) (p : ThetaBranch.ExteriorPrime R.A) (e : ℤ) :
    exteriorWhittakerValue R C p (exteriorCompletionGenerator R p ^ e) =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p) e := by
  by_cases he : e < 0
  · rw [exterior_whittaker_value_eq_zero_of_neg R C hW p e he]
    simp [sexticSphericalCoefficient, he]
  · have he0 : 0 ≤ e := le_of_not_gt he
    simpa only [Int.toNat_of_nonneg he0] using
      exterior_whittaker_value_generator_pow_nat R hR C hW p e.toNat

theorem exterior_whittaker_value_generator_pow_mul_unit (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (hW : ExteriorWhittakerEquivariance R C)
    (p : ThetaBranch.ExteriorPrime R.A) (e : ℤ)
    (u : (p.val.adicCompletion F)ˣ) (t : 𝓞 F)
    (ht : ‖(u : p.val.adicCompletion F) - algebraMap (𝓞 F) (p.val.adicCompletion F) t‖ < 1)
    (hu : valuation (p.val.adicCompletion F) (u : p.val.adicCompletion F) = 1) :
    exteriorWhittakerValue R C p (exteriorCompletionGenerator R p ^ e * u) =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p) e *
        ThetaBranch.residueCharacter R.A R.σ p (Ideal.Quotient.mk p.val.asIdeal t) ^ (2 * e) := by
  rw [exterior_whittaker_value_unit_covariance R hR C p e u t ht hu,
    exterior_whittaker_value_generator_pow R hR C hW p e]

theorem exterior_rational_value_eq_spherical_factor (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (hW : ExteriorWhittakerEquivariance R C)
    (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) :
    C.factorization.exteriorValue R p x =
      ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p x := by
  obtain ⟨u, t, he, ht, hu, hr⟩ := exterior_rational_completion_decomposition R p x
  change exteriorWhittakerValue R C p (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) = _
  rw [he, exterior_whittaker_value_generator_pow_mul_unit R hR C hW p _ u t ht hu, hr]
  rfl

theorem exterior_coefficients
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R) (N : TraceHaarTransport R)
    (prior : Nonempty (JointHaarFactorizedSources R N)) : Nonempty (JointExteriorCoefficientSources R N) := by
  obtain ⟨C⟩ := prior
  have hW := exterior_whittaker_equivariance R C
  refine ⟨{ C with exterior := {
    rational_exact := exterior_rational_value_eq_spherical_factor R hR C hW
    crt_product := ?_
    local_exact := ?_ } }⟩
  · intro c n P hc hn
    dsimp only
    calc
      (∏ p ∈ P, C.factorization.exteriorValue R p
        (∏ q ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A q) ^
          (idealPrimeExponent q.val.asIdeal c.val.val + 3 * idealPrimeExponent q.val.asIdeal n.val))) =
        (∏ p ∈ P, ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p
          (∏ q ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A q) ^
            (idealPrimeExponent q.val.asIdeal c.val.val + 3 * idealPrimeExponent q.val.asIdeal n.val))) :=
        Finset.prod_congr rfl (fun p _ => exterior_rational_value_eq_spherical_factor R hR C hW p _)
      _ = _ := exterior_spherical_factors_crt R c n P hc hn
  · intro p e u t ht hu
    exact exterior_whittaker_value_generator_pow_mul_unit R hR C hW p e u t ht hu

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ResidualSourceRealization
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources NumberField ValuativeRel ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
def currentStage08 (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) : JointExteriorCoefficientSources R N := by
  have hW := exterior_whittaker_equivariance R C
  refine { C with exterior := {
    rational_exact := exterior_rational_value_eq_spherical_factor R hR C hW
    crt_product := ?_
    local_exact := ?_ } }
  · intro c n P hc hn
    dsimp only
    calc
      (∏ p ∈ P, C.factorization.exteriorValue R p
        (∏ q ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A q) ^
          (idealPrimeExponent q.val.asIdeal c.val.val + 3 * idealPrimeExponent q.val.asIdeal n.val))) =
        (∏ p ∈ P, ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p
          (∏ q ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A q) ^
            (idealPrimeExponent q.val.asIdeal c.val.val + 3 * idealPrimeExponent q.val.asIdeal n.val))) :=
        Finset.prod_congr rfl (fun p _ => exterior_rational_value_eq_spherical_factor R hR C hW p _)
      _ = _ := exterior_spherical_factors_crt R c n P hc hn
  · intro p e u t ht hu
    exact exterior_whittaker_value_generator_pow_mul_unit R hR C hW p e u t ht hu

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.RationalFrequencyDilation
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem rationalValue_eq_fourier {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) :
    rationalValue R T v a g = fourier R Q.dq (T.theta v)
      (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) * g) := by
  let D := KPAdditiveRationalDilation.quotientDilation F a
  let A := KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
    (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
  let f : KPAdditiveQuotient F → ℂ := fun q => T.theta v
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * (A * g)) *
      star (adelicTraceQuotientCharacter F q : ℂ)
  letI := Q.quotientHaar
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  have hmp := KPAdditiveRationalDilation.quotientDilation_measurePreserving F a Q.dq
  obtain ⟨e, he⟩ := KPAdditiveRationalDilation.quotientDilation_is_additive_homeomorphism F a
  have hme : MeasurableEmbedding D := by
    have hef : (e : _ → _) = D := funext he
    rw [← hef]
    exact e.toHomeomorph.measurableEmbedding
  have htransform (q : KPAdditiveQuotient F) : f (D q) = rationalIntegrand R T v a g q := by
    let x := Quotient.out q
    have hq : (QuotientAddGroup.mk x : KPAdditiveQuotient F) = q := Quotient.out_eq q
    have hd : D q = QuotientAddGroup.mk (algebraMap F (KPAdeles F) (a : F) * x) := by
      rw [← hq]; rfl
    change T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (D q)) * (A * g)) *
        star (adelicTraceQuotientCharacter F (D q) : ℂ) = _
    rw [hd]
    have hmk := CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_mk T v 0
      (Metric.mem_ball_self T.radius_pos) (algebraMap F (KPAdeles F) (a : F) * x) (A * g)
    change T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (QuotientAddGroup.mk (algebraMap F (KPAdeles F) (a : F) * x))) * (A * g)) = _ at hmk
    rw [hmk]
    have hchar : adelicTraceQuotientCharacter F
        (QuotientAddGroup.mk (algebraMap F (KPAdeles F) (a : F) * x)) =
        adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * x) :=
      adelicTraceQuotientCharacter_mk F _
    rw [hchar]
    congr 1
    rw [← mul_assoc]
    have hc := KPRationalAdelicSplitting.quotient_upper_diagonal F R.A.zeta12 R.A.primitive_zeta12
      (algebraMap F (KPAdeles F) (a : F) * x)
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
    change KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (algebraMap F (KPAdeles F) (a : F) * x) * A = A *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          ((algebraMap F (KPAdeles F) (a : F) * x) * algebraMap F (KPAdeles F) (a⁻¹ : Fˣ)) at hc
    have hx : (algebraMap F (KPAdeles F) (a : F) * x) *
        algebraMap F (KPAdeles F) (a⁻¹ : Fˣ) = x := by
      rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
    rw [hx] at hc
    rw [hc, mul_assoc]
    change T.theta v (A * (KPGlobalTorusFunctionData.N F R.A.zeta12
      R.A.primitive_zeta12 x * g)) = _
    exact DigitMasks.theta_rational_diagonal R T v a _

  have hi := rationalIntegrand_integrable R T v a g
  have hiD : Integrable (fun q => f (D q)) Q.dq := by
    simpa only [htransform] using hi
  have _hif : Integrable f Q.dq := (hmp.integrable_comp_emb hme).mp hiD
  have h := hmp.integral_comp hme f
  change (∫ q, f (D q) ∂Q.dq) = _ at h
  simpa only [htransform, rationalValue, MomentSources.fourier, f, A] using h

theorem orbitFrequencyValue_eq_fourier {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A) (g : Group R) :
    orbitFrequencyValue R Q T v i g = fourier R Q.dq (T.theta v)
      (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom ((Quotient.out i.1) * i.2.val)) * g) :=
  rationalValue_eq_fourier R T v ((Quotient.out i.1) * i.2.val) g

end DedekindZetaZeroFree.OrbitFrequencies

end

end
