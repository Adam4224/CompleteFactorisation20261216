-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0597
public import DZ436.P0362
public import DZ436.P0599
public import DZ436.P0265
public import DZ436.P0549
public import DZ436.P0600
public import DZ436.P0583
public import DZ436.P0395
public import DZ436.P0567
public import DZ436.P0558
public import DZ436.P0526
public import DZ436.P0484
public import DZ436.P0543
public import DZ436.P0518
public import DZ436.P0507
public import DZ436.P0551
public import DZ436.P0586
public import DZ436.P0386
public import DZ436.P0407
public import DZ436.P0523

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cuspidality.DifferentialWords
section






noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAllWordCusp
open KPMsGreenFlux KPMsGreenFlux.IntrinsicAveraging KPSmoothActualFlowData
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
theorem constantTerm_word_zero
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (hf : ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (hz : constantTerm A dn j (IntrinsicAveraging.pullback f) = 0)
    (word : List (B F)) :
    constantTerm A dn j (IntrinsicAveraging.pullback (wordDerivative F ζ hζ word f)) = 0 := by
  induction word with
  | nil => exact hz
  | cons b word ih =>
    rw [← ResidualIntrinsicJets.rightDerivative_constantTerm_word A dn j f hf word b.1 b.2, ih]
    funext g
    simp [rightDerivative]

theorem constantTerm_eq_upper (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (g : Cover F ζ hζ) :
    constantTerm A dn j (IntrinsicAveraging.pullback f) g =
      ∫ q, IntrinsicAveraging.pullback f
        (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) *
          ((cuspRepresentative A j)⁻¹ * g)) ∂dn := by
  apply integral_congr_ae
  filter_upwards [] with q
  have hmem : cuspRepresentative A j ∈
      KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := ⟨_, rfl⟩
  simpa only [mul_assoc] using IntrinsicAveraging.pullback_rational f
    ⟨cuspRepresentative A j, hmem⟩
    (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) *
      ((cuspRepresentative A j)⁻¹ * g))

theorem upper_actualRightWord_zero
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (hz : ∀ g, ∫ q, IntrinsicAveraging.pullback f
      (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) * g) ∂dn = 0)
    (word : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (g : Cover F ζ hζ) :
    ∫ q, KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ word
      (IntrinsicAveraging.pullback f)
      (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) * g) ∂dn = 0 := by
  have hz' : constantTerm A dn j (IntrinsicAveraging.pullback f) = 0 := by
    funext g
    rw [constantTerm_eq_upper A dn j f g]
    exact hz _
  let ww := word.map (KPMsClearedTruncationL2.NativeWordBridge.wordIndexEquiv F)
  have hh := congrFun (constantTerm_word_zero A dn j f hf hz' ww)
    (cuspRepresentative A j * g)
  rw [constantTerm_eq_upper A dn j] at hh
  have he : KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ word
      (IntrinsicAveraging.pullback f) = IntrinsicAveraging.pullback
        (wordDerivative F ζ hζ ww f) := by
    funext x
    exact KPMsClearedTruncationL2.NativeWordBridge.actualRightWord_eq_wordDerivative
      F ζ hζ word f x
  rw [he]

  simpa only [inv_mul_cancel_left, Pi.zero_apply, IntrinsicAveraging.pullback, ww,
    KPMsClearedTruncationL2.NativeWordBridge.actualRightWord_eq_wordDerivative] using hh

include A in
theorem upper_word_zero
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (f : ResidualWeakEnergy.smoothAllWordL2 R)
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (hz : ∀ g, ∫ q, f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) * g)) ∂dn = 0)
    (v : List (B F)) (g : Cover F ζ hζ) :
    ∫ q, wordDerivative F ζ hζ v f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) * g)) ∂dn = 0 := by
  let i : Fin A.componentCount := ⟨0, A.positive_componentCount⟩
  let j : Cusps A := ⟨i, ⟨0, (A.cuspAtlas i).positive_cuspCount⟩⟩
  let W := v.map (KPMsClearedTruncationL2.NativeWordBridge.wordIndexEquiv F).symm
  have hW : W.map (KPMsClearedTruncationL2.NativeWordBridge.wordIndexEquiv F) = v := by
    simp [W]
  have hh := upper_actualRightWord_zero A dn j f.val
    (fun w => (f.property w).1) hz W g
  have hp (a : Cover F ζ hζ) :
      KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ W
        (IntrinsicAveraging.pullback f.val) a =
      wordDerivative F ζ hζ v f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a) := by
    change KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ W
      (fun aa => f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ aa)) a = _
    rw [KPMsClearedTruncationL2.NativeWordBridge.actualRightWord_eq_wordDerivative, hW]
  have he : (∫ q, wordDerivative F ζ hζ v f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) * g)) ∂dn) =
      ∫ q, KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ W
        (IntrinsicAveraging.pullback f.val)
        (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) * g) ∂dn := by
    apply integral_congr_ae
    filter_upwards [] with q
    exact (hp _).symm
  exact he.trans hh

end DedekindZetaZeroFree.FourierContinuation.ResidualAllWordCusp

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.DifferentialWordInterchange
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualUpperWordInterchange
open KPMsGreenFlux KPMsGreenFlux.IntrinsicAveraging KPSmoothActualFlowData
open KPContActualSphericalRightFieldIdentification KPMsClearedTruncationL2.NativeWordBridge
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
set_option backward.isDefEq.respectTransparency false

theorem actualRight_eq (b : Fin (groupDimension F)) (f : Cover F ζ hζ → ℂ) :
    actualRight F ζ hζ b f = rightDerivative F ζ hζ
      (wordIndexEquiv F b).1 (wordIndexEquiv F b).2 f := by
  funext g
  unfold actualRight rightDerivative
  simp only [matrixExp_eq_flow]
  rfl

theorem constantTerm_word
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : ∀w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (w : List (Fin (groupDimension F))) :
    actualRightWord F ζ hζ w (constantTerm A dn j (IntrinsicAveraging.pullback f)) =
      constantTerm A dn j (IntrinsicAveraging.pullback (wordDerivative F ζ hζ (w.map (wordIndexEquiv F)) f)) := by
  induction w with
  | nil => rfl
  | cons b w hw =>
    rw [actualRightWord,hw,actualRight_eq]
    exact ResidualIntrinsicJets.rightDerivative_constantTerm_word A dn j f hf _ _ _

theorem word_left (w : List (Fin (groupDimension F)))
    (f : Cover F ζ hζ → ℂ) (a : Cover F ζ hζ) :
    actualRightWord F ζ hζ w (fun g => f (a*g)) =
      fun g => actualRightWord F ζ hζ w f (a*g) := by
  induction w with
  | nil => rfl
  | cons b w hw =>
    funext g
    simp only [actualRightWord,actualRight,hw]
    congr 1
    funext t
    simp only [mul_assoc]

def upper (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  ∫q, IntrinsicAveraging.pullback f (KPGlobalTorusFunctionData.N F ζ hζ
    (KPCompactFourier.representative F q)*g) ∂dn

theorem upper_word
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : ∀w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (w : List (Fin (groupDimension F))) :
    actualRightWord F ζ hζ w (upper dn f) =
      upper dn (wordDerivative F ζ hζ (w.map (wordIndexEquiv F)) f) := by
  have he (h : KPSmoothActualFlowData.X F ζ hζ → ℂ) : upper dn h =
      fun g => constantTerm A dn j (IntrinsicAveraging.pullback h) (cuspRepresentative A j*g) := by
    funext g
    rw [ResidualAllWordCusp.constantTerm_eq_upper]
    simp only [inv_mul_cancel_left,upper]
  rw [he f,word_left,constantTerm_word A dn j f hf]
  exact (he _).symm
end DedekindZetaZeroFree.FourierContinuation.ResidualUpperWordInterchange

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Residual.MatrixDifferentialWords
section







noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPContActualSphericalRightFieldIdentification KPMsClearedTruncationL2.NativeWordBridge
open KPSmoothActualFlowData
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
def matrixLetter (b : Fin (groupDimension F)) : MatrixLetter (InfinitePlace F) :=
  ((wordIndexEquiv F b).1,KPSmoothActualFlowData.basisMatrix (wordIndexEquiv F b).2)

theorem finite_section_commute (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (a : InfinitePlace F → ComplexGL2) :
    Commute (archimedeanInsertion F ζ hζ (fun w => Matrix.ProjGenLinGroup.mk (a w))) c.val := by
  obtain ⟨r,hr,he⟩ := c.property
  rw [←he,←sectionTuple_insertion]
  have hc : Commute (sectionTuple F ζ hζ a) r := by
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      have hw : r (.inl w)=1 := (Subgroup.mem_iInf.mp hr) w
      change _ * r (.inl w) = r (.inl w) * _
      rw [hw,mul_one,one_mul]
    | inr q => change 1*r (.inr q)=r (.inr q)*1; simp
  exact hc.map ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ))

theorem flow_matrix_update (b : B F) (t : ℝ) :
    flow F b t = fun w => Matrix.ProjGenLinGroup.mk
      (Function.update (fun _ => (1 : ComplexGL2)) b.1
        (matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)) w) := by
  funext v
  by_cases hv : v=b.1
  · subst v
    simp only [flow,exponential,Function.update_self]
    congr 2
    rcases b with ⟨v,j⟩
    fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [sl2Matrix,KPSmoothActualFlowData.basisMatrix,Matrix.smul_apply,smul_eq_mul,mul_comm]
  · rw [Function.update_of_ne hv]
    change Matrix.ProjGenLinGroup.mk (matrixExponential _) = Matrix.ProjGenLinGroup.mk 1
    congr 1
    have he : sl2Matrix (fun j => if (v,j)=b then t else 0)=0 := by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [sl2Matrix,Prod.ext_iff,hv]
    rw [he]
    apply Units.ext
    exact NormedSpace.exp_zero
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Residual.FiniteSliceRightDerivatives
section






noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge KPSmoothActualFlowData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
def finiteSlicePoint (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (a : InfinitePlace F → ComplexGL2) : G F ζ hζ :=
  archimedeanInsertion F ζ hζ (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val

theorem finiteSlicePoint_flow (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (a : InfinitePlace F → ComplexGL2) (b : B F) (t : ℝ) :
    finiteSlicePoint F ζ hζ c a * archimedeanInsertion F ζ hζ (flow F b t) =
      finiteSlicePoint F ζ hζ c (Function.update a b.1
        (a b.1 * matrixExponential ((t : ℂ) • basisMatrix b.2))) := by
  let d : InfinitePlace F → ComplexGL2 := Function.update (fun _ => 1) b.1
    (matrixExponential ((t : ℂ) • basisMatrix b.2))
  have hf : flow F b t = fun w => Matrix.ProjGenLinGroup.mk (d w) := flow_matrix_update F b t
  have hc := finite_section_commute F ζ hζ c d
  rw [finiteSlicePoint,hf,mul_assoc,←hc.eq,←mul_assoc]
  rw [←(archimedean_insertion_properties F ζ hζ).2.1]
  congr 1
  apply congrArg (archimedeanInsertion F ζ hζ)
  funext v
  by_cases hv : v=b.1
  · subst v
    simp only [d,Function.update_self,Pi.mul_apply]
    rfl
  · simp only [d,Function.update_of_ne hv,Pi.mul_apply]
    change Matrix.ProjGenLinGroup.mk (a v) * Matrix.ProjGenLinGroup.mk 1 = _
    simp

theorem actualRightWord_finiteSlice (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (f : G F ζ hζ → ℂ) (w : List (Fin (groupDimension F)))
    (a : InfinitePlace F → ComplexGL2) :
    actualRightWord F ζ hζ w f (finiteSlicePoint F ζ hζ c a) =
      tupleWord (w.map (matrixLetter F)) (fun a => f (finiteSlicePoint F ζ hζ c a)) a := by
  induction w generalizing a with
  | nil => rfl
  | cons b w hw =>
    change deriv (fun t : ℝ => actualRightWord F ζ hζ w f
      (finiteSlicePoint F ζ hζ c a * archimedeanInsertion F ζ hζ
        (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1)))) 0 = _
    simp only [matrixExp_eq_flow]
    change deriv (fun t : ℝ => actualRightWord F ζ hζ w f
      (finiteSlicePoint F ζ hζ c a * archimedeanInsertion F ζ hζ
        (flow F (wordIndexEquiv F b) t))) 0 = _
    simp_rw [finiteSlicePoint_flow,hw]
    rfl
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.TensorWordDerivatives
section







noncomputable section
open scoped Classical Topology BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction NativeComplexHCOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pure_flow_hasDerivAt (s : ℝ) (h : ι → PrincipalSeries s)
    (a : ι → ComplexGL2) (b : MatrixLetter ι) :
    HasDerivAt (fun t : ℝ => ∏j, h j (Function.update a b.1
      (a b.1 * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • b.2)) j))
      ((∏j ∈ Finset.univ.erase b.1, h j (a j)) * derivative s b.2 (h b.1) (a b.1)) 0 := by
  have hp (g : ComplexGL2) : (∏j, h j (Function.update a b.1 g j)) =
      (∏j ∈ Finset.univ.erase b.1, h j (a j)) * h b.1 g := by
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b.1),mul_comm]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [hp]
  exact (hasDerivAt_flow s b.2 (h b.1) (a b.1)).const_mul _

theorem tupleWord_sum_pure (s : ℝ) (w : List (MatrixLetter ι))
    {κ : Type} [Fintype κ] (c : κ → ℂ) (f : κ → ι → PrincipalSeries s)
    (a : ι → ComplexGL2) :
    tupleWord w (fun a => ∑j, c j * ∏i, f j i (a i)) a =
      ∑j, c j * ∏i, CurrentComplexBoundary.matrixWord s (slotWords i w) (f j i) (a i) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w hw =>
    let h : κ → ι → PrincipalSeries s := fun j i =>
      CurrentComplexBoundary.matrixWord s (slotWords i w) (f j i)
    change deriv (fun t : ℝ => tupleWord w _ _) 0 = _
    simp_rw [hw]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (pure_flow_hasDerivAt s (h j) a b).const_mul (c j))
    rw [hd.deriv]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b.1),mul_comm]
    congr 1
    · simp only [slotWords,ite_true,CurrentComplexBoundary.matrixWord]
      rfl
    · apply Finset.prod_congr rfl
      intro i hi
      simp only [slotWords,if_neg (Ne.symm (Finset.mem_erase.mp hi).1)]
      rfl
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.TensorWords.Germs
section







noncomputable section
open scoped Classical Topology
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices renaming exponential_continuous → exponential_continuous
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices renaming exponential_zero → exponential_zero
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem tupleWord_germ (w : List (MatrixLetter ι))
    {f h : (ι → ComplexGL2) → ℂ} {a : ι → ComplexGL2} (he : f =ᶠ[𝓝 a] h) :
    tupleWord w f =ᶠ[𝓝 a] tupleWord w h := by
  induction w with
  | nil => exact he
  | cons b w hw =>
    filter_upwards [hw.eventuallyEq_nhds] with x hx
    have hc : Continuous (fun t : ℝ => Function.update x b.1
        (x b.1 * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • b.2))) :=
      continuous_const.update b.1 (continuous_const.mul (exponential_continuous b.2))
    have ht : Tendsto (fun t : ℝ => Function.update x b.1
        (x b.1 * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • b.2))) (𝓝 0) (𝓝 x) := by
      simpa only [Complex.ofReal_zero,zero_smul,exponential_zero,mul_one,Function.update_eq_self]
        using hc.tendsto 0
    exact (hx.comp_tendsto ht).deriv_eq
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.NormalizerClearingValues
section







noncomputable section
open scoped NumberField Classical Topology
open Filter

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue

theorem clearing_value_from_global_cofactor
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    {domain : Set ℂ} {m b a : ℂ → ℂ}
    (hm : MeromorphicOn m domain) (hb : MeromorphicOn b Set.univ)
    (hconnected : IsConnected domain)
    (hchamber : {s : ℂ | (1 : ℝ) / 3 < s.re} ⊆ domain)
    (hzero : (0 : ℂ) ∈ domain)
    (hbzero : ContinuousAt b 0) (hazero : ContinuousAt a 0)
    (hfactor : ∀ s, (1 : ℝ) / 3 < s.re →
      m s = KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E s * b s)
    (hclear : a =ᶠ[𝓝[≠] (0 : ℂ)] fun s => s * m s) :
    a 0 = KPGlobalFiniteSIntertwiner.residueNormalizer F  ζ hζ E * b 0 := by
  have hz := (GlobalZetaNormalizer.exterior_positive_simple_residue  F ζ hζ E).1
  have hshift (c : ℂ) : MeromorphicOn
      (fun s : ℂ => GlobalZetaNormalizer.exteriorZeta  F ζ hζ E (c + 6 * s))
      domain :=
    hz.comp_analyticOnNhd (by fun_prop) (fun _ _ => Set.mem_univ _)
  have hc : MeromorphicOn (KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E)
      domain := (hshift 1).div (hshift 2)
  have hmb := KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    hm (hc.mul (fun s _ => hb s (Set.mem_univ s))) hconnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re) hchamber
    ⟨1, by norm_num⟩ (fun s hs => hfactor s hs) hzero
  obtain ⟨ε, hε, hden, hmero, han, hregular, hvalue, him, hpos, horder, hlimit⟩ :=
    GlobalZetaNormalizer.positive_simple_exceptional_normalizer  F ζ hζ E
  have he : a =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => (s * KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E s) * b s) := by
    filter_upwards [hclear, hmb] with s hcs hms
    simp only [hcs, hms, Pi.mul_apply, mul_assoc]
  have ht := hlimit.mul (hbzero.tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_nhds_unique
    ((hazero.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (by simpa [KPGlobalFiniteSIntertwiner.residueNormalizer,
      KPGlobalFiniteSIntertwiner.normalizer] using ht)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.DenominatorClearingValues
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
theorem clearing_value_on_domain
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    {domain : Set ℂ} {m b a : ℂ → ℂ}
    (hm : MeromorphicOn m domain) (hb : MeromorphicOn b domain)
    (hconnected : IsConnected domain)
    (hchamber : {s : ℂ | (1 : ℝ) / 3 < s.re} ⊆ domain)
    (hzero : (0 : ℂ) ∈ domain)
    (hbzero : ContinuousAt b 0) (hazero : ContinuousAt a 0)
    (hfactor : ∀ s, (1 : ℝ) / 3 < s.re →
      m s = KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E s * b s)
    (hclear : a =ᶠ[𝓝[≠] (0 : ℂ)] fun s => s * m s) :
    a 0 = KPGlobalFiniteSIntertwiner.residueNormalizer F  ζ hζ E * b 0 := by
  have hz := (GlobalZetaNormalizer.exterior_positive_simple_residue  F ζ hζ E).1
  have hshift (c : ℂ) : MeromorphicOn
      (fun s : ℂ => GlobalZetaNormalizer.exteriorZeta  F ζ hζ E (c + 6 * s))
      domain :=
    hz.comp_analyticOnNhd (by fun_prop) (fun _ _ => Set.mem_univ _)
  have hc : MeromorphicOn (KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E)
      domain := (hshift 1).div (hshift 2)
  have hmb := KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    hm (hc.mul hb) hconnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re) hchamber
    ⟨1, by norm_num⟩ (fun s hs => hfactor s hs) hzero
  obtain ⟨ε, hε, hden, hmero, han, hregular, hvalue, him, hpos, horder, hlimit⟩ :=
    GlobalZetaNormalizer.positive_simple_exceptional_normalizer  F ζ hζ E
  have he : a =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => (s * KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E s) * b s) := by
    filter_upwards [hclear, hmb] with s hcs hms
    simp only [hcs, hms, Pi.mul_apply, mul_assoc]
  have ht := hlimit.mul (hbzero.tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_nhds_unique
    ((hazero.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (by simpa [KPGlobalFiniteSIntertwiner.residueNormalizer,
      KPGlobalFiniteSIntertwiner.normalizer] using ht)

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.NonzeroUpperCoefficient
section








noncomputable section
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming adelic_measure_box → adelic_measure_box
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming finite_measure_sigmaFinite → finite_measure_sigmaFinite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming arch_measure_sigmaFinite → arch_measure_sigmaFinite
local instance cofactorNonzeroArchMeasurable (F : Type) [Field F] [NumberField F] : MeasurableSpace (NumberField.InfiniteAdeleRing F) := borel _
local instance cofactorNonzeroArchBorel (F : Type) [Field F] [NumberField F] : BorelSpace (NumberField.InfiniteAdeleRing F) := ⟨rfl⟩
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming forwardSection_real_formula → forwardSection_real_formula
open scoped Classical NumberField TensorProduct BigOperators Topology
open Filter
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem exists_current_nonzero_upper  :
    ∃ (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C))
      (g : MomentSources.Group R),
      (∫ u : KPAdditiveQuotient F, coreResidue R P C x
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) * g)
        ∂KPWildKernelUpperBound.quotientHaar F) ≠ 0 := by
  let E := C.exceptional ∪ (finite_localDifferentSupport F).toFinset
  have hE : C.exceptional ⊆ E := Finset.subset_union_left
  have hD : localDifferentSupport F ⊆ (E : Set _) := by
    intro q hq
    exact Finset.mem_union_right _ ((finite_localDifferentSupport F).mem_toFinset.mpr hq)
  obtain ⟨φ,t,b,ht,hm,ha,hn,hfactor⟩ := exists_current_global_cofactor R P C  E hE hD
  let x := cofactorSourceCore R P C E hE φ
  let g := NormOneTorusAlgebra.rightEvaluation F ζ hζ t
  obtain ⟨M,B,r,hM,hMch,hr,hrb,hB,hclear,hcenter⟩ := core_scattering_continuation R P C x g
  have h0 : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have hb0 := hB 0 (Metric.mem_ball_self hr)
  have hnear : B =ᶠ[𝓝[≠] (0 : ℂ)] fun s => s * M s := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with s hs hs0
    exact hclear s hs hs0
  have hv := clearing_value_from_global_cofactor F ζ hζ  E hM.meromorphicOn hm
    KPContinuation.spectralDomain_isConnected KPContinuation.convergenceHalfPlane_subset_spectralDomain
    h0 ha.continuousAt hb0.continuousAt (fun s hs => (hMch s hs).trans (hfactor s hs)) hnear
  have hnrm : KPGlobalFiniteSIntertwiner.residueNormalizer F  ζ hζ E ≠ 0 := by
    intro he
    have hp := (KPGlobalFiniteSIntertwiner.residueNormalizer_pos F  ζ hζ E).2
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  refine ⟨x,g,?_⟩
  rw [← hcenter, hv]
  exact mul_ne_zero hnrm hn

theorem exists_coreResidue_ne_zero  :
    ∃ x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C),
      coreResidue R P C x ≠ 0 := by
  obtain ⟨x,g,h⟩ := exists_current_nonzero_upper R P C
  refine ⟨x,?_⟩
  intro hx
  apply h
  simp only [hx, Pi.zero_apply, integral_zero]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.UpperResidueFactorization
section








noncomputable section
open scoped Classical NumberField BigOperators Topology TensorProduct
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem current_upper_residue_factorization
    (s : RestrictedTensorSimple.Level (bad R P C))
    (K : Set (Raw R)) (hK : IsCompact K) :
    ∃ E : Finset (KPFinitePlace F), ∃ hsE : s.val.toRight ⊆ E, ∃ hCE : C.exceptional ⊆ E,
      ∀ a ∈ K, ∀ v : RestrictedTensorSimple.Stage (Plus R N P C) s.val,
        (∫ u : KPAdditiveQuotient F,
          LiteralSource.coreResidue R P C
            (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))
            (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) *
              scalarQuotient F ζ hζ (amalgamation F ζ hζ a))
          ∂KPWildKernelUpperBound.quotientHaar F) =
        KPGlobalFiniteSIntertwiner.residueNormalizer F  ζ hζ E *
          (parameterStage R N P C (fullCompact R P C) (fullLevel R P C E hCE) a 0
            (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
              (bad R P C) s (fullLevel R P C E hCE)
              (sourceStage_le_fullLevel R P C s E hCE hsE) v)).val.val 1 := by
  obtain ⟨E,hsE,hCE,hfactor⟩ := current_normalized_scattering R N P C  s K hK
  refine ⟨E,hsE,hCE,?_⟩
  intro a ha v
  let x := coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v)
  let g := scalarQuotient F ζ hζ (amalgamation F ζ hζ a)
  let ve := RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s (fullLevel R P C E hCE)
    (sourceStage_le_fullLevel R P C s E hCE hsE) v
  let b := fun z => (parameterStage R N P C (fullCompact R P C)
    (fullLevel R P C E hCE) a z ve).val.val 1
  have hb : AnalyticOnNhd ℂ b KPContinuation.spectralDomain :=
    parameterStage_analytic R N P C (fullCompact R P C) (fullLevel R P C E hCE) a 1 ve
  obtain ⟨M,B,r,hM,hMch,hr,hrb,hB,hclear,hcenter⟩ :=
    LiteralSource.core_scattering_continuation R P C x g
  have h0 : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have hnear : B =ᶠ[𝓝[≠] (0 : ℂ)] fun z => z * M z := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with z hz hz0
    exact hclear z hz hz0
  have hv := clearing_value_on_domain F ζ hζ  E hM.meromorphicOn
    (fun z hz => (hb z hz).meromorphicAt)
    KPContinuation.spectralDomain_isConnected
    KPContinuation.convergenceHalfPlane_subset_spectralDomain h0
    (hb 0 h0).continuousAt (hB 0 (Metric.mem_ball_self hr)).continuousAt
    (fun z hz => (hMch z hz).trans (hfactor a ha z hz v)) hnear
  exact hcenter.symm.trans hv

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.NonzeroResidueExistence
section






noncomputable section
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming adelic_measure_box → adelic_measure_box
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming finite_measure_sigmaFinite → finite_measure_sigmaFinite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming arch_measure_sigmaFinite → arch_measure_sigmaFinite
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming forwardSection_real_formula → forwardSection_real_formula
open scoped Classical NumberField TensorProduct BigOperators Topology
open Filter
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem exists_coreResidue_ne_zero_unconditional :
    ∃ x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C),
      coreResidue R P C x ≠ 0 :=
  exists_coreResidue_ne_zero R P C

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.SmoothEvaluation
section






noncomputable section
open scoped Classical NumberField Topology BigOperators NNReal
open NumberField Filter
namespace DedekindZetaZeroFree.FourierContinuation.CurrentMinusSlot
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable (s : RestrictedTensorSimple.Level (bad R P C))
variable (x : ∀ j : s.val, actualLocal R (imageData R N P C) j.val)

def finiteValues (a : Raw R) : ∀ j : s.val, Fiber R P C j.val := fun j =>
  match j with
  | ⟨.inl _,_⟩ => 1
  | ⟨.inr q,hq⟩ => (x ⟨.inr q,hq⟩).val.val
      (KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (a (.inr q)))

def observation : MultilinearMap (RingHom.id ℂ) (fun j : s.val => Fiber R P C j.val) ℂ :=
  (({ toFun := fun f : smoothRationalFiber F ζ hζ => f.val.val 1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } : smoothRationalFiber F ζ hζ →ₗ[ℂ] ℂ).comp
    ((comparisonSmooth R P C).comp
      (RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C)
        (bad R P C) s))).compMultilinearMap (PiTensorProduct.tprod ℂ)

def finiteScalar (a : Raw R) : ℂ := observation R P C s (finiteValues R N P C s x a)

def archFactor (a : Raw R) (j : s.val) : ℂ :=
  match j with
  | ⟨.inl u,hu⟩ => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ
      (a (.inl u)).epsilon : ℂ) * (x ⟨.inl u,hu⟩).val.val (complexMatrix R u (a (.inl u)))
  | ⟨.inr _,_⟩ => 1

theorem reflected_pure (a : Raw R) :
    (reflectedStage R N P C s a (PiTensorProduct.tprod ℂ x)).val.val 1 =
      (∏ j, archFactor R N P C s x a j) * finiteScalar R N P C s x a := by
  simp only [reflectedStage, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  change observation R P C s (fun j => localMinusValue R N P C j.val (a j.val) (x j)) = _
  have he : (fun j : s.val => localMinusValue R N P C j.val (a j.val) (x j)) =
      fun j => archFactor R N P C s x a j • finiteValues R N P C s x a j := by
    funext j
    rcases j with ⟨j,hj⟩
    cases j <;> simp [archFactor, finiteValues, localMinusValue]
  rw [he, MultilinearMap.map_smul_univ]
  rfl

theorem finiteValues_locallyConstant : IsLocallyConstant (finiteValues R N P C s x) := by
  have hl (j : s.val) : IsLocallyConstant (fun a : Raw R => finiteValues R N P C s x a j) := by
    rcases j with ⟨j,hj⟩
    cases j with
    | inl w => exact IsLocallyConstant.const _
    | inr q =>
      have hc : IsLocallyConstant (x ⟨.inr q,hj⟩).val.val := by
        obtain ⟨J,hJ⟩ := (x ⟨.inr q,hj⟩).val.property.2
        rw [IsLocallyConstant.iff_eventually_eq]
        intro g
        have hc : Continuous (fun y : KPLocalExceptionalConstruction.ActualCover F ζ hζ q => g⁻¹*y) :=
          continuous_const.mul continuous_id
        have hm : ∀ᶠ y in nhds g, g⁻¹*y ∈ J :=
          hc.continuousAt.preimage_mem_nhds (by simpa using J.isOpen.mem_nhds J.one_mem)
        filter_upwards [hm] with y hy
        have he := congrFun (hJ (g⁻¹*y) hy) g
        simpa [KPLocalPrincipalSeries.vectorRightTranslation] using he
      exact hc.comp_continuous (QuotientGroup.continuous_mk.comp (RestrictedProduct.continuous_eval _))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have he : ∀ j : s.val, ∀ᶠ b in nhds a, finiteValues R N P C s x b j = finiteValues R N P C s x a j := by
    intro j
    have h := hl j
    rw [IsLocallyConstant.iff_eventually_eq] at h
    exact h a
  filter_upwards [Filter.eventually_all.mpr he] with b hb
  exact funext hb

theorem finiteScalar_continuous : Continuous (finiteScalar R N P C s x) :=
  ((finiteValues_locallyConstant R N P C s x).comp (observation R P C s)).continuous

def coefficient (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (a : Raw R) : ℂ :=
  (∏ j ∈ Finset.univ.erase ⟨Sum.inl w,hw⟩, archFactor R N P C s x a j) *
    finiteScalar R N P C s x a *
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (a (.inl w)).epsilon : ℂ)

theorem archFactor_continuous (j : s.val) : Continuous (fun a : Raw R => archFactor R N P C s x a j) := by
  rcases j with ⟨j,hj⟩
  cases j with
  | inr q => exact continuous_const
  | inl w =>
    exact ((ComplexLines.CanonicalStageSlot.phase_continuous R.A w).comp
      (RestrictedProduct.continuous_eval _)).mul
        ((EisensteinReferenceSections.SourceContinuity.principal_continuous negativeParameter
          (x ⟨.inl w,hj⟩).val).comp
          ((ComplexLines.CanonicalStageSlot.matrix_continuous R.A w).comp
            (RestrictedProduct.continuous_eval _)))

theorem coefficient_continuous (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) :
    Continuous (coefficient R N P C s x w hw) :=
  ((continuous_finsetProd _ (fun j _ => archFactor_continuous R N P C s x j)).mul
    (finiteScalar_continuous R N P C s x)).mul
      ((ComplexLines.CanonicalStageSlot.phase_continuous R.A w).comp
        (RestrictedProduct.continuous_eval _))

def smoothSlot (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (a : Raw R) : PrincipalSeries negativeParameter →ₗ[ℂ] ℂ where
  toFun f := coefficient R N P C s x w hw a * f (complexMatrix R w (a (.inl w)))
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp [mul_left_comm]

theorem smoothSlot_compact_bound (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (K : Set (Raw R)) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (f : PrincipalSeries negativeParameter) (a : Raw R), a ∈ K →
        ‖smoothSlot R N P C s x w hw a f‖ ≤
          B * (orders.sup (chartSeminorm negativeParameter)) f := by
  let M : Raw R → ComplexGL2 := fun a => complexMatrix R w (a (.inl w))
  have hM : Continuous M := (ComplexLines.CanonicalStageSlot.matrix_continuous R.A w).comp
    (RestrictedProduct.continuous_eval _)
  let L := M '' K
  have hL : IsCompact L := hK.image hM
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let ev := KPActualReflectionData.LiteralProductPointBound.compactMatrixEvaluation
    negativeParameter L hL
  let Q : Seminorm ℂ (PrincipalSeries negativeParameter) :=
    (normSeminorm ℂ C(L,ℂ)).comp ev
  have hQ : Continuous Q := continuous_norm.comp
    (KPActualReflectionData.LiteralProductPointBound.compactMatrixEvaluation_continuous
      negativeParameter L hL)
  obtain ⟨orders,B,hB,hb⟩ := Seminorm.bound_of_continuous
    (show WithSeminorms (chartSeminorm negativeParameter) from ⟨rfl⟩) Q hQ
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (coefficient_continuous R N P C s x w hw).continuousOn
  let d : ℝ≥0 := ⟨max 0 D,le_max_left _ _⟩
  refine ⟨orders,(1+d)*B,by positivity,?_⟩
  intro f a ha
  have he : ‖f (M a)‖ ≤ B * (orders.sup (chartSeminorm negativeParameter)) f :=
    ((ev f).norm_coe_le_norm ⟨M a,Set.mem_image_of_mem M ha⟩).trans (hb f)
  have hc : ‖coefficient R N P C s x w hw a‖ ≤ d := (hD a ha).trans (le_max_right _ _)
  change ‖coefficient R N P C s x w hw a * f (M a)‖ ≤ _
  rw [norm_mul]
  have hh := mul_le_mul hc he (norm_nonneg _) d.coe_nonneg
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
  exact hh.trans (by
    have hp := mul_nonneg B.coe_nonneg (apply_nonneg (orders.sup (chartSeminorm negativeParameter)) f)
    nlinarith only [hp])

theorem finiteValues_update (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (v : complexCore) (a : Raw R) :
    finiteValues R N P C s (Function.update x ⟨.inl w,hw⟩ v) a =
      finiteValues R N P C s x a := by
  funext j
  rcases j with ⟨j,hj⟩
  cases j with
  | inl u => rfl
  | inr q =>
    simp only [finiteValues, Function.update_of_ne
      (show (⟨Sum.inr q,hj⟩ : s.val) ≠ ⟨Sum.inl w,hw⟩ from by intro h; cases congrArg Subtype.val h)]

theorem reflected_update (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (v : complexCore) (a : Raw R) :
    (reflectedStage R N P C s a
      (PiTensorProduct.tprod ℂ (Function.update x ⟨.inl w,hw⟩ v))).val.val 1 =
        smoothSlot R N P C s x w hw a v.val := by
  rw [reflected_pure]
  have hfin : finiteScalar R N P C s (Function.update x ⟨.inl w,hw⟩ v) a =
      finiteScalar R N P C s x a := by
    unfold finiteScalar
    rw [finiteValues_update]
  rw [hfin, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨Sum.inl w,hw⟩)]
  have hp : (∏ j ∈ Finset.univ.erase (⟨Sum.inl w,hw⟩ : s.val),
      archFactor R N P C s (Function.update x ⟨.inl w,hw⟩ v) a j) =
      ∏ j ∈ Finset.univ.erase (⟨Sum.inl w,hw⟩ : s.val), archFactor R N P C s x a j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    rcases j with ⟨j,hj⟩
    cases j with
    | inr q => rfl
    | inl u => simp only [archFactor, Function.update_of_ne hne]
  rw [hp]
  simp only [archFactor, Function.update_self, smoothSlot, LinearMap.coe_mk, AddHom.coe_mk,
    coefficient]
  ring

theorem reflected_update_compact_bound (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (K : Set (Raw R)) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (v : complexCore) (a : Raw R), a ∈ K →
        ‖(reflectedStage R N P C s a
          (PiTensorProduct.tprod ℂ (Function.update x ⟨.inl w,hw⟩ v))).val.val 1‖ ≤
          B * (orders.sup (chartSeminorm negativeParameter)) v.val := by
  obtain ⟨orders,B,hB,hb⟩ := smoothSlot_compact_bound R N P C s x w hw K hK
  exact ⟨orders,B,hB,fun v a ha => by rw [reflected_update]; exact hb v.val a ha⟩

end DedekindZetaZeroFree.FourierContinuation.CurrentMinusSlot

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UpperSlotBounds
section







noncomputable section
open scoped Classical NumberField Topology BigOperators NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable (s : RestrictedTensorSimple.Level (bad R P C))
variable (x : ∀ j : s.val, Plus R N P C j.val)

def extendedQuotient (t : RestrictedTensorSimple.Level (bad R P C)) :
    ∀ j : t.val, actualLocal R (imageData R N P C) j.val := fun j =>
  sourceQuotient R (imageData R N P C) j.val
    (if h : j.val ∈ s.val then x ⟨j.val,h⟩ else plusReference R N P C j.val)

def sourceSlot (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (v : complexCore) :
    PlusCore R N P C :=
  RestrictedTensorSimple.stageInclusion _ _ _ s
    (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ (ComplexLines.harmonicInverse v)))

theorem extendedQuotient_update (t : RestrictedTensorSimple.Level (bad R P C))
    (hst : s ≤ t) (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (v : complexCore) :
    sourceStageQuotient R (imageData R N P C) t.val
      (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C) (bad R P C)
        s t hst (PiTensorProduct.tprod ℂ
          (Function.update x ⟨Sum.inl w,hw⟩ (ComplexLines.harmonicInverse v)))) =
      PiTensorProduct.tprod ℂ
        (Function.update (extendedQuotient R N P C s x t) ⟨Sum.inl w,hst hw⟩ v) := by
  rw [show RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s t hst = RestrictedTensorSimple.insert (Plus R N P C)
      (plusReference R N P C) s.val t.val hst from rfl]
  rw [RestrictedTensorSimple.insert_pure]
  simp only [sourceStageQuotient, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j.val = Sum.inl w
  · have hji : j = ⟨Sum.inl w,hst hw⟩ := Subtype.ext hj
    subst j
    simp only [dif_pos hw, Function.update_self]
    apply Subtype.ext
    exact ComplexLines.harmonicInverse_pin v
  · have hji : j ≠ (⟨Sum.inl w,hst hw⟩ : t.val) := fun h => hj (congrArg Subtype.val h)
    rw [Function.update_of_ne hji]
    unfold extendedQuotient
    split_ifs with hs
    · rw [Function.update_of_ne (show (⟨j.val,hs⟩ : s.val) ≠ ⟨Sum.inl w,hw⟩ from
        fun h => hj (congrArg Subtype.val h))]
    · rfl

theorem current_upper_residue_slot_bound
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (K : Set (Raw R)) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (v : complexCore) (a : Raw R), a ∈ K →
        ‖∫ u : KPAdditiveQuotient F,
          LiteralSource.coreResidue R P C (coreEquiv R N P C (sourceSlot R N P C s x w hw v))
            (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) *
              KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
                (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ a))
          ∂KPWildKernelUpperBound.quotientHaar F‖ ≤
        B * (orders.sup (chartSeminorm negativeParameter)) v.val := by
  obtain ⟨E,hsE,hCE,hfactor⟩ := current_upper_residue_factorization R N P C  s K hK
  let t := fullLevel R P C E hCE
  have hst : s ≤ t := sourceStage_le_fullLevel R P C s E hCE hsE
  obtain ⟨orders,B,hB,hb⟩ := CurrentMinusSlot.reflected_update_compact_bound R N P C t
    (extendedQuotient R N P C s x t) w (hst hw) K hK
  let c : ℂ := KPGlobalFiniteSIntertwiner.residueNormalizer F  ζ hζ E *
    (arithmeticStageScale R t.val : ℂ)
  refine ⟨orders,(1+‖c‖₊)*B,by positivity,?_⟩
  intro v a ha
  have he := hfactor a ha (PiTensorProduct.tprod ℂ
    (Function.update x ⟨Sum.inl w,hw⟩ (ComplexLines.harmonicInverse v)))
  change ‖_‖ ≤ _
  rw [show (∫ u : KPAdditiveQuotient F,
    LiteralSource.coreResidue R P C (coreEquiv R N P C (sourceSlot R N P C s x w hw v))
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) *
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ a))
      ∂KPWildKernelUpperBound.quotientHaar F) = _ from he]
  rw [parameterStage_zero, extendedQuotient_update]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, norm_mul]
  have hh := mul_le_mul_of_nonneg_left (hb v a ha) (norm_nonneg c)
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
  exact hh.trans (by
    have hp := mul_nonneg B.coe_nonneg (apply_nonneg (orders.sup (chartSeminorm negativeParameter)) v.val)
    nlinarith only [hp])
end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Residual.ReflectedNegativeSections
section






noncomputable section
open scoped Classical NumberField BigOperators TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction KPLiteralChamber
open KPLiteralScalarArchUniformBands KPAdelicCoverRestrictedProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
variable (s : RestrictedTensorSimple.Level (bad R P C))
variable (hs : ∀ w : InfinitePlace F, Sum.inl w ∈ s.val)
variable (r : Raw R) (hr : ∀ w : InfinitePlace F, r (.inl w) = 1)

include hs hr
theorem reflected_section_pure
    (x : ∀ j : s.val, actualLocal R (imageData R N P C) j.val)
    (a : InfinitePlace F → ComplexGL2) :
    (reflectedStage R N P C s (r * sectionTuple F ζ hζ a) (PiTensorProduct.tprod ℂ x)).val.val 1 =
      (∏ w : InfinitePlace F, (x ⟨.inl w,hs w⟩).val.val (a w)) *
        CurrentMinusSlot.finiteScalar R N P C s x r := by
  rw [CurrentMinusSlot.reflected_pure]
  have hf : CurrentMinusSlot.finiteValues R N P C s x (r * sectionTuple F ζ hζ a) =
      CurrentMinusSlot.finiteValues R N P C s x r := by
    funext j
    rcases j with ⟨j,hj⟩
    cases j with
    | inl w => rfl
    | inr q =>
      change (x ⟨.inr q,hj⟩).val.val (KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (r (.inr q) * 1)) = _
      rw [mul_one]
      rfl
  simp only [CurrentMinusSlot.finiteScalar,hf]
  congr 1
  let e : InfinitePlace F ↪ s.val := ⟨fun w => ⟨.inl w,hs w⟩,by intro u v h; exact Sum.inl_injective (congrArg Subtype.val h)⟩
  let q := CurrentMinusSlot.archFactor R N P C s x (r * sectionTuple F ζ hζ a)
  have hi (w : InfinitePlace F) : q (e w) = (x ⟨.inl w,hs w⟩).val.val (a w) := by
    change (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ ((r * sectionTuple F ζ hζ a) (.inl w)).epsilon : ℂ) * (x ⟨.inl w,hs w⟩).val.val (complexMatrix R w ((r * sectionTuple F ζ hζ a) (.inl w))) = _
    have he : (r * sectionTuple F ζ hζ a) (.inl w) = (sectionTuple F ζ hζ a) (.inl w) := by
      change r (.inl w) * _ = _
      rw [hr w,one_mul]
    rw [he]
    have hm : complexMatrix R w ((sectionTuple F ζ hζ a) (.inl w)) = a w := by
      exact EisensteinReferenceSections.SourceSmooth.complexMatrix_section F ζ hζ w (a w)
    rw [hm]
    simp [sectionTuple,KPLocalCover.sectionMap]
  calc
    _ = ∏ j ∈ Finset.univ.map e, q j := by
      apply Eq.symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j hj hjn
      rcases j with ⟨j,hj⟩
      cases j with
      | inr v => rfl
      | inl w => exact False.elim (hjn (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩))
    _ = _ := by rw [Finset.prod_map]; simp only [hi]

end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.CyclicSeed
section






noncomputable section
open scoped Classical NumberField TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def insertedSeed (D : Dictionary R N) (s t : RestrictedTensorSimple.Level D.bad)
    (v : ∀ p : s.val, actualLocal R D.finiteData p) :
    ∀ p : t.val, actualLocal R D.finiteData p :=
  fun p => if h : p.val ∈ s.val then v ⟨p.val, h⟩ else D.references p

theorem insertedSeed_ne_zero (D : Dictionary R N)
    (s t : RestrictedTensorSimple.Level D.bad) (hs : s.val = D.bad)
    (v : ∀ p : s.val, actualLocal R D.finiteData p) (hv : ∀ p, v p ≠ 0) :
    ∀ p, insertedSeed D s t v p ≠ 0 := by
  intro p
  unfold insertedSeed
  split_ifs with h
  · exact hv ⟨p.val, h⟩
  · exact D.reference_ne_zero p (fun hp => h (hs.symm ▸ hp))

theorem insertedSeed_pin (D : Dictionary R N)
    (s t : RestrictedTensorSimple.Level D.bad) (hs : s.val = D.bad)
    (v : ∀ p : s.val, actualLocal R D.finiteData p)
    (hseed : D.selected D.probe = RestrictedTensorSimple.stageInclusion _
      D.references D.bad s (PiTensorProduct.tprod ℂ v)) :
    RestrictedTensorSimple.stageInclusion _ D.references D.bad t
      (PiTensorProduct.tprod ℂ (insertedSeed D s t v)) = D.selected D.probe := by
  have hst : s ≤ t := fun p hp => t.property (hs ▸ hp)
  have he := RestrictedTensorSimple.insert_pure (actualLocal R D.finiteData)
    D.references s.val t.val hst v
  have hm := congrArg (RestrictedTensorSimple.stageInclusion
    (actualLocal R D.finiteData) D.references D.bad t) he
  convert hm.symm.trans (Module.DirectLimit.of_f.trans hseed.symm) using 1
  congr 1
  congr 1
  funext p
  simp only [insertedSeed]
  split_ifs <;> rfl

theorem insertedSeed_cyclic (D : Dictionary R N)
    (s t : RestrictedTensorSimple.Level D.bad) (hs : s.val = D.bad)
    (v : ∀ p : s.val, actualLocal R D.finiteData p) (hv : ∀ p, v p ≠ 0) :
    tupleOrbitSpan (fun p : t.val => localOperation R D.finiteData p)
      (insertedSeed D s t v) = ⊤ :=
  actual_stage_cyclic R D.finiteData t.val _ (insertedSeed_ne_zero D s t hs v hv)

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Descent.SeedOrbitGeneration
section






noncomputable section
open scoped Classical NumberField TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem stage_image_le_of_seed_orbit
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {A : ι → Type*} (op : ∀ i, A i → Module.End ℂ (V i))
    (v : ∀ i, V i) (hv : tupleOrbitSpan op v = ⊤)
    (L : PiTensorProduct ℂ V →ₗ[ℂ] Functions R) (M : Submodule ℂ (Functions R))
    (horbit : ∀ a, L (tupleOperator op a (PiTensorProduct.tprod ℂ v)) ∈ M) :
    ∀ x, L x ∈ M := by
  intro x
  have hx : x ∈ tupleOrbitSpan op v := hv ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact horbit a
  | zero => simpa only [map_zero] using M.zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using M.add_mem ihx ihy
  | smul c x hx ihx => simpa only [map_smul] using M.smul_mem c ihx

theorem generated_of_detected_seed_orbits (D : Dictionary R N)
    (s : RestrictedTensorSimple.Level D.bad)
    (v : ∀ p : s.val, actualLocal R D.finiteData p)
    (hs : s.val = D.bad) (hv : ∀ p, v p ≠ 0)
    (horbit : ∀ (t : RestrictedTensorSimple.Level D.bad)
      (a : ∀ p : t.val, LocalOperation R p),
      D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad t
        (tupleOperator (fun p : t.val => localOperation R D.finiteData p) a
          (PiTensorProduct.tprod ℂ (insertedSeed D s t v)))) ∈ hcHeckeSpan D.realization) :
    ∀ x, D.coreMap x ∈ hcHeckeSpan D.realization := by
  intro x
  letI : Nonempty (RestrictedTensorSimple.Level D.bad) := ⟨s⟩
  obtain ⟨t, y, rfl⟩ := Module.DirectLimit.exists_of x
  exact stage_image_le_of_seed_orbit
    (fun p : t.val => localOperation R D.finiteData p)
    (insertedSeed D s t v) (insertedSeed_cyclic D s t hs v hv)
    (D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad t))
    (hcHeckeSpan D.realization) (horbit t) y

def faithfulGeneratedOfSeedOrbits (D : Faithful R N)
    (s : RestrictedTensorSimple.Level D.bad)
    (v : ∀ p : s.val, actualLocal R D.finiteData p)
    (hs : s.val = D.bad) (hv : ∀ p, v p ≠ 0)
    (horbit : ∀ (t : RestrictedTensorSimple.Level D.bad)
      (a : ∀ p : t.val, LocalOperation R p),
      D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad t
        (tupleOperator (fun p : t.val => localOperation R D.finiteData p) a
          (PiTensorProduct.tprod ℂ (insertedSeed D.toDictionary s t v)))) ∈ hcHeckeSpan D.realization) :
    Generated R N where
  toFaithful := D
  generated := generated_of_detected_seed_orbits D.toDictionary s v hs hv horbit

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Residual.ReflectedFinitePurity
section







noncomputable section
open scoped Classical NumberField BigOperators TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction KPLiteralChamber
open KPLiteralScalarArchUniformBands KPAdelicCoverRestrictedProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
variable (s : RestrictedTensorSimple.Level (bad R P C))
variable (hs : ∀ w : InfinitePlace F, Sum.inl w ∈ s.val)
variable (r : Raw R) (hr : ∀ w : InfinitePlace F, r (.inl w) = 1)

include hs hr
theorem reflected_finite_pure
    (x : RestrictedTensorSimple.Stage (fun j => actualLocal R (imageData R N P C) j) s.val) :
    ∃ n : ℕ, ∃ d : Fin n → ℂ, ∃ f : Fin n → InfinitePlace F → PrincipalSeries negativeParameter,
      ∀ a : InfinitePlace F → ComplexGL2,
      (reflectedStage R N P C s (r * sectionTuple F ζ hζ a) x).val.val 1 =
        ∑j, d j * ∏w, f j w (a w) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨1,fun _ => c * CurrentMinusSlot.finiteScalar R N P C s x r,
      fun _ w => (x ⟨.inl w,hs w⟩).val,?_⟩
    intro a
    simp only [map_smul,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
      reflected_section_pure R N P C s hs r hr,Fin.sum_univ_one]
    ring
  | add x y hx hy =>
    obtain ⟨n,d,f,hf⟩ := hx
    obtain ⟨m,e,g,hg⟩ := hy
    refine ⟨n+m,Fin.addCases d e,Fin.addCases f g,?_⟩
    intro a
    simp only [map_add,Submodule.coe_add,Pi.add_apply,hf,hg,Fin.sum_univ_add,
      Fin.addCases_left,Fin.addCases_right]
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.UpperFinitePureTensors
section








noncomputable section
open scoped Classical NumberField BigOperators TensorProduct Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open CurrentRepairedLocalBinding MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction KPLiteralChamber
open KPLiteralScalarArchUniformBands KPAdelicCoverRestrictedProduct TensorActionSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

theorem upper_finite_pure_near_compact
    (s : RestrictedTensorSimple.Level (bad R P C))
    (K : Set (InfinitePlace F → ComplexGL2)) (hK : IsCompact K)
    (r : Raw R) (hr : ∀w : InfinitePlace F,r (.inl w)=1)
    (v : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    ∃ A : Set (InfinitePlace F → ComplexGL2), IsCompact A ∧ K ⊆ interior A ∧
    ∃ n : ℕ, ∃ d : Fin n → ℂ, ∃ f : Fin n → InfinitePlace F → PrincipalSeries negativeParameter,
      ∀ a ∈ A,
        (∫ u : KPAdditiveQuotient F,
          LiteralSource.coreResidue R P C
            (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))
            (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) *
              scalarQuotient F ζ hζ (amalgamation F ζ hζ (r * sectionTuple F ζ hζ a)))
          ∂KPWildKernelUpperBound.quotientHaar F) =
        ∑j, d j * ∏w, f j w (a w) := by
  obtain ⟨A,hA,hKA⟩ := exists_compact_superset hK
  have hc : Continuous (fun a => r * sectionTuple F ζ hζ a) :=
    continuous_const.mul (sectionTuple_continuous F ζ hζ)
  obtain ⟨E,hsE,hCE,hfactor⟩ := current_upper_residue_factorization R N P C  s
    (Set.image (fun a => r * sectionTuple F ζ hζ a) A) (hA.image hc)
  let y := RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s (fullLevel R P C E hCE)
    (sourceStage_le_fullLevel R P C s E hCE hsE) v
  obtain ⟨n,d,f,hf⟩ := reflected_finite_pure R N P C (fullLevel R P C E hCE)
    (by intro w; simp [fullLevel,LiteralSource.cofactorSourceLevel]) r hr
    (sourceStageQuotient R (imageData R N P C) (fullLevel R P C E hCE).val y)
  refine ⟨A,hA,hKA,n,fun j => KPGlobalFiniteSIntertwiner.residueNormalizer F  ζ hζ E *
    (arithmeticStageScale R (fullLevel R P C E hCE).val : ℂ) * d j,f,?_⟩
  intro a ha
  rw [hfactor _ ⟨a,ha,rfl⟩ v,parameterStage_zero]
  change _ * ((arithmeticStageScale R (fullLevel R P C E hCE).val : ℂ) *
    (reflectedStage R N P C _ _ _).val.val 1) = _
  rw [hf]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.TensorWords.SlotCombinatorics
section






noncomputable section
open scoped Classical BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem slotWords_append (i : ι) (w u : List (MatrixLetter ι)) :
    slotWords i (w++u) = slotWords i w ++ slotWords i u := by
  induction w with
  | nil => rfl
  | cons b w hw => simp only [List.cons_append,slotWords,hw]; split_ifs <;> rfl

theorem slotWords_reverse (i : ι) (w : List (MatrixLetter ι)) :
    slotWords i w.reverse = (slotWords i w).reverse := by
  induction w with
  | nil => rfl
  | cons b w hw =>
    simp only [List.reverse_cons,slotWords_append,hw,slotWords]
    split_ifs <;> simp

theorem slotWords_lengths (w : List (MatrixLetter ι)) :
    ∑i, (slotWords i w).length = w.length := by
  induction w with
  | nil => simp [slotWords]
  | cons b w hw =>
    have he (i : ι) : (slotWords i (b::w)).length =
        (if b.1=i then 1 else 0) + (slotWords i w).length := by
      simp only [slotWords]
      split_ifs <;> simp [Nat.add_comm]
    simp_rw [he]
    rw [Finset.sum_add_distrib,hw]
    simp [Nat.add_comm]
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.CompactWordAdjoint
section







noncomputable section
open MeasureTheory
open scoped Classical BigOperators Topology
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts CurrentComplexBoundary
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming evaluation_point_eval_continuous → evaluation_point_eval_continuous
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local instance : CompactSpace compactSubgroup := isCompact_iff_compactSpace.mp compactSubgroup_isCompact
local instance : SecondCountableTopology compactSubgroup := by
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology ComplexGL2 := Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology ComplexPGL2 :=
    inferInstanceAs (SecondCountableTopology (ComplexGL2 ⧸ Subgroup.center _))
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

def pureCompact (s : ℝ) (f : ι → PrincipalSeries s) (k : ι → compactSubgroup) : ℂ :=
  ∏i, (KPCplxPrincipalSeriesCharts.pi s (k i).val (f i)) 1

theorem pureCompact_continuous (s : ℝ) (f : ι → PrincipalSeries s) :
    Continuous (pureCompact s f) := by
  apply continuous_finsetProd
  intro i hi
  exact (evaluation_point_eval_continuous s 1).comp
    ((KPCplxPrincipalSeriesCharts.pi_continuous s).comp (((continuous_subtype_val.comp (continuous_apply i))).prodMk continuous_const))

theorem pureCompact_pair (μ : Measure (ι → compactSubgroup)) (s : ℝ)
    (f : ι → PrincipalSeries s) (g : ι → PrincipalSeries (-s)) :
    (∫k,pureCompact s f k*star (pureCompact (-s) g k) ∂μ) = productBoundary μ (fun _=>s) f g := by
  unfold pureCompact productBoundary
  simp only [star_prod,←Finset.prod_mul_distrib]

theorem finiteCompact_word_adjoint
    (ρ : Measure ComplexSU2) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (μ : Measure (ι → compactSubgroup)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (ν : ι → Measure compactSubgroup) [∀i,IsProbabilityMeasure (ν i)] [∀i,(ν i).IsHaarMeasure]
    (s : ℝ) (w : List (MatrixLetter ι))
    {κ κ₂ : Type} [Fintype κ] [Fintype κ₂]
    (c : κ → ℂ) (d : κ₂ → ℂ)
    (f : κ → ι → PrincipalSeries s) (g : κ₂ → ι → PrincipalSeries (-s)) :
    (∫k,(∑j,c j*pureCompact s (fun i=>matrixWord s (slotWords i w) (f j i)) k)*
      star (∑j,d j*pureCompact (-s) (g j) k) ∂μ) =
    (-1 : ℂ)^w.length * (∫k,(∑j,c j*pureCompact s (f j) k)*
      star (∑j,d j*pureCompact (-s) (fun i=>matrixWord (-s) (slotWords i w.reverse) (g j i)) k) ∂μ) := by
  rw [compact_pairing_sum μ c d _ _ (fun j=>pureCompact_continuous _ _) (fun j=>pureCompact_continuous _ _)]
  rw [compact_pairing_sum μ c d _ _ (fun j=>pureCompact_continuous _ _) (fun j=>pureCompact_continuous _ _)]
  simp_rw [pureCompact_pair]
  simp_rw [productBoundary_word_adjoint ρ μ ν,slotWords_lengths,←slotWords_reverse]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  ring
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Source.CompactDifferentialExpansion
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts CurrentComplexBoundary
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem compactWord_of_expansion (s : ℝ)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (h : KPLiteralRaw.G F ζ hζ → ℂ)
    {κ : Type} [Fintype κ] (d : κ → ℂ) (f : κ → InfinitePlace F → PrincipalSeries s)
    (he : ∀a, h (finiteSlicePoint F ζ hζ c a)=∑j,d j*∏i,f j i (a i))
    (w : List (Fin (groupDimension F))) (k : KPMsGreenFlux.K F) :
    actualRightWord F ζ hζ w h (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) =
      ∑j,d j*pureCompact s (fun i=>matrixWord s (slotWords i (w.map (matrixLetter F))) (f j i)) k := by
  choose u hu using fun i => compactQuotient_surjective (k i)
  let a : InfinitePlace F → ComplexGL2 := fun i => complexSU2Embedding (u i)
  have hk : ∀i, Matrix.ProjGenLinGroup.mk (a i)=(k i).val := by
    intro i
    exact congrArg Subtype.val (hu i)
  have hp : KPMsGreenFlux.compactInsertion F ζ hζ k*c.val = finiteSlicePoint F ζ hζ c a := by
    unfold finiteSlicePoint KPMsGreenFlux.compactInsertion
    congr 2
    funext i
    exact (hk i).symm
  rw [hp,actualRightWord_finiteSlice]
  have hf : (fun a=>h (finiteSlicePoint F ζ hζ c a))=(fun a=>∑j,d j*∏i,f j i (a i)) := funext he
  rw [hf,tupleWord_sum_pure]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  unfold pureCompact
  apply Finset.prod_congr rfl
  intro i hi
  rw [←hk i,pi_mk]
  simp only [KPCplxPrincipalSeriesCharts.rightTranslate,one_mul]

theorem source_compact_word_expansion
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    ∃ n : ℕ, ∃ d : Fin n → ℂ, ∃ f : Fin n → InfinitePlace F → PrincipalSeries positiveParameter,
      ∀w k, actualRightWord F ζ hζ w t.val.val
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) =
      ∑j,d j*pureCompact positiveParameter
        (fun i=>matrixWord positiveParameter (slotWords i (w.map (matrixLetter F))) (f j i)) k := by
  obtain ⟨U,n,v,f,hU,hf,he⟩ := ActualRaisingGeometry.actual_source_finite_pure_core F ζ hζ t
  refine ⟨n,fun j=>(v j).val.val.val c.val,f,?_⟩
  intro w k
  exact compactWord_of_expansion F ζ hζ positiveParameter c t.val.val _ f
    (fun a=>he a c) w k

theorem source_word_compact_continuous
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (w : List (Fin (groupDimension F))) :
    Continuous (fun k : KPMsGreenFlux.K F => actualRightWord F ζ hζ w t.val.val
      (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val)) := by
  obtain ⟨n,d,f,he⟩ := source_compact_word_expansion F ζ hζ t c
  simp_rw [he]
  exact continuous_finsetSum _ (fun j _=>continuous_const.mul (pureCompact_continuous _ _))
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CompactConvolution.GermWordExpansion
section






noncomputable section
open scoped Classical NumberField BigOperators Topology
open NumberField Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts CurrentComplexBoundary
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem compactWord_of_germ_expansion (s : ℝ)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (h : KPLiteralRaw.G F ζ hζ → ℂ)
    {κ : Type} [Fintype κ] (d : κ → ℂ) (f : κ → InfinitePlace F → PrincipalSeries s)
    (he : ∀u : InfinitePlace F → ComplexSU2,
      (fun a => h (finiteSlicePoint F ζ hζ c a)) =ᶠ[𝓝 (fun i => complexSU2Embedding (u i))]
        (fun a => ∑j,d j*∏i,f j i (a i)))
    (w : List (Fin (groupDimension F))) (k : KPMsGreenFlux.K F) :
    actualRightWord F ζ hζ w h (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) =
      ∑j,d j*pureCompact s (fun i=>matrixWord s (slotWords i (w.map (matrixLetter F))) (f j i)) k := by
  choose u hu using fun i => compactQuotient_surjective (k i)
  let a : InfinitePlace F → ComplexGL2 := fun i => complexSU2Embedding (u i)
  have hk : ∀i, Matrix.ProjGenLinGroup.mk (a i)=(k i).val := by
    intro i
    exact congrArg Subtype.val (hu i)
  have hp : KPMsGreenFlux.compactInsertion F ζ hζ k*c.val = finiteSlicePoint F ζ hζ c a := by
    unfold finiteSlicePoint KPMsGreenFlux.compactInsertion
    congr 2
    funext i
    exact (hk i).symm
  rw [hp,actualRightWord_finiteSlice]
  have hw := (tupleWord_germ (w.map (matrixLetter F)) (he u)).eq_of_nhds
  rw [hw,tupleWord_sum_pure]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  unfold pureCompact
  apply Finset.prod_congr rfl
  intro i hi
  rw [←hk i,pi_mk]
  simp only [KPCplxPrincipalSeriesCharts.rightTranslate,one_mul]
  rfl

end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.UpperCompactWordExpansion
section






noncomputable section
open scoped Classical NumberField BigOperators Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open CurrentRepairedLocalBinding MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction KPLiteralChamber
open KPLiteralScalarArchUniformBands KPAdelicCoverRestrictedProduct TensorActionSource
open KPContActualSphericalRightFieldIdentification CurrentComplexBoundary
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C) (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C)
local instance : CompactSpace ComplexSU2 := by
  apply isCompact_iff_compactSpace.mp
  convert complexSU2_isCompact using 1
  exact Subtype.range_coe.symm

def originalUpper (h : KPLiteralRaw.G F ζ hζ → ℂ) (g : KPLiteralRaw.G F ζ hζ) : ℂ :=
  ∫q : KPAdditiveQuotient F, h (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g)
    ∂KPWildKernelUpperBound.quotientHaar F

include N in
theorem upper_compact_word_expansion
    (x : Core) (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    ∃ n : ℕ, ∃ d : Fin n → ℂ, ∃ f : Fin n → InfinitePlace F → PrincipalSeries negativeParameter,
      ∀w k, actualRightWord F ζ hζ w (originalUpper R (LiteralSource.coreResidue R P C x))
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) =
      ∑j,d j*pureCompact negativeParameter
        (fun i=>matrixWord negativeParameter (slotWords i (w.map (matrixLetter F))) (f j i)) k := by
  obtain ⟨y,rfl⟩ := (coreEquiv R N P C).surjective x
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C,le_rfl⟩⟩
  obtain ⟨s,v,rfl⟩ := Module.DirectLimit.exists_of y
  obtain ⟨r,hr,hc⟩ := c.property
  have hrw : ∀w : InfinitePlace F,r (.inl w)=1 := fun w=>(Subgroup.mem_iInf.mp hr) w
  have hemb : Continuous complexSU2Embedding := by
    apply Units.continuous_iff.mpr
    constructor
    · exact continuous_subtype_val
    · have hi (k : ComplexSU2) : (↑(complexSU2Embedding k)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [←map_inv]; rfl
      simp_rw [hi]
      exact continuous_subtype_val.star
  let emb : (InfinitePlace F → ComplexSU2) → InfinitePlace F → ComplexGL2 :=
    fun u i=>complexSU2Embedding (u i)
  have hembs : Continuous emb := continuous_pi (fun i=>hemb.comp (continuous_apply i))
  have hK : IsCompact (Set.range emb) := isCompact_range hembs
  obtain ⟨A,hA,hKA,n,d,f,he⟩ := upper_finite_pure_near_compact R N P C  s
    (Set.range emb) hK r hrw v
  refine ⟨n,d,f,?_⟩
  intro w k
  apply compactWord_of_germ_expansion F ζ hζ negativeParameter c _ d f _ w k
  intro u
  have hnhds : A ∈ 𝓝 (emb u) := mem_interior_iff_mem_nhds.mp (hKA ⟨u,rfl⟩)
  filter_upwards [hnhds] with a ha
  have hg : scalarQuotient F ζ hζ (amalgamation F ζ hζ (r*sectionTuple F ζ hζ a)) =
      finiteSlicePoint F ζ hζ c a := by
    rw [map_mul,map_mul,sectionTuple_insertion]
    change ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)) r * _ = _
    rw [hc]
    exact (finite_section_commute F ζ hζ c a).eq.symm
  simpa only [hg,originalUpper,RestrictedTensorSimple.stageInclusion] using he a ha
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.UpperDifferentialWords
section






noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPMsGreenFlux KPMsGreenFlux.IntrinsicAveraging KPSmoothActualFlowData
open KPContActualSphericalRightFieldIdentification KPMsClearedTruncationL2.NativeWordBridge
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
variable {hF : InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
set_option backward.isDefEq.respectTransparency false

theorem originalUpper_word (U : KPMsFixedHaarDisintegration.Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (j : Cusps A)
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : ∀v, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ v f))
    (h : Cover F ζ hζ → ℂ) (hh : ∀g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=h g)
    (w : List (Fin (groupDimension F))) :
    actualRightWord F ζ hζ w (originalUpper R h) =
      originalUpper R (actualRightWord F ζ hζ w h) := by
  have he : h=IntrinsicAveraging.pullback f := (funext hh).symm
  rw [he]
  have hw : actualRightWord F ζ hζ w (IntrinsicAveraging.pullback f) =
      IntrinsicAveraging.pullback (wordDerivative F ζ hζ (w.map (wordIndexEquiv F)) f) := by
    funext g
    exact actualRightWord_eq_wordDerivative F ζ hζ w f g
  rw [hw]
  exact ResidualUpperWordInterchange.upper_word A (KPWildKernelUpperBound.quotientHaar F) j f hf w
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Source.UpperDerivativeAdjoint
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open CurrentRepairedLocalBinding MomentSources KPGlobalTorusFiniteStages
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction
open KPContActualSphericalRightFieldIdentification CurrentComplexBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : SecondCountableTopology compactSubgroup := by
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology ComplexGL2 := Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology ComplexPGL2 :=
    inferInstanceAs (SecondCountableTopology (ComplexGL2 ⧸ Subgroup.center _))
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C) (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C)
include N in
theorem compact_source_upper_derivative_adjoint
    (ρ : Measure ComplexSU2) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (ν : InfinitePlace F → Measure compactSubgroup) [∀i,IsProbabilityMeasure (ν i)] [∀i,(ν i).IsHaarMeasure]
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (x : Core) (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (w : List (Fin (groupDimension F))) :
    (∫k,t.val.val (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) *
      star (actualRightWord F ζ hζ w.reverse (originalUpper R (LiteralSource.coreResidue R P C x))
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val)) ∂dk) =
    (-1 : ℂ)^w.length * (∫k,actualRightWord F ζ hζ w t.val.val
      (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) *
      star (originalUpper R (LiteralSource.coreResidue R P C x)
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val)) ∂dk) := by
  have hms : KPMsGreenConstantFlux.instMeasurableSpaceK F =
      (MeasurableSpace.pi : MeasurableSpace (InfinitePlace F → compactSubgroup)) :=
    (@BorelSpace.measurable_eq (InfinitePlace F → compactSubgroup) _
      MeasurableSpace.pi (Pi.borelSpace)).symm
  revert dk
  rw [hms]
  intro dk hdk hhaar
  obtain ⟨n,d,f,ht⟩ := source_compact_word_expansion F ζ hζ t c
  obtain ⟨m,e,g,hx⟩ := upper_compact_word_expansion R N P C  x c
  have ht0 := ht []
  have hx0 := hx []
  simp only [actualRightWord, List.map_nil, slotWords, matrixWord] at ht0 hx0
  have hn : negativeParameter = -positiveParameter := by norm_num [negativeParameter,positiveParameter]
  subst_vars
  have H := finiteCompact_word_adjoint ρ dk ν positiveParameter (w.map (matrixLetter F)) d e f g
  simp only [List.length_map, ←List.map_reverse] at H
  simp_rw [ht w,hx0]
  simp_rw [ht0,hx w.reverse]
  have hs : (-1 : ℂ)^w.length * (-1 : ℂ)^w.length = 1 := by
    rw [←mul_pow]; norm_num
  calc
    _ = ((-1 : ℂ)^w.length * (-1 : ℂ)^w.length) * _ := by rw [hs,one_mul]
    _ = _ := by rw [mul_assoc,←H]
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Source.UpperWordAdjoint
section







noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open CurrentRepairedLocalBinding MomentSources KPGlobalTorusFiniteStages
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction
open KPContActualSphericalRightFieldIdentification CurrentComplexBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C) (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C)
include N in
theorem compact_source_upper_word_adjoint
    (ρ : Measure ComplexSU2) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (ν : InfinitePlace F → Measure compactSubgroup) [∀i,IsProbabilityMeasure (ν i)] [∀i,(ν i).IsHaarMeasure]
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (x : Core) (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    {hF : InfinitePlace.nrRealPlaces F = 0}
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (j : KPMsGreenFlux.Cusps A)
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : ∀v, KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ (KPSmoothActualFlowData.wordDerivative F ζ hζ v f))
    (hfx : ∀g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=LiteralSource.coreResidue R P C x g)
    (w : List (Fin (groupDimension F))) :
    (∫k,t.val.val (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) *
      star (originalUpper R (actualRightWord F ζ hζ w.reverse (LiteralSource.coreResidue R P C x))
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val)) ∂dk) =
    (-1 : ℂ)^w.length * (∫k,actualRightWord F ζ hζ w t.val.val
      (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) *
      star (originalUpper R (LiteralSource.coreResidue R P C x)
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val)) ∂dk) := by
  have H := compact_source_upper_derivative_adjoint R N P C  ρ dk ν t x c w
  rw [originalUpper_word R U A j f hf _ hfx] at H
  exact H
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Source.UpperWordHaarAdjoint
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open CurrentRepairedLocalBinding MomentSources KPGlobalTorusFiniteStages
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPGlobalResidualConstruction
open KPContActualSphericalRightFieldIdentification CurrentComplexBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C) (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C)
local instance : CompactSpace ComplexSU2 := by
  apply isCompact_iff_compactSpace.mp
  convert complexSU2_isCompact using 1
  exact Subtype.range_coe.symm
local instance : CompactSpace compactSubgroup := isCompact_iff_compactSpace.mp compactSubgroup_isCompact
include N in
theorem compact_source_upper_word_adjoint_haar
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (x : Core) (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    {hF : InfinitePlace.nrRealPlaces F = 0}
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (j : KPMsGreenFlux.Cusps A)
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : ∀v, KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ (KPSmoothActualFlowData.wordDerivative F ζ hζ v f))
    (hfx : ∀g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=LiteralSource.coreResidue R P C x g)
    (w : List (Fin (groupDimension F))) :
    (∫k,t.val.val (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) *
      star (originalUpper R (actualRightWord F ζ hζ w.reverse (LiteralSource.coreResidue R P C x))
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val)) ∂dk) =
    (-1 : ℂ)^w.length * (∫k,actualRightWord F ζ hζ w t.val.val
      (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val) *
      star (originalUpper R (LiteralSource.coreResidue R P C x)
        (KPMsGreenFlux.compactInsertion F ζ hζ k*c.val)) ∂dk) := by
  let Kρ : TopologicalSpace.PositiveCompacts ComplexSU2 := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  let Kν : TopologicalSpace.PositiveCompacts compactSubgroup := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  let ρ := Measure.haarMeasure Kρ
  let ν := Measure.haarMeasure Kν
  letI : IsProbabilityMeasure ρ := ⟨Measure.haarMeasure_self⟩
  letI : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  exact compact_source_upper_word_adjoint R N P C  ρ dk (fun _=>ν) t x c U A j f hf hfx w
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CasimirMatrixTranslation
section






noncomputable section
open scoped Classical Matrix.Norms.Elementwise Topology
namespace DedekindZetaZeroFree.FourierContinuation.ResidualMatrixTranslation
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming matrixLeftDerivative → matrixLeftDerivative
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming rightOmega → rightOmega
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming leftOmega → leftOmega
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming matrix_omega_left_right → matrix_omega_left_right
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
private theorem left_translate (X k : Matrix (Fin 2) (Fin 2) ℂ)
    (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ) :
    matrixLeftDerivative X (fun a => f (a*k)) = fun a => matrixLeftDerivative X f (a*k) := by
  funext a
  simp only [matrixLeftDerivative,Matrix.mul_assoc]

theorem matrix_casimir_right_translate
    (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (O : Set (Matrix (Fin 2) (Fin 2) ℂ)) (hO : IsOpen O)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    (g k : KPCplxCharacterHaar.ComplexGL2) (hg : g.val*k.val ∈ O) :
    rightOmega (fun a => f (a*k.val)) g.val = rightOmega f (g.val*k.val) := by
  let V := (fun a : Matrix (Fin 2) (Fin 2) ℂ => a*k.val) ⁻¹' O
  have hv : IsOpen V := hO.preimage (by fun_prop)
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun a : Matrix (Fin 2) (Fin 2) ℂ => a*k.val) := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    simp only [Matrix.mul_apply]
    fun_prop
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun a => f (a*k.val)) V :=
    hf.comp hm.contDiffOn (fun _ h => h)
  rw [matrix_omega_left_right _ hv hs g hg]
  have hr := matrix_omega_left_right f hO hf (g*k) hg
  change rightOmega f (g.val*k.val) = leftOmega f (g.val*k.val) at hr
  rw [hr]
  simp only [leftOmega,left_translate]

end DedekindZetaZeroFree.FourierContinuation.ResidualMatrixTranslation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.KernelMean
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContActualCutoffSmoothDescent
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "V" => level F ζ hζ C R P H U
local notation "A" => H.atlas V
local notation "D" => H.disintegration V
local notation "CS" => KPMsFixedHaarDisintegration.CrossSection A
local notation "X" => Covered F ζ hζ C R P H U
local instance : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _

 theorem kernel_pairing_eq_mean
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ V R P H T)
    (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)
    (u : SmoothSections F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ Ω)
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ V → ℂ) (ha : Measurable a)
    (he : ∀ v : X, a (q F ζ hζ V v) =
      star (scalar F ζ hζ C R P H U u v) * scalar F ζ hζ C R P H U (source.descent.commutator s) v)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (r : Set.Ioi Y) (ht : B.τ < KPMsFixedHaarDisintegration.logHeight (F := F) r.val)
    (j : KPMsFixedHaarDisintegration.CuspIndex A) (b : KPCuspCharts.Shape F) :
    (∫ x, a ((H.disintegration V).chart Y hY (x,r)) ∂(H.disintegration V).unipotent ⟨j,QuotientAddGroup.mk b⟩) = (KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
      (χ j).toFun s (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) *
      (KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U j ι s (f s)
        (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
        (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩)).val 0) *
    star (∫ q, IncomingFiberOrthogonality.frameFiber F ζ hζ C R P H U j u
      (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
        (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩) (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) q
      ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U j) := by
  obtain ⟨dn,hhaar,hprob,hmap⟩ := (H.disintegration V).fiber_formula j b
  let L := (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U j).L
  let K := KPCuspGenuineMonodromy.kernelLattice
    (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U j)
    (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U j)
    (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U j)
  let μ := KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U j
  let := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U j).compact
  let := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U j
  let := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U j
  let := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U j
  let G := KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U j
  let : MeasurableSpace (KPCuspCharts.CrossQuotient F
    (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U j)) := borel _
  let : BorelSpace (KPCuspCharts.CrossQuotient F
    (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U j)) := ⟨rfl⟩
  obtain ⟨hdisc,_⟩ := G.lattice
  let : DiscreteTopology (KPCuspCharts.translationLattice F L) := hdisc
  let : IsClosed (KPCuspCharts.translationLattice F L : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  let : BorelSpace (KPCuspCharts.Torus F L) := QuotientAddGroup.borelSpace
  let : CompactSpace (KPCuspCharts.Torus F L) := G.compact_torus
  let := hhaar
  let := hprob
  let π := Transport.horizontalTorusMap F K L
    (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U j).kernel_le
  have hπ : Measure.map π μ = dn :=
    Transport.horizontalTorusMap_probabilityHaar F K L _ μ dn
  have hf : Measurable (fun z : KPCuspCharts.Torus F L =>
      a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (z,b)⟩,r))) :=
    ha.comp ((H.disintegration V).measurable_chart Y hY |>.comp
      (((continuous_sigmaMk (i := j)).measurable.comp (G.atlas.continuous_lift.measurable.comp
        (measurable_id.prodMk measurable_const))).prodMk measurable_const))
  rw [hmap, integral_map]
  · rw [← hπ, integral_map (Transport.horizontalTorusMap_continuous F K L _).measurable.aemeasurable hf.aestronglyMeasurable]
    have hval (q : KPCuspCharts.Torus F K) :
      a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (π q,b)⟩,r)) =
        star (IncomingFiberOrthogonality.frameFiber F ζ hζ C R P H U j u
          (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
            (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩)
          (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) q) *
        IncomingFiberOrthogonality.frameFiber F ζ hζ C R P H U j (source.descent.commutator s)
          (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
            (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩)
          (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) q := by
      induction q using Quotient.inductionOn with | h x =>
        change a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (QuotientAddGroup.mk x,b)⟩,r)) = _
        rw [G.atlas.lift_formula]
        rw [chart_pairing F ζ hζ C R P H U u (source.descent.commutator s) a he]
        rw [IncomingFiberOrthogonality.frameFiber_mk,IncomingFiberOrthogonality.frameFiber_mk]
    change (∫ x, a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (π x,b)⟩,r)) ∂μ) = _
    simp_rw [hval]
    simp_rw [IncomingFiberOrthogonality.commutator_frameFiber_eq_constant
      F ζ hζ C R P H U j ι B Ω f χ source s hs (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
        (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩) (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) ht]
    rw [integral_mul_const, mul_comm]
    congr 1
    exact integral_conj
  · exact ((continuous_sigmaMk (i := j)).measurable.comp (G.atlas.continuous_lift.measurable.comp
      (measurable_id.prodMk measurable_const))).aemeasurable
  · exact (ha.comp ((H.disintegration V).measurable_chart Y hY |>.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable

 theorem kernel_pairing_eq_upper
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ V R P H T)
    (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)
    (u : SmoothSections F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ Ω)
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ V → ℂ) (ha : Measurable a)
    (he : ∀ v : X, a (q F ζ hζ V v) =
      star (scalar F ζ hζ C R P H U u v) * scalar F ζ hζ C R P H U (source.descent.commutator s) v)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (r : Set.Ioi Y) (ht : B.τ < KPMsFixedHaarDisintegration.logHeight (F := F) r.val)
    (j : KPMsFixedHaarDisintegration.CuspIndex A) (b : KPCuspCharts.Shape F) :
    (∫ x, a ((H.disintegration V).chart Y hY (x,r)) ∂(H.disintegration V).unipotent ⟨j,QuotientAddGroup.mk b⟩) = (KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
      (χ j).toFun s (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) *
      (KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U j ι s (f s)
        (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
        (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩)).val 0) *
    star (upperConstantTerm F ζ hζ
      (KPWildKernelUpperBound.quotientHaar F)
      (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ
        (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U) R P H u.val)
      (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U j
        (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) 0 (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
        (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩) 1)) := by
  rw [kernel_pairing_eq_mean F ζ hζ C R P H U ι B Ω f χ source u s hs a ha he Y hY r ht j b]
  rw [DedekindZetaZeroFree.FourierContinuation.ResidualCuspBoundary.section_kernel_period_eq_literal]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.IncomingCoefficientVanishing
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContFlatCuspIncomingEvaluation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (j : Cusps F ζ hζ C R P H U)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
theorem incoming_zero_scalar (v : S) (t : ℝ) (shape : KPCuspCharts.Shape F) :
    (W F ζ hζ C R P H U j ι 0 v t shape).val 0 =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) 0 t *
      (zeroProjection F ζ hζ C R P H U j
        (sheetEvaluation F ζ hζ C R P H U j ι 0 v)).val 0 := by
  rw [incoming_formula F ζ hζ C R P H U j ι 0 (by
    norm_num [KPContinuation.spectralDomain]
    skip) v t shape, b_formula]
  rfl

end DedekindZetaZeroFree.KPContFlatCuspIncomingEvaluation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.AngularRadialCancellation
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsFixedHaarDisintegration
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : SphericalTransport F ζ hζ)
variable (H : AllLevels F ζ hζ R P)
variable (U : Level F ζ hζ)
theorem actual_angular_radial_cancellation {T : ℝ}
    (χ : CuspIndex (H.atlas U) → KPCutoffSource.SmoothCuspCutoff T)
    (τ : ℝ) (hτ : τ < T) (c : CuspIndex (H.atlas U) → ℂ) :
    (((H.disintegration U).beta Set.univ).toReal : ℂ) *
      (∫ r : ℝ in Set.Ioi (Real.exp (2*(Module.finrank ℚ F / 2:ℕ)*τ)),
        ∫ω : Omega (H.atlas U), c ω.1 * ((r:ℂ) *
          KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
            (χ ω.1).toFun 0 (Real.log r/(2*(Module.finrank ℚ F / 2:ℕ))))
          ∂probability (H.atlas U) (H.disintegration U).beta ∂radialMeasure) =
    (-(4:ℂ)*(Module.finrank ℚ F / 2:ℕ)/3) *
      ((((H.disintegration U).beta Set.univ).toReal : ℂ) *
        ∫ω : Omega (H.atlas U), c ω.1 ∂probability (H.atlas U) (H.disintegration U).beta) := by
  let : MeasurableSpace (CuspIndex (H.atlas U)) := borel _
  let : BorelSpace (CuspIndex (H.atlas U)) := ⟨rfl⟩
  let := (H.disintegration U).probability_mass
  have hp : Measurable (fun ω : Omega (H.atlas U) => ω.1) :=
    (continuous_def.mpr (fun s _ => isOpen_sigma_fst_preimage s)).measurable
  have hd : 0 < Module.finrank ℚ F / 2 := by
    rw [← (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1]
    exact (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2
  rw [KPCutoffSource.angular_radial_cancellation _ _ hp _ hd χ τ hτ c]
  ring

end DedekindZetaZeroFree.KPMsFixedHaarDisintegration

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.SourceBoundary
section









noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPContFlatCuspIncomingEvaluation KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F R.A.zeta12 R.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F R.A.zeta12 R.A.primitive_zeta12)
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    BorelSpace K := ⟨rfl⟩

local notation "V" => KPContActualAllCuspSource.level F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
local notation "A" => H.atlas V
local notation "Ω" => KPMsFixedHaarDisintegration.Omega A
local notation "d" => (Module.finrank ℚ F / 2 : ℕ)

open KPGlobalResidualConstruction.SourceCuspidalOrthogonality
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContActualCutoffSmoothDescent
theorem actual_source_pairing_boundary
    (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12))
    (hK : IsCompact (K : Set (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)))
    (ν : Measure K) [IsFiniteMeasure ν]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    (ι : Q →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F R.A.zeta12 R.A.primitive_zeta12 U)

    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C))
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F R.A.zeta12 R.A.primitive_zeta12
      V Haar Transport H T)
    (O : Set ℂ) (f : ℂ → Q) (h0 : (0:ℂ) ∈ O)
    (χ : KPContFlatCuspIncomingEvaluation.Cusps F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U →
      KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F R.A.zeta12 R.A.primitive_zeta12
      D Haar Transport H U ι B O f χ)
    (u : SmoothSections F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U)
    (uH : KPContActualAllCuspSource.Sector F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U)
    (huH : ((uH.val : KPContSectorClosedLpSubspace.CoveredL2 F R.A.zeta12 R.A.primitive_zeta12 Haar V) :
      Covered F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U]
        scalar F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U u)
    (hpin : KPContActualCommonDiskRightHolomorphy.lift F R.A.zeta12 R.A.primitive_zeta12
      (atlasLevel F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U) Haar Transport H u.val =
      ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x)) :
    inner ℂ uH (source.h 0) =
    (-(4:ℂ)*d/3) * ((((H.disintegration V).beta Set.univ).toReal : ℂ) *
      ∫ω : Ω,
        (zeroProjection F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1
          (sheetEvaluation F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1 ι 0 (f 0))).val 0 *
        star (upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12
          (KPWildKernelUpperBound.quotientHaar F)
          (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x))
          (finiteRepresentative F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1 1).val) ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta) := by
  let c : KPContFlatCuspIncomingEvaluation.Cusps F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U → ℂ := fun j =>
    (zeroProjection F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j
      (sheetEvaluation F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j ι 0 (f 0))).val 0 *
    star (upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12
      (KPWildKernelUpperBound.quotientHaar F)
      (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x))
      (finiteRepresentative F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j 1).val)
  obtain ⟨Y,hY,a,hYe,ha,he,hi⟩ := Bridge.source_pairing_cusp_disintegration_exact
    F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ι B O f χ source u uH huH 0 h0
  rw [hi]
  have hdim : KPCuspLogShape.dimension F = d :=
    (KPArch.complex_places_of_primitive_twelfth_root F R.A.zeta12 R.A.primitive_zeta12).2.1
  have hd : 0 < d := by
    rw [← hdim]
    exact KPCuspCharts.positive_dimension F H.totallyComplex
  have hrad (r : Set.Ioi Y) :
    (∫ω : Ω, ∫z, a ((H.disintegration V).chart Y hY (z,r))
      ∂(H.disintegration V).unipotent ω
      ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta) =
    ∫ω : Ω, c ω.1 * ((r.val:ℂ) *
      KPCutoffSource.incomingCommutatorMultiplier d (χ ω.1).toFun 0 (Real.log r.val/(2*d)))
      ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta := by
    apply integral_congr_ae
    filter_upwards [] with ω
    rcases ω with ⟨j,b⟩
    induction b using Quotient.inductionOn with | h b =>
      have ht : B.τ < KPMsFixedHaarDisintegration.logHeight (F:=F) r.val := by
        have hh := Real.log_lt_log (Real.exp_pos _) (show Real.exp (2*(d:ℝ)*B.τ) < r.val by
          simpa only [hYe,hdim,Set.mem_Ioi] using r.property)
        rw [Real.log_exp] at hh
        dsimp [KPMsFixedHaarDisintegration.logHeight]
        rw [hdim]
        apply (lt_div_iff₀ (by positivity)).mpr
        nlinarith
      rw [Bridge.kernel_pairing_eq_upper F R.A.zeta12 R.A.primitive_zeta12
        D Haar Transport H U ι B O f χ source u 0 h0 a ha he Y hY r ht j b, hpin]
      simp only [incoming_zero_scalar,
        coreResidue_average_upper_cusp_height R P C D Haar Transport H U K hK ν]
      have hprod := KPCutoffSource.incoming_outgoing_radial_density d hd r.val
        (lt_trans hY.1 r.property)
      simp only [KPMsFixedHaarDisintegration.logHeight,hdim,star_mul]
      dsimp only [c]
      linear_combination
        (KPCutoffSource.incomingCommutatorMultiplier d (χ j).toFun 0 (Real.log r.val/(2*d)) *
          (zeroProjection F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j
            (sheetEvaluation F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j ι 0 (f 0))).val 0 *
          star (upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12
            (KPWildKernelUpperBound.quotientHaar F)
            (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x))
            (finiteRepresentative F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j 1).val)) * hprod
  simp_rw [hrad]
  unfold KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport.cuspRadial
  have hs := integral_subtype_comap
    (μ := KPMsFixedHaarDisintegration.radialMeasure) (s := Set.Ioi Y)
    measurableSet_Ioi (fun r : ℝ => ∫ω : Ω, c ω.1 *
      ((r:ℂ)*KPCutoffSource.incomingCommutatorMultiplier d (χ ω.1).toFun 0
        (Real.log r/(2*d)))
      ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta)
  rw [hs]
  have hYe2 : Y = Real.exp (2*(d:ℝ)*B.τ) := by simpa only [hdim] using hYe
  rw [hYe2]
  exact KPMsFixedHaarDisintegration.actual_angular_radial_cancellation F R.A.zeta12
    R.A.primitive_zeta12 Haar Transport H V χ B.τ B.below_cutoff c

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.ResidueBoundary
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPContFlatCuspIncomingEvaluation KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F R.A.zeta12 R.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F R.A.zeta12 R.A.primitive_zeta12)
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    BorelSpace K := ⟨rfl⟩

local notation "V" => KPContActualAllCuspSource.level F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
local notation "A" => H.atlas V
local notation "Ω" => KPMsFixedHaarDisintegration.Omega A
local notation "d" => (Module.finrank ℚ F / 2 : ℕ)

open KPGlobalResidualConstruction.SourceCuspidalOrthogonality
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContActualCutoffSmoothDescent
theorem actual_retained_residue_boundary
    (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12))
    (hK : IsCompact (K : Set (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)))
    (ν : Measure K) [IsFiniteMeasure ν]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    (ι : Q →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F R.A.zeta12 R.A.primitive_zeta12 U)

    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C))
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F R.A.zeta12 R.A.primitive_zeta12
      V Haar Transport H T)
    (f : ℂ → Q) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (hι : Function.Injective ι)
    (χ : KPContFlatCuspIncomingEvaluation.Cusps F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U →
      KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F R.A.zeta12 R.A.primitive_zeta12
      D Haar Transport H U ι B KPContinuation.spectralDomain f χ)
    (realization : KPContActualFixedSectorRealization.LevelRealization F R.A.zeta12
      R.A.primitive_zeta12 V Haar Transport H)
    (r : ℝ) (hr : 0 < r) (hb : Metric.ball (0:ℂ) r ⊆ KPContinuation.spectralDomain)
    (w : ℂ → KPContActualAllCuspSource.Sector F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U)
    (hw : DifferentiableOn ℂ w (Metric.ball 0 r))
    (he : ∀s ∈ Metric.ball 0 r, s ≠ 0 → w s = s •
      KPContActualHilbertSimpleGerms.v F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
        Haar.adelicHaar Haar.adelic_isHaar rfl realization ι B
        KPContinuation.spectralDomain f χ source s)
    (u : SmoothSections F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U)
    (uH : KPContActualAllCuspSource.Sector F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U)
    (huH : ((uH.val : KPContSectorClosedLpSubspace.CoveredL2 F R.A.zeta12 R.A.primitive_zeta12 Haar V) :
      Covered F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U]
        scalar F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U u)
    (heigen : (uH, KPContinuation.spectralCoordinate (d:ℤ) 0 • uH) ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F R.A.zeta12 R.A.primitive_zeta12
        V Haar Transport H Haar.adelicHaar Haar.adelic_isHaar rfl realization).graph)
    (hpin : KPContActualCommonDiskRightHolomorphy.lift F R.A.zeta12 R.A.primitive_zeta12
      (atlasLevel F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U) Haar Transport H u.val =
      ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x)) :
    inner ℂ uH (w 0) =
    ((((H.disintegration V).beta Set.univ).toReal : ℂ) *
      ∫ω : Ω,
        (zeroProjection F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1
          (sheetEvaluation F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1 ι 0 (f 0))).val 0 *
        star (upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12
          (KPWildKernelUpperBound.quotientHaar F)
          (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x))
          (finiteRepresentative F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1 1).val) ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta) := by
  have h0 : (0:ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have hs := actual_source_pairing_boundary R P C D Haar Transport H U K hK ν ι x
    B KPContinuation.spectralDomain f h0 χ source u uH huH hpin
  have hrp := ResidualHilbertCenters.actual_cleared_center_source_eigentest_pairing
    F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
    realization ι hι f hf B χ source r hr hb w hw he uH heigen
  have hd : 0 < d := by
    rw [← (KPArch.complex_places_of_primitive_twelfth_root F R.A.zeta12 R.A.primitive_zeta12).2.1]
    exact (KPArch.complex_places_of_primitive_twelfth_root F R.A.zeta12 R.A.primitive_zeta12).2.2
  have hd' : (0:ℤ) < (d:ℤ) := by exact_mod_cast hd
  obtain ⟨hder,hne⟩ := KPContinuation.spectralCoordinate_deriv_zero (d:ℤ) hd'
  rw [hder] at hrp
  simp only [Int.cast_natCast] at hrp
  have hn : (-(4:ℂ)*(d:ℂ)/3) ≠ 0 := by
    rw [hder] at hne
    simpa only [Int.cast_natCast] using hne
  exact mul_left_cancel₀ hn (hrp.symm.trans hs)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.HilbertBoundaryCenters
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPContFlatCuspIncomingEvaluation KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F R.A.zeta12 R.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F R.A.zeta12 R.A.primitive_zeta12)
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    BorelSpace K := ⟨rfl⟩

local notation "V" => KPContActualAllCuspSource.level F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
local notation "A" => H.atlas V
local notation "Ω" => KPMsFixedHaarDisintegration.Omega A
local notation "d" => (Module.finrank ℚ F / 2 : ℕ)

open KPGlobalResidualConstruction.SourceCuspidalOrthogonality
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContActualCutoffSmoothDescent
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
open ResidualHilbertCenters
def SphericalBoundaryProperty
    (v : KPContActualSphericalFlatStage.Stage F R.A.zeta12 R.A.primitive_zeta12 U)
    (z : KPContActualAllCuspSource.Sector F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U) : Prop :=
  ∀ (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12))
    (hK : IsCompact (K : Set (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)))
    (ν : Measure K) [IsFiniteMeasure ν]
    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C)),
  ∀ (u : SmoothSections F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U)
    (uH : KPContActualAllCuspSource.Sector F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U)
    (huH : ((uH.val : KPContSectorClosedLpSubspace.CoveredL2 F R.A.zeta12 R.A.primitive_zeta12 Haar V) :
      Covered F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U]
        scalar F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U u)
    (heigen : (uH, KPContinuation.spectralCoordinate (d:ℤ) 0 • uH) ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F R.A.zeta12 R.A.primitive_zeta12
        V Haar Transport H Haar.adelicHaar Haar.adelic_isHaar rfl canonicalRealization).graph)
    (hpin : KPContActualCommonDiskRightHolomorphy.lift F R.A.zeta12 R.A.primitive_zeta12
      (atlasLevel F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U) Haar Transport H u.val =
      ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x)),
    inner ℂ uH z =
    ((((H.disintegration V).beta Set.univ).toReal : ℂ) *
      ∫ω : Ω,
        (zeroProjection F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1
          (sheetEvaluation F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1 (LinearMap.toSpanSingleton ℂ _ v) 0 (1:ℂ))).val 0 *
        star (upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12
          (KPWildKernelUpperBound.quotientHaar F)
          (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x))
          (finiteRepresentative F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ω.1 1).val) ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta)

local notation "level" => V
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F R.A.zeta12 R.A.primitive_zeta12
theorem spherical_scalar_hilbert_boundary_centers
    (v : KPContActualSphericalFlatStage.Stage F R.A.zeta12 R.A.primitive_zeta12 U) (hv : v ≠ 0) :
    ∃ Z : ℂ → Smooth,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g : G,
        groupScalar F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U (Z s) g =
          ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F R.A.zeta12 R.A.primitive_zeta12 s v.val).val
              (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out c) * g)) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → Smooth,
            SmoothTaylorData F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U (Metric.ball c r) N ∧
            (∀ s ∈ Metric.ball c r, s ≠ c →
              groupScalar F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U (N s) =
                (s - c) • groupScalar F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U (Z s)) ∧
            (∃ z : KPContActualAllCuspSource.Sector F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U,
              KPContActualSmoothLineGluing.Represents F R.A.zeta12 R.A.primitive_zeta12 level Haar Transport H (N c).val z ∧
              (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • z) ∈
                (sourceLaplacian F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U).graph ∧
              (c = 0 → SphericalBoundaryProperty R P C D Haar Transport H U v z)) ∧
            (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
              F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U (N c) → N c = 0) := by
  let ι : ℂ →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F R.A.zeta12 R.A.primitive_zeta12 U :=
    LinearMap.toSpanSingleton ℂ _ v
  have hι : Function.Injective ι := by
    intro a b hab
    exact (smul_left_injective ℂ (m := v) hv) hab
  let realization : KPContActualFixedSectorRealization.LevelRealization
      F R.A.zeta12 R.A.primitive_zeta12 level Haar Transport H := canonicalRealization
  let T : ℝ := (H.atlas level).threshold + 1
  have hT : (H.atlas level).threshold < T := by dsimp [T]; linarith
  let χ : KPContActualAllCuspSource.Cusps F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U →
      KPCutoffSource.SmoothCuspCutoff T := fun _ => cutoff T
  have hf : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) KPContinuation.spectralDomain :=
    differentiableOn_const _
  obtain ⟨buffer, source, domain, W, hW, ⟨formula⟩⟩ :=
    kp_cont_actual_chamber_formula_equality F R.A.zeta12 R.A.primitive_zeta12 D Haar.adelicHaar Haar.adelic_isHaar Haar rfl
      Transport H U realization ι hι (fun _ => 1) hf T hT χ
  let Z : ℂ → Smooth := E F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U KPContinuation.spectralDomain
    (KPContActualHilbertSimpleGerms.Sigma F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
      Haar.adelicHaar Haar.adelic_isHaar rfl realization KPContinuation.spectralDomain)
    source.descent.cutoff W
  refine ⟨Z, ?_, ?_⟩
  · intro s hs g
    rw [formula.group_equal s hs g]
    unfold KPContActualChamberNormalSeries.E
    congr 1
    funext q
    unfold KPContActualChamberNormalSeries.term KPContActualSphericalFlatStage.L
      KPContFlatCommonLevelKernel.L
    simp [ι, lift_eq]
  · have hStage := stageConclusions F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U ι hι
    have hHilb := kp_cont_actual_hilbert_simple_germs F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
      Haar.adelicHaar Haar.adelic_isHaar rfl realization ι hι hStage
      KPContinuation.spectralDomain KPContinuation.spectralDomain_isOpen Set.Subset.rfl
      (fun _ => 1) hf buffer χ source
    intro c hc
    obtain ⟨r, hr, hb, hi, w, hw, he, _⟩ := hHilb.simple_germs c hc
    obtain ⟨N⟩ := hW.continuation.every_germ c hc r hr hb hi w hw he
    refine ⟨r, hr, hb, numerator F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U source.descent.cutoff c N.W,
      N.numerator_data, N.punctured_group, ?_, ?_⟩
    · refine ⟨w c, ?_, ?_, ?_⟩
      · simpa only [numerator_at_center] using N.represents c (Metric.mem_ball_self hr)
      · let Δ := sourceLaplacian F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
        let a := KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)
        let v := KPContActualHilbertSimpleGerms.v F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
          Haar.adelicHaar Haar.adelic_isHaar rfl realization ι buffer
          KPContinuation.spectralDomain (fun _ => 1) χ source
        have hD := (kp_cont_actual_sector_friedrichs_synthesis F R.A.zeta12 R.A.primitive_zeta12
          Haar.adelicHaar Haar.adelic_isHaar level Haar rfl Transport H realization).laplacian_closed
        have hh : ContinuousAt source.h c :=
          source.hilbert_holomorphic.continuousOn.continuousAt
            (KPContinuation.spectralDomain_isOpen.mem_nhds hc)
        have hwc : ContinuousAt w c :=
          hw.continuousOn.continuousAt (Metric.ball_mem_nhds c hr)
        have ha : ContinuousAt a c :=
          (KPContinuation.spectralCoordinate_hasDerivAt ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c).continuousAt
        apply closed_cleared_center_eigen Δ hD a v source.h w c ha hh hwc
        · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin]
            with s hs hne
          have hn : s ∉ KPContActualHilbertSimpleGerms.Sigma F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U
              Haar.adelicHaar Haar.adelic_isHaar rfl realization KPContinuation.spectralDomain := by
            intro hp
            exact hne (hi ⟨hs, hp⟩)
          exact hHilb.domain_equation s ⟨hb hs, hn⟩
        · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin]
            with s hs hne
          exact he s hs hne
      · intro hc0
        subst c
        intro K hK ν inst x u uH huH heigen hpin
        exact actual_retained_residue_boundary R P C D Haar Transport H U K hK ν ι x
          buffer (fun _ => 1) hf hι χ source realization r hr hb w hw
          (by simpa only [sub_zero] using he) u uH huH heigen hpin
    · intro hmean
      have hmean' : KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
          F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U (N.W c) := by
        simpa only [numerator_at_center] using hmean
      have hz := KPGlobalResidualConstruction.CommonSphericalDisk.CuspidalCancellation.smooth_center_eq_zero
        F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U realization ι hι (fun _ => 1) hf buffer χ source
        W c hc r hr hb hi w hw he N hmean'
      simpa only [numerator_at_center] using hz

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.BoundaryBetaProjection
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalBoundaryBeta
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
open KPContFlatCuspIncomingEvaluation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "V" => atlasLevel F ζ hζ C R P H U
local notation "A" => H.atlas V
local notation "β" => (H.disintegration V).beta
local notation "Ω" => KPMsFixedHaarDisintegration.Omega A

theorem mass_probability (f : Ω → ℂ) :
    ((β Set.univ).toReal : ℂ) *
      (∫ω, f ω ∂KPMsFixedHaarDisintegration.probability A β) = ∫ω,f ω ∂β := by
  let := (H.disintegration V).finite_beta
  have hm : (β Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(H.disintegration V).positive_beta,measure_ne_top β Set.univ⟩
  rw [KPMsFixedHaarDisintegration.probability,integral_smul_measure,ENNReal.toReal_inv]
  change ((β Set.univ).toReal : ℂ) * (((β Set.univ).toReal)⁻¹ : ℝ) • (∫ω,f ω ∂β) = _
  simp only [Complex.real_smul,Complex.ofReal_inv]
  rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm),one_mul]

theorem projected_boundary_eq_beta
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (b : Cusps F ζ hζ C R P H U → ℂ) :
    ((β Set.univ).toReal : ℂ) *
      (∫ω : Ω,
        (zeroProjection F ζ hζ C R P H U ω.1
          (sheetEvaluation F ζ hζ C R P H U ω.1
            (LinearMap.toSpanSingleton ℂ _ v) 0 (1:ℂ))).val 0 * star (b ω.1)
        ∂KPMsFixedHaarDisintegration.probability A β) =
      ∫ω : Ω, (KPContFlatSourceRecipe.flatR F ζ hζ 0 v.val).val
        (finiteRepresentative F ζ hζ C R P H U ω.1 1).val * star (b ω.1) ∂β := by
  rw [mass_probability]
  apply integral_congr_ae
  filter_upwards with ω
  rw [ResidualIncomingProjection.projected_sheet_evaluation F ζ hζ C R P H U ω.1
    (LinearMap.toSpanSingleton ℂ _ v) 0 (by norm_num [KPContinuation.spectralDomain]) (1:ℂ)]
  congr 1
  change KPContFlatCommonLevelKernel.L F ζ hζ U (LinearMap.toSpanSingleton ℂ _ v) 0 1 _ = _
  simp [KPContFlatCommonLevelKernel.L_formula,KPContFlatSourceRecipe.flatR_formula]
end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalBoundaryBeta

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.BoundaryCenters
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_second_word → native_second_word
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming nativeIndex → nativeIndex
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {SS : SArithmeticData F} {η : RayClassCharacter F SS.modulus}
variable (AR : PrincipalMellin.ActualRecipe SS η)
variable (AP : KPGlobalTorusFiniteStages.CompatibleModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (AC : KPGlobalTorusFiniteStages.LocalFiberData F AR.A.zeta12 AR.A.primitive_zeta12 AP)
local notation "G" => KPGlobalTorusFunctionData.G F AR.A.zeta12 AR.A.primitive_zeta12
variable (D : KPGlobalTorusInducingPlan.ModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F AR.A.zeta12 AR.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F AR.A.zeta12 AR.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F AR.A.zeta12 AR.A.primitive_zeta12)
local notation "level" => KPContActualAllCuspSource.level F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U

theorem spherical_scalar_native_boundary_centers
    (v : KPContActualSphericalFlatStage.Stage F AR.A.zeta12 AR.A.primitive_zeta12 U) (hv : v ≠ 0) :
    ∃ Z : ℂ → Smooth,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g : G,
        groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (Z s) g =
          ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F AR.A.zeta12 AR.A.primitive_zeta12 s v.val).val
              (KPLiteralRaw.rationalLift F AR.A.zeta12 AR.A.primitive_zeta12 (Quotient.out c) * g)) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → Smooth,
            SmoothTaylorData F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (Metric.ball c r) N ∧
            (∀ s ∈ Metric.ball c r, s ≠ c →
              groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (N s) =
                (s - c) • groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (Z s)) ∧
            (∃ z : KPContActualAllCuspSource.Sector F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U,
              KPContActualSmoothLineGluing.Represents F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H (N c).val z ∧
              (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • z) ∈
                (ResidualHilbertCenters.sourceLaplacian F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U).graph ∧
              (c = 0 → LiteralSource.SphericalBoundaryProperty AR AP AC D Haar Transport H U v z)) ∧
            (∀ g : G, KPMsGreenFlux.casimir F AR.A.zeta12 AR.A.primitive_zeta12
              (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (N c)) g =
              KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) c *
                groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (N c) g) ∧
            (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
              F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (N c) → N c = 0) := by
  obtain ⟨Z, hch, hl⟩ := LiteralSource.spherical_scalar_hilbert_boundary_centers
    AR AP AC D Haar Transport H U v hv
  let A : ℂ → G → ℂ := fun s => groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (Z s)
  have hm (w) (g) : MeromorphicOn (fun s => actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w (A s) g)
      KPContinuation.spectralDomain := by
    apply actual_word_meromorphic F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U A _ w g
    intro c hc
    obtain ⟨r, hr, hb, N, hN, he, hz, hcus⟩ := hl c hc
    exact ⟨r, hr, hb, fun s => groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (N s),
      hN.right_holomorphic, he⟩
  refine ⟨Z, hch, ?_⟩
  intro c hc
  obtain ⟨r, hr, hb, N, hN, he, hz, hcus⟩ := hl c hc
  refine ⟨r, hr, hb, N, hN, he, hz, ?_, hcus⟩
  intro g
  apply spherical_numerator_casimir F AR.A.zeta12 AR.A.primitive_zeta12 U v A hm _ c hc r hr
    (fun s => groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (N s)) _ he g
  · intro s hs
    exact funext (hch s hs)
  · intro w g
    exact actual_word_analytic F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Metric.isOpen_ball _
      hN.right_holomorphic w g

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.BetaIntegral
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualNativeBetaBinding
open KPMsNativeOffsetMass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (D : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

theorem finiteRepresentative_one
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (j : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ D R P H U) :
    KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ D R P H U j 1 =
      KPBoundedCuspFrames.actualFiniteRepresentative
        (KPContFlatCuspIncomingEvaluation.atlas F ζ hζ D R P H U) j := by
  simp only [KPContFlatCuspIncomingEvaluation.finiteRepresentative, map_one, one_mul,
    KPBoundedCuspFrames.actualFiniteRepresentative,
    KPContFlatCuspIncomingEvaluation.sigma, map_inv]

theorem native_beta_integral (hU : cofinalLevel F ζ hζ U = U)
    (φ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ) :
    (∫ω, φ (KPBoundedCuspFrames.actualFiniteRepresentative
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) U) ω.1).val
      ∂(nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) U).beta) =
    ∫ω, φ (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ D R P
      (nativeFamily F ζ hζ R P) U ω.1 1).val
      ∂((nativeFamily F ζ hζ R P).disintegration
        (EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U)).beta := by
  have he : (nativeRecipe F ζ hζ R P).atlasLevel (cofinalLevel F ζ hζ U) =
      EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U := by
    rw [hU]
    exact ResidualNativeLevel.atlasLevel_eq F ζ hζ R P (nativeFamily F ζ hζ R P)
      (nativeRecipe F ζ hζ R P) U
  calc
    _ = ∫ω, φ (KPBoundedCuspFrames.actualFiniteRepresentative
          ((nativeFamily F ζ hζ R P).atlas (EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U)) ω.1).val
          ∂((nativeFamily F ζ hζ R P).disintegration
            (EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U)).beta :=
      congrArg (fun L : KPMsFixedHaarDisintegration.Level F ζ hζ =>
        ∫ω, φ (KPBoundedCuspFrames.actualFiniteRepresentative
          ((nativeFamily F ζ hζ R P).atlas L) ω.1).val
          ∂((nativeFamily F ζ hζ R P).disintegration L).beta) he
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [finiteRepresentative_one F ζ hζ D R P U]

end DedekindZetaZeroFree.FourierContinuation.ResidualNativeBetaBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.ScalarWordBoundaryCenters
section






noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {SS : SArithmeticData F} {η : RayClassCharacter F SS.modulus}
variable (AR : PrincipalMellin.ActualRecipe SS η)
variable (AP : KPGlobalTorusFiniteStages.CompatibleModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (AC : KPGlobalTorusFiniteStages.LocalFiberData F AR.A.zeta12 AR.A.primitive_zeta12 AP)
variable (D : KPGlobalTorusInducingPlan.ModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F AR.A.zeta12 AR.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F AR.A.zeta12 AR.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F AR.A.zeta12 AR.A.primitive_zeta12)
local notation "level" => KPContActualAllCuspSource.level F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F AR.A.zeta12 AR.A.primitive_zeta12

open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
theorem spherical_word_scalar_hilbert_boundary_producer
    (v : KPContActualSphericalFlatStage.Stage F AR.A.zeta12 AR.A.primitive_zeta12 U)
    (w : List (Fin (groupDimension F))) :
    ∃ A N : ℂ → G → ℂ,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        A s g = actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F AR.A.zeta12 AR.A.primitive_zeta12 s v.val).val
              (KPLiteralRaw.rationalLift F AR.A.zeta12 AR.A.primitive_zeta12 (Quotient.out c) * h)) g) ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • A s) ∧
        (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball (0 : ℂ) r)) ∧
        (∀ D : GroupChart F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H,
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => N s (D.groupLift x)) (Metric.ball (0 : ℂ) r)) ∧
        ∃ Z : Smooth, ∃ z : KPContActualAllCuspSource.Sector F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U,
          KPContActualSmoothLineGluing.Represents F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H Z.val z ∧
          (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • z) ∈
            (sourceLaplacian F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U).graph ∧
          LiteralSource.SphericalBoundaryProperty AR AP AC D Haar Transport H U v z ∧
          (∀ g : G, KPMsGreenFlux.casimir F AR.A.zeta12 AR.A.primitive_zeta12
            (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z) g =
            KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
              groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z g) ∧
          N 0 = actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z) ∧
          (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
            F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z → Z = 0) := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, 1 / 6, by norm_num,
      KPContinuation.exceptionalBall_subset_spectralDomain, ?_, ?_, ?_, 0, 0, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F AR.A.zeta12 AR.A.primitive_zeta12 s
          (0 : KPContActualSphericalFlatStage.Stage F AR.A.zeta12 AR.A.primitive_zeta12 U).val).val = fun _ => 0 := by
        funext h
        simp
      rw [hz]
      simp only [tsum_zero]
      have hwz : actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w (fun _ => 0) = fun _ => 0 := by
        induction w with
        | nil => rfl
        | cons b w ih =>
          simp only [actualRightWord, ih]
          funext h
          exact deriv_const _ _
      exact (congrFun hwz g).symm
    · intro g s hs
      exact (analyticAt_const (v := (0 : ℂ))).meromorphicAt
    · intro s hs hne
      ext g
      simp
    · intro g s hs
      exact analyticAt_const
    · intro D
      refine ⟨fun s hs => contDiffOn_const, ?_⟩
      intro K hK hKT terms
      exact ⟨fun _ => 0, differentiableOn_const _, fun s hs x => by
        have hz (a : List (Fin (groupDimension F))) :
            KPContRightJets.rightWord D.fields a (fun _ => (0 : ℂ)) = fun _ => 0 := by
          induction a with
          | nil => rfl
          | cons b a ih => simp [KPContRightJets.rightWord, ih]
        simp [KPContRightJets.rightCombination, hz]⟩
    · have hs : (KPContSectorLineL2Isometry.scalarRepresentative F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H
          (0 : Smooth).val).val = 0 := by
        rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
        exact congrArg Subtype.val (LinearEquiv.map_zero
          (KPContSectorScalarLineAlgebra.S F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H).symm)
      refine ⟨hs ▸ (MemLp.zero : MemLp
        (0 : KPContActualAllCuspSource.Covered F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U → ℂ)
        2 (KPContActualAllCuspSource.measure F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U)), ?_⟩
      simp only [hs, MemLp.toLp_zero]
      rfl
    · simpa using (sourceLaplacian F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U).graph.zero_mem
    · intro K hK ν hν x test t hrep heig hpin
      simp [KPContFlatCuspIncomingEvaluation.sheetEvaluation, KPContFlatCommonLevelKernel.L_formula, KPContFlatCuspIncomingEvaluation.zeroProjection, KPContFlatCuspIncomingEvaluation.projectedScalar]
    · intro g
      have hz : groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (0 : Smooth) = 0 := by
        have he := groupScalar_smul F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (0 : ℂ) (0 : Smooth)
        simpa using he
      rw [hz]
      have he := ResidualSphericalGeometry.casimir_smul F AR.A.zeta12 AR.A.primitive_zeta12 (0 : ℂ) (0 : G → ℂ) g
      simpa using he
    · have hz : groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (0 : Smooth) = 0 := by
        have he := groupScalar_smul F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (0 : ℂ) (0 : Smooth)
        simpa using he
      rw [hz]
      change (fun _ => (0 : ℂ)) = actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w (fun _ => 0)
      rw [word_zero]
  · obtain ⟨Z, hch, hlocal⟩ := ResidualSphericalGeometry.spherical_scalar_native_boundary_centers AR AP AC D Haar Transport H U v hv
    let A : ℂ → G → ℂ := fun s => actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w
      (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (Z s))
    have hwordlocal (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain) :
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → G → ℂ,
            (∀ D : GroupChart F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H,
              KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
                (fun s x => N s (D.groupLift x)) (Metric.ball c r)) ∧
            (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
            (∀ s ∈ Metric.ball c r, s ≠ c → N s = (s - c) • A s) ∧
            ∃ Z : Smooth, ∃ z : KPContActualAllCuspSource.Sector F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U,
              KPContActualSmoothLineGluing.Represents F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H Z.val z ∧
              (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • z) ∈
                (sourceLaplacian F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U).graph ∧
              (c = 0 → LiteralSource.SphericalBoundaryProperty AR AP AC D Haar Transport H U v z) ∧
              (∀ g : G, KPMsGreenFlux.casimir F AR.A.zeta12 AR.A.primitive_zeta12
                (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z) g =
                KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) c *
                  groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z g) ∧
              N c = actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z) ∧
              (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
                F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U Z → Z = 0) := by
      obtain ⟨r, hr, hb, N, hN, he, ⟨z, hz, heig, horth⟩, hnative, hcus⟩ := hlocal c hc
      let M : ℂ → G → ℂ := fun s => actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w
        (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (N s))
      have hM (D : GroupChart F AR.A.zeta12 AR.A.primitive_zeta12 level Haar Transport H) :
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => M s (D.groupLift x)) (Metric.ball c r) :=
        actualRightWord_compact_holomorphy D _ _ (hN.right_holomorphic D) w
      refine ⟨r, hr, hb, M, hM,
        scalar_analytic_of_right_holomorphic F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U M _ Metric.isOpen_ball hM, ?_, N c, z, hz, heig, horth, hnative, rfl, hcus⟩
      intro s hs hne
      dsimp [M, A]
      rw [he s hs hne, word_smul]
    have hm (g : G) : MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain := by
      intro c hc
      obtain ⟨r, hr, hb, N, hNj, hNa, he, _⟩ := hwordlocal c hc
      have hcenter : c ∈ Metric.ball c r := Metric.mem_ball_self hr
      have hn := ((hNa g) c hcenter).meromorphicAt
      have hq : MeromorphicAt (fun s => N s g / (s - c)) c :=
        hn.div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hcenter),
        self_mem_nhdsWithin] with s hs hne
      have hsne : s ≠ c := by simpa using hne
      have heq := congrFun (he s hs hsne) g
      change N s g = (s - c) * A s g at heq
      rw [heq]
      exact mul_div_cancel_left₀ (A s g) (sub_ne_zero.mpr hsne)
    have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
      norm_num [KPContinuation.spectralDomain]
    obtain ⟨r, hr, hb, N, hNj, hNa, he, hcent⟩ := hwordlocal 0 hzero
    refine ⟨A, N, ?_, hm, r, hr, hb, ?_, hNa, hNj, ?_⟩
    · intro s hs g
      have hz : groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U (Z s) =
          fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F AR.A.zeta12 AR.A.primitive_zeta12 s v.val).val
              (KPLiteralRaw.rationalLift F AR.A.zeta12 AR.A.primitive_zeta12 (Quotient.out c) * h) :=
        funext (hch s hs)
      exact congrFun (congrArg (actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 w) hz) g
    · simpa only [sub_zero] using he
    · obtain ⟨Z0, z0, hz0, heig0, hboundary0, hnative0, hvalue0, hcus0⟩ := hcent
      exact ⟨Z0, z0, hz0, heig0, hboundary0 rfl, hnative0, hvalue0, hcus0⟩

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.GlobalRefinedBoundaryCenters
section







noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {SS : SArithmeticData F} {η : RayClassCharacter F SS.modulus}
variable (AR : PrincipalMellin.ActualRecipe SS η)
variable (AP : KPGlobalTorusFiniteStages.CompatibleModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (AC : KPGlobalTorusFiniteStages.LocalFiberData F AR.A.zeta12 AR.A.primitive_zeta12 AP)
variable (D : KPGlobalTorusInducingPlan.ModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F AR.A.zeta12 AR.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F AR.A.zeta12 AR.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F AR.A.zeta12 AR.A.primitive_zeta12)
local notation "level" => KPContActualAllCuspSource.level F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F AR.A.zeta12 AR.A.primitive_zeta12

open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming compact_word_holomorphy → compact_word_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming singleton_combination → singleton_combination
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy renaming continuous_of_pieces → continuous_of_pieces
open scoped BigOperators
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming finite_compact_numerator → finite_compact_numerator

theorem finite_literal_global_refined_boundary_centers
    (Jaux : KPGlobalTorusFunctionData.FiniteLevel F AR.A.zeta12 AR.A.primitive_zeta12)
    (K : Subgroup G) (hK : IwasawaCompact F AR.A.zeta12 AR.A.primitive_zeta12 K) (f : Flat F AR.A.zeta12 AR.A.primitive_zeta12 K) :
    ∃ (n : ℕ) (U : Fin n → KPMsRationalCompactCrossPairing.Level F AR.A.zeta12 AR.A.primitive_zeta12)
      (m : Fin n → ℕ)
      (v : ∀ i, Fin (m i) → KPContActualSphericalFlatStage.Stage F AR.A.zeta12 AR.A.primitive_zeta12 (U i))
      (w : ∀ i, Fin (m i) → List (Fin (groupDimension F)))
      (B : ∀ i, Fin (m i) → ℂ → ℂ)
      (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i))
      (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i)),
      (∀ i, KPShift81CoherentLevel.level F AR.A.zeta12 AR.A.primitive_zeta12 (U i) = U i) ∧
      (∀ i, (U i).toOpenSubgroup.toSubgroup ≤ Jaux.toOpenSubgroup.toSubgroup) ∧
      (∀ i j, KPContActualSmoothLineGluing.Represents F AR.A.zeta12 AR.A.primitive_zeta12
        (KPContActualAllCuspSource.level F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i)) Haar Transport H (Z i j).val (z i j)) ∧
      (∀ i j, (z i j, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • z i j) ∈
        (sourceLaplacian F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i)).graph) ∧
      (∀ i j, LiteralSource.SphericalBoundaryProperty AR AP AC D Haar Transport H (U i) (v i j) (z i j)) ∧
      (∀ i j g, KPMsGreenFlux.casimir F AR.A.zeta12 AR.A.primitive_zeta12
        (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j)) g =
        KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
          groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j) g) ∧
      (∀ i j, KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
        F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j) → Z i j = 0) ∧
      (∀ g, f.val 0 g = ∑ i, ∑ j, B i j 0 * actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 (w i j)
        ((KPContFlatSourceRecipe.flatR F AR.A.zeta12 AR.A.primitive_zeta12 0 (v i j).val).val) g) ∧
      ∃ (Q : ℂ → ℂ) (S T : ℂ → G → ℂ) (r : ℝ),
        AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
        (∀ g, MeromorphicOn (fun s => S s g) KPContinuation.spectralDomain) ∧
        (∀ s, (1 : ℝ)/3 < s.re → ∀ g, S s g = Q s * eisenstein F AR.A.zeta12 AR.A.primitive_zeta12 K f s g) ∧
        0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        (∀ g, AnalyticOnNhd ℂ (fun s => T s g) (Metric.ball (0 : ℂ) r)) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → T s = s • S s) ∧
        ∀ g, T 0 g = ∑ i, ∑ j, B i j 0 * actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 (w i j)
          (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j)) g := by
  obtain ⟨n, Uold, m, vold, w, Q, B, hQ, hQ0, ⟨r₀, hr₀, hb₀, _⟩, hB, hrec, hch⟩ :=
    literal_finite_word_chamber F AR.A.zeta12 AR.A.primitive_zeta12 K hK f
  let U := fun i => KPShift81CoherentLevel.level F AR.A.zeta12 AR.A.primitive_zeta12
    (ResidualBoundaryRelevel.meetLevel F AR.A.zeta12 AR.A.primitive_zeta12 (Uold i) Jaux)
  have hle (i) : (U i).toOpenSubgroup.toSubgroup ≤ (Uold i).toOpenSubgroup.toSubgroup :=
    (KPShift81CoherentLevel.level_le F AR.A.zeta12 AR.A.primitive_zeta12 _).trans inf_le_left
  let v := fun i j => ResidualBoundaryRelevel.restrictStage F AR.A.zeta12 AR.A.primitive_zeta12 (Uold i) (U i) (hle i) (vold i j)
  have hfix (i) : KPShift81CoherentLevel.level F AR.A.zeta12 AR.A.primitive_zeta12 (U i) = U i :=
    ResidualBoundaryRelevel.level_idempotent F AR.A.zeta12 AR.A.primitive_zeta12 _
  have haux (i) : (U i).toOpenSubgroup.toSubgroup ≤ Jaux.toOpenSubgroup.toSubgroup :=
    (KPShift81CoherentLevel.level_le F AR.A.zeta12 AR.A.primitive_zeta12 _).trans inf_le_right
  have hp (i : Fin n) (j : Fin (m i)) :=
    spherical_word_scalar_hilbert_boundary_producer AR AP AC D Haar Transport H (U i) (v i j) (w i j)
  choose A N hAc hAm r hr hb hclear hNa hNj Z z hz heig horth hnative hcenter hcus using hp
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ),
      s ∈ Metric.ball (0 : ℂ) r₀ ∧ ∀ i j, s ∈ Metric.ball (0 : ℂ) (r i j) := by
    apply Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr i j))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨n, U, m, v, w, B, Z, z, hfix, haux, hz, heig, horth, hnative, hcus, ?_, Q,
    (fun s g => ∑ i, ∑ j, B i j s * A i j s g),
    (fun s g => ∑ i, ∑ j, B i j s * N i j s g), ρ, hQ, hQ0, ?_, ?_, hρ,
    fun s hs => hb₀ (hρsub hs).1, ?_, ?_, ?_⟩
  · intro g
    simpa only [hQ0, one_mul, v, ResidualBoundaryRelevel.restrictStage_val] using hrec 0 (by norm_num [KPContinuation.spectralDomain]) g
  · intro g s hs
    apply MeromorphicAt.fun_sum
    intro i _
    apply MeromorphicAt.fun_sum
    intro j _
    exact ((hB i j) s hs).meromorphicAt.mul (hAm i j g s hs)
  · intro s hs g
    simp_rw [hAc _ _ s hs]
    exact (hch s hs g).symm
  · intro g s hs
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact ((hB i j) s (hb₀ (hρsub hs).1)).mul
      (hNa i j g s ((hρsub hs).2 i j))
  · intro s hs hn
    funext g
    simp_rw [hclear _ _ s ((hρsub hs).2 _ _) hn, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro g
    simp_rw [hcenter]

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FiniteRefinedBoundaryCenters
section






noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {SS : SArithmeticData F} {η : RayClassCharacter F SS.modulus}
variable (AR : PrincipalMellin.ActualRecipe SS η)
variable (AP : KPGlobalTorusFiniteStages.CompatibleModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (AC : KPGlobalTorusFiniteStages.LocalFiberData F AR.A.zeta12 AR.A.primitive_zeta12 AP)
variable (D : KPGlobalTorusInducingPlan.ModelData F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F AR.A.zeta12 AR.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F AR.A.zeta12 AR.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F AR.A.zeta12 AR.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F AR.A.zeta12 AR.A.primitive_zeta12)
local notation "level" => KPContActualAllCuspSource.level F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F AR.A.zeta12 AR.A.primitive_zeta12

open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming compact_word_holomorphy → compact_word_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming singleton_combination → singleton_combination
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy renaming continuous_of_pieces → continuous_of_pieces
open scoped BigOperators
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming finite_compact_numerator → finite_compact_numerator

theorem finite_owned_refined_boundary_centers
    (Jaux : KPGlobalTorusFunctionData.FiniteLevel F AR.A.zeta12 AR.A.primitive_zeta12)
    (K : Subgroup G) (hK : IwasawaCompact F AR.A.zeta12 AR.A.primitive_zeta12 K) (f : Flat F AR.A.zeta12 AR.A.primitive_zeta12 K)
    (A : TensorActionSource.LiteralResidueFamily hK) :
    ∃ (n : ℕ) (U : Fin n → KPMsRationalCompactCrossPairing.Level F AR.A.zeta12 AR.A.primitive_zeta12)
      (m : Fin n → ℕ)
      (v : ∀ i, Fin (m i) → KPContActualSphericalFlatStage.Stage F AR.A.zeta12 AR.A.primitive_zeta12 (U i))
      (w : ∀ i, Fin (m i) → List (Fin (groupDimension F)))
      (B : ∀ i, Fin (m i) → ℂ → ℂ)
      (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i))
      (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i)),
      (∀ i, KPShift81CoherentLevel.level F AR.A.zeta12 AR.A.primitive_zeta12 (U i) = U i) ∧
      (∀ i, (U i).toOpenSubgroup.toSubgroup ≤ Jaux.toOpenSubgroup.toSubgroup) ∧
      (∀ i j, KPContActualSmoothLineGluing.Represents F AR.A.zeta12 AR.A.primitive_zeta12
        (KPContActualAllCuspSource.level F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i)) Haar Transport H (Z i j).val (z i j)) ∧
      (∀ i j, (z i j, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • z i j) ∈
        (sourceLaplacian F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i)).graph) ∧
      (∀ i j, LiteralSource.SphericalBoundaryProperty AR AP AC D Haar Transport H (U i) (v i j) (z i j)) ∧
      (∀ i j g, KPMsGreenFlux.casimir F AR.A.zeta12 AR.A.primitive_zeta12
        (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j)) g =
        KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
          groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j) g) ∧
      (∀ i j, KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
        F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j) → Z i j = 0) ∧
      (∀ g, f.val 0 g = ∑ i, ∑ j, B i j 0 * actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 (w i j)
        ((KPContFlatSourceRecipe.flatR F AR.A.zeta12 AR.A.primitive_zeta12 0 (v i j).val).val) g) ∧
      ∀ g, A.cleared f 0 g = ∑ i, ∑ j, B i j 0 * actualRightWord F AR.A.zeta12 AR.A.primitive_zeta12 (w i j)
        (groupScalar F AR.A.zeta12 AR.A.primitive_zeta12 D Haar Transport H (U i) (Z i j)) g := by
  obtain ⟨n, U, m, v, w, B, Z, z, hfix, haux, hz, heig, horth, hnative, hcus, hsource, q, J, T, r, hq, hq0, hJ, hch,
    hr, hb, hT, hclear, hcenter⟩ := finite_literal_global_refined_boundary_centers AR AP AC D Haar Transport H Jaux K hK f
  refine ⟨n, U, m, v, w, B, Z, z, hfix, haux, hz, heig, horth, hnative, hcus, hsource, ?_⟩
  intro g
  obtain ⟨O, u, hO, hc, hOc, hu, hub, hE, hAc, han⟩ := A.germ.2 f
  have he : (fun s => J s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => q s * A.E f s g) := by
    apply CompactPeriodAnalyticity.UpperPeriodContinuation.chamber_identity_germ (hJ g)
      (hq.meromorphicOn.mul ((A.normal f g).meromorphicOn))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ?_ 0 ?_
    · intro s hs
      change J s g = q s * A.E f s g
      rw [hch s hs, A.germ.1 f s hs]
    · norm_num [KPContinuation.spectralDomain]
  have hnum : (fun s => T s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => q s * A.cleared f s g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hu), self_mem_nhdsWithin]
      with s hes hsr hsu hne
    rw [hclear s hsr hne]
    change s * J s g = q s * A.cleared f s g
    rw [hes, congrFun (hAc s hsu hne) g]
    change s * (q s * A.E f s g) = q s * (s * A.E f s g)
    ring
  have hqA : ContinuousAt (fun s => q s * A.cleared f s g) 0 :=
    (hq 0 (by norm_num [KPContinuation.spectralDomain])).continuousAt.mul
      ((han g) 0 (Metric.mem_ball_self hu)).continuousAt
  have he0 := (((hT g) 0 (Metric.mem_ball_self hr)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hqA).mp hnum |>.eq_of_nhds
  have hpin : T 0 g = A.cleared f 0 g := by simpa only [hq0, one_mul] using he0
  exact hpin.symm.trans (hcenter g)

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.ProductGradientEnergy
section







noncomputable section
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric
open KPSmoothActualFlowData
open KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric renaming localD_first → localD_first
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric renaming localD_left → localD_left
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric renaming first_precomp → first_precomp

def localEnergy (f : Matrix.GeneralLinearGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : ℝ :=
  (‖localD 0 f g‖^2 + ‖localD 1 f g‖^2) / 4 +
    (‖localD 2 f g‖^2 + ‖localD 3 f g‖^2 + ‖localD 4 f g‖^2 + ‖localD 5 f g‖^2) / 2

theorem basepoint_energy (φ : KPArch.H3 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    localEnergy (fun a => φ (KPArch.action a (0,0))) 1 =
      ‖fderiv ℝ φ (0,0) (0,1)‖^2 + ‖fderiv ℝ φ (0,0) (1,0)‖^2 +
        ‖fderiv ℝ φ (0,0) (Complex.I,0)‖^2 := by
  have h2 : ((0,2) : KPArch.H3) = (2 : ℝ) • (0,1) := by ext <;> norm_num
  have hzero : ((0,0) : KPArch.H3) = 0 := rfl
  have hi : ((-Complex.I,0) : KPArch.H3) = -(Complex.I,0) := by ext <;> simp
  simp only [localEnergy, localD_first φ hφ, (KPArch.action_laws 1 1 (0,0)).1, Units.val_one]
  norm_num [horizontalFieldJet, verticalFieldJet, horizontalNumeratorJet,
    horizontalNumerator, bottomDenominatorJet, bottomDenominator, basisMatrix, sl2Matrix,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h2, hzero, hi, map_smul, map_neg, map_zero, norm_smul, norm_neg, norm_zero]
  norm_num
  ring

private theorem localEnergy_left (f : Matrix.GeneralLinearGroup (Fin 2) ℂ → ℂ)
    (a g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    localEnergy (fun x => f (a*x)) g = localEnergy f (a*g) := by
  simp only [localEnergy, localD_left]

def productEnergy (d : ℕ) (f : KPArch.Space d → ℂ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin d, localEnergy
    (fun a => f (fun k => KPArch.action (Function.update g i a k) (0,0))) (g i)

theorem product_basepoint_energy (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    productEnergy d f (fun _ => 1) =
      ∑ i : Fin d, ∑ j : Fin 3,
        ‖fderiv ℝ f 0 (KPContFlatCuspCasimirSpecialization.coordinateDirection d i j)‖^2 := by
  unfold productEnergy
  apply Finset.sum_congr rfl
  intro i _
  let L : KPArch.H3 →L[ℝ] KPArch.Space d := ContinuousLinearMap.single ℝ (fun _ : Fin d => KPArch.H3) i
  have he (a : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      (fun k => KPArch.action (Function.update (fun _ : Fin d => (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ)) i a k) (0,0)) =
        L (KPArch.action a (0,0)) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [L]
    · simp [L, Function.update_of_ne hk, Pi.single_eq_of_ne hk, (KPArch.action_laws 1 1 (0,0)).1]
  simp_rw [he]
  have hb := basepoint_energy (f ∘ L) (hf.comp L.contDiff)
  change localEnergy (fun a => f (L (KPArch.action a (0,0)))) 1 = _ at hb
  rw [hb, first_precomp f hf L, first_precomp f hf L, first_precomp f hf L]
  have h0 : L (0,0) = 0 := L.map_zero
  rw [h0]
  norm_num [Fin.sum_univ_three, KPContFlatCuspCasimirSpecialization.coordinateDirection, L]
  ring

theorem product_energy_pullback (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    productEnergy d f g = ∑ i : Fin d, ∑ j : Fin 3,
      ‖fderiv ℝ (fun y => f (KPArch.productAction d g y)) 0
        (KPContFlatCuspCasimirSpecialization.coordinateDirection d i j)‖^2 := by
  have he : productEnergy d (fun y => f (KPArch.productAction d g y)) (fun _ => 1) =
      productEnergy d f g := by
    unfold productEnergy
    apply Finset.sum_congr rfl
    intro i _
    have he (a : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        KPArch.productAction d g
          (fun k => KPArch.action (Function.update (fun _ : Fin d => (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ)) i a k) (0,0)) =
        fun k => KPArch.action (Function.update g i (g i * a) k) (0,0) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [KPArch.productAction, Function.update_self]
        exact (KPArch.action_laws (g i) a (0,0)).2.symm
      · simp only [KPArch.productAction, Function.update_of_ne hk,
          (KPArch.action_laws 1 1 (0,0)).1]
    simp_rw [he]
    exact (localEnergy_left
      (fun a => f (fun k => KPArch.action (Function.update g i a k) (0,0))) (g i) 1).trans
      (by rw [mul_one])
  rw [← he]
  have hb := product_basepoint_energy d (f ∘ KPArch.productAction d g)
    (hf.comp ((KPArch.productAction_contDiff d g).of_le (by simp)))
  exact hb

open _root_.DedekindZetaZeroFree.KPContThreeL2CotangentHelpers renaming arch_coframe_norm → arch_coframe_norm
open _root_.DedekindZetaZeroFree.KPContThreeL2CotangentHelpers renaming differential_norm_isometry → differential_norm_isometry
open _root_.DedekindZetaZeroFree.KPContArchLaplacianNaturality renaming act → act
open _root_.DedekindZetaZeroFree.KPContArchLaplacianNaturality renaming act_smooth → act_smooth
open _root_.DedekindZetaZeroFree.KPContArchLaplacianNaturality renaming act_metric → act_metric

private theorem coframe_norm_A (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : KPArch.Space d) :
    (∑ i, ∑ j, ‖HyperbolicChart.differential d (f ∘ CotangentLogCoframe.A d)
      ((CotangentLogCoframe.A d).symm z) i j‖^2) =
      KPContActualChamberOutgoingAdapter.covariantNorm d 1 f z ^ 2 := by
  have ha : KPMeanZeroWeightedEnergy.archCoordinates d = CotangentLogCoframe.A d := by
    funext x
    funext i
    apply Prod.ext
    · simp [CotangentLogCoframe.A_apply, KPMeanZeroWeightedEnergy.archCoordinates,
        Complex.mk_eq_add_mul_I, mul_comm]
    · rfl
  have hr : KPMeanZeroWeightedEnergy.realCoordinates d z = (CotangentLogCoframe.A d).symm z := by
    apply (CotangentLogCoframe.A d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    apply Prod.ext
    · simpa [CotangentLogCoframe.A_apply, KPMeanZeroWeightedEnergy.realCoordinates, mul_comm]
        using Complex.re_add_im (z i).1
    · rfl
  simpa only [ha, hr] using arch_coframe_norm d f hf z

 theorem covariantNorm_pullback (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : KPArch.Space d) :
    KPContActualChamberOutgoingAdapter.covariantNorm d 1
      (fun y => f (KPArch.productAction d g y)) z ^ 2 =
    KPContActualChamberOutgoingAdapter.covariantNorm d 1 f (KPArch.productAction d g z) ^ 2 := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun y => f (KPArch.productAction d g y)) :=
    hf.comp ((KPArch.productAction_contDiff d g).of_le (by simp))
  rw [← coframe_norm_A d _ hp, ← coframe_norm_A d f hf]
  have he : (f ∘ CotangentLogCoframe.A d) ∘ act d g =
      (fun y => f (KPArch.productAction d g y)) ∘ CotangentLogCoframe.A d := by
    funext x
    simp [act, Function.comp_def]
  have hx : act d g ((CotangentLogCoframe.A d).symm z) =
      (CotangentLogCoframe.A d).symm (KPArch.productAction d g z) := by
    simp [act]
  have hd := differential_norm_isometry d (act d g) ((CotangentLogCoframe.A d).symm z)
    ((act_smooth d g).differentiable (by simp) _) (act_metric d g _)
    (f ∘ CotangentLogCoframe.A d) ((hf.comp (CotangentLogCoframe.A d).contDiff).differentiable (by simp) _)
  simpa only [he, hx] using hd

private theorem basepoint_norm (d : ℕ) (f : KPArch.Space d → ℂ) :
    KPContActualChamberOutgoingAdapter.covariantNorm d 1 f 0 ^ 2 =
      ∑ i : Fin d, ∑ j : Fin 3,
        ‖fderiv ℝ f 0 (KPContFlatCuspCasimirSpecialization.coordinateDirection d i j)‖^2 := by
  simp only [KPContActualChamberOutgoingAdapter.covariantNorm]
  simp only [show ¬((1 : Fin 3) = 0) from by decide, ite_false, ite_true]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [Fin.sum_univ_three, KPContActualChamberOutgoingAdapter.frameDerivative, KPArch.height,
    KPContActualSphericalFlatStage.coordinateDirection, KPContFlatCuspCasimirSpecialization.coordinateDirection]
  ring

 theorem product_energy (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    productEnergy d f g = KPContActualChamberOutgoingAdapter.covariantNorm d 1 f
      (fun i => KPArch.action (g i) (0,0)) ^ 2 := by
  rw [product_energy_pullback d f hf g, ← basepoint_norm]
  exact covariantNorm_pullback d f hf g 0

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.ArchimedeanGradientEnergy
section






noncomputable section
open scoped Classical NumberField BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric
open KPSmoothActualFlowData
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming flow_apply → flow_apply
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets renaming pgl_action_out → pgl_action_out

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

include ζ hζ

private theorem arch_first (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (a : GInfinity F) (i : Fin (KPCuspLogShape.dimension F)) (j : Fin 6) :
    archRight F (KPCusp.complexPlace F i) j (f ∘ KPMsFixedHaarDisintegration.archBasepoint F) a =
    localD j (fun b => f (fun v => KPArch.action
      (Function.update (fun v => (a (KPCusp.complexPlace F v)).out) i b v) (0,0)))
      (a (KPCusp.complexPlace F i)).out := by
  unfold archRight localD
  congr 1
  funext t
  apply congrArg f
  funext v
  change KPArch.action ((a * flow F (KPCusp.complexPlace F i,j) t) (KPCusp.complexPlace F v)).out (0,0) = _
  simp only [Pi.mul_apply, flow_apply]
  by_cases hv : v = i
  · subst v
    simp only [↓reduceIte, Function.update_self]
    have hm : Matrix.ProjGenLinGroup.mk (a (KPCusp.complexPlace F i)).out =
        a (KPCusp.complexPlace F i) := Quotient.out_eq _
    conv_lhs => rw [← hm, ← map_mul]
    exact pgl_action_out _ _
  · have hp : KPCusp.complexPlace F v ≠ KPCusp.complexPlace F i := by
      intro he
      apply hv
      exact (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).symm.injective he
    simp only [hp, ↓reduceIte, mul_one, Function.update_of_ne hv]

def archEnergy (h : GInfinity F → ℂ) (a : GInfinity F) : ℝ :=
  ∑ w : NumberField.InfinitePlace F,
    ((‖archRight F w 0 h a‖^2 + ‖archRight F w 1 h a‖^2) / 4 +
      (‖archRight F w 2 h a‖^2 + ‖archRight F w 3 h a‖^2 +
        ‖archRight F w 4 h a‖^2 + ‖archRight F w 5 h a‖^2) / 2)

 theorem arch_energy (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : GInfinity F) :
    archEnergy F (f ∘ KPMsFixedHaarDisintegration.archBasepoint F) a =
      KPContActualChamberOutgoingAdapter.covariantNorm (KPCuspLogShape.dimension F) 1 f
        (KPMsFixedHaarDisintegration.archBasepoint F a) ^ 2 := by
  change _ = KPContActualChamberOutgoingAdapter.covariantNorm (KPCuspLogShape.dimension F) 1 f
    (fun i => KPArch.action (a (KPCusp.complexPlace F i)).out (0,0)) ^ 2
  rw [← product_energy _ f hf (fun i => (a (KPCusp.complexPlace F i)).out)]
  unfold archEnergy productEnergy
  rw [← (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).symm i =
    KPCusp.complexPlace F i from rfl, arch_first F ζ hζ, localEnergy]

 theorem original_slice_energy
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (e : (GInfinity F × KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ) ≃ₜ*
      KPGlobalTorusFunctionData.G F ζ hζ)
    (he : ∀ a c, e (a,c) = archimedeanInsertion F ζ hζ a * c.val)
    (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)
    (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hslice : ∀ b, h (e (b,c)) = f (KPMsFixedHaarDisintegration.archBasepoint F b))
    (a : GInfinity F) :
    (∑ w : NumberField.InfinitePlace F,
      ((‖KPMsGreenFlux.rightDerivative F ζ hζ w 0 h (e (a,c))‖^2 +
        ‖KPMsGreenFlux.rightDerivative F ζ hζ w 1 h (e (a,c))‖^2) / 4 +
      (‖KPMsGreenFlux.rightDerivative F ζ hζ w 2 h (e (a,c))‖^2 +
        ‖KPMsGreenFlux.rightDerivative F ζ hζ w 3 h (e (a,c))‖^2 +
        ‖KPMsGreenFlux.rightDerivative F ζ hζ w 4 h (e (a,c))‖^2 +
        ‖KPMsGreenFlux.rightDerivative F ζ hζ w 5 h (e (a,c))‖^2) / 2)) =
      KPContActualChamberOutgoingAdapter.covariantNorm (KPCuspLogShape.dimension F) 1 f
        (KPMsFixedHaarDisintegration.archBasepoint F a) ^ 2 := by
  have hright (w : NumberField.InfinitePlace F) (j : Fin 6) (b : GInfinity F) :
      KPMsGreenFlux.rightDerivative F ζ hζ w j h (e (b,c)) =
        archRight F w j (fun x => h (e (x,c))) b := by
    unfold KPMsGreenFlux.rightDerivative archRight
    congr 1
    funext t
    congr 1
    have hi : e (flow F (w,j) t,1) = archimedeanInsertion F ζ hζ (flow F (w,j) t) := by
      rw [he]; simp
    rw [← hi, ← map_mul]
    simp
  simp_rw [hright]
  rw [show (fun b => h (e (b,c))) = f ∘ KPMsFixedHaarDisintegration.archBasepoint F
    from funext hslice]
  exact arch_energy F ζ hζ f hf a

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.SubgroupQuotientInvariance
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSubgroupHaar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualCompactHaar renaming compact_hom_one → compact_hom_one
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable (K : Subgroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))
variable (hK : IsCompact (K : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)))
include hK

private theorem subgroup_modular_one (k : K) :
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
    Measure.modularCharacter (k : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) = 1 := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact compact_hom_one ((Measure.modularCharacter).comp K.subtype)
    (KPSpatialSmoothing.ArchKernel.CompactHaar.continuous_modularCharacter.comp continuous_subtype_val)
    (fun _ => Measure.modularCharacterFun_pos _) k

set_option synthInstance.maxHeartbeats 120000 in
theorem quotient_subgroup_measurePreserving
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (k : K) :
    MeasurePreserving (KPSmoothActualFlowData.rightTranslate F ζ hζ
      ((k : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))) R.quotientHaar R.quotientHaar := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  have hq_meas : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    continuous_quotient_mk'.measurable
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (KubotaRankTwo.GL2 F) := Units.val_injective.countable
  letI : Countable (KPRationalAdelicSplitting.RationalPGL2 F) :=
    (Quotient.mk'_surjective (s := QuotientGroup.leftRel
      (KPRationalAdelicSplitting.rationalScalars F))).countable
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :=
    Set.Countable.to_subtype (Set.countable_range (KPSmoothLocalQuotientCharts.rationalSplit F ζ hζ))
  letI : IsTopologicalGroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := ⟨rfl⟩
  letI := R.adelic_isHaar
  let c := (k : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)
  have hmulc_meas : Measurable (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) :=
    (continuous_id.mul continuous_const).measurable
  have hmp : MeasurePreserving (fun g : KPMsGreenFlux.Cover F ζ hζ => g * c)
      R.adelicHaar R.adelicHaar := by
    refine ⟨hmulc_meas, ?_⟩
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
    change (Measure.modularCharacter c : ℝ≥0) • R.adelicHaar = _
    rw [subgroup_modular_one K hK, one_smul]
  have hmp_inv : MeasurePreserving (fun g : KPMsGreenFlux.Cover F ζ hζ => g * c⁻¹)
      R.adelicHaar R.adelicHaar := by
    have he : c⁻¹ = ((k⁻¹ : K) : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
      (map_inv K.subtype k).symm
    refine ⟨(continuous_id.mul continuous_const).measurable, ?_⟩
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
    change (Measure.modularCharacter c⁻¹ : ℝ≥0) • R.adelicHaar = _
    rw [he, subgroup_modular_one K hK, one_smul]
  have hD' : IsFundamentalDomain (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) R.adelicHaar := by
    refine IsFundamentalDomain.image_of_equiv (ν := R.adelicHaar) (μ := R.adelicHaar)
      R.domain_fundamental (Equiv.mulRight c) ?_ (Equiv.refl _) ?_
    · exact hmp_inv.quasiMeasurePreserving
    · intro g x
      show ((g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) * c =
        (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * (x * c)
      rw [mul_assoc]
  have hmap_mulc :
      Measure.map (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c)
        (R.adelicHaar.restrict R.domain) =
      R.adelicHaar.restrict
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) := by
    let e : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ ≃ᵐ
        KPSmoothLocalQuotientCharts.ActualCover F ζ hζ :=
      (Homeomorph.mulRight c).toMeasurableEquiv
    have he : ⇑e = (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := rfl
    have hmap_e : Measure.map (⇑e) R.adelicHaar = R.adelicHaar := by
      rw [he]; exact hmp.map_eq
    have hpre : ⇑e ⁻¹'
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
        = R.domain := by
      rw [he]
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have : y = x := mul_right_cancel hyx
        rwa [← this]
      · intro hx
        exact ⟨x, hx, rfl⟩
    have h := MeasurableEquiv.restrict_map e R.adelicHaar
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
    rw [hmap_e, hpre] at h
    rw [h, he]
  have hcont : Continuous (KPSmoothActualFlowData.rightTranslate F ζ hζ c) :=
    (continuous_id.mul continuous_const).quotient_map' _
  have ht_meas : Measurable (KPSmoothActualFlowData.rightTranslate F ζ hζ c) := hcont.borel_measurable
  have hdom_eq : Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict
          ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)) =
      Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict R.domain) := by
    ext A hA
    have hA₀ : MeasurableSet (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹' A) := hq_meas hA
    rw [Measure.map_apply hq_meas hA, Measure.map_apply hq_meas hA,
      Measure.restrict_apply hA₀, Measure.restrict_apply hA₀]
    refine IsFundamentalDomain.measure_set_eq hD' R.domain_fundamental hA₀ (fun γ => ?_)
    ext x
    simp only [Set.mem_preimage]
    have hsmul : (γ • x : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) =
        (γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x := rfl
    rw [hsmul]
    have h : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        ((γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simpa using (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem γ.property
    rw [h]
  have hcomp : KPSmoothActualFlowData.rightTranslate F ζ hζ c ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘
        (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := by
    funext g
    rfl
  refine ⟨ht_meas, ?_⟩
  rw [← R.quotient_normalization]
  rw [Measure.map_map ht_meas hq_meas, hcomp,
    ← Measure.map_map hq_meas hmulc_meas, hmap_mulc, hdom_eq]

end DedekindZetaZeroFree.FourierContinuation.ResidualSubgroupHaar

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Residual.LpAveraging
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualQuotientAverage
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "G" => KPSmoothLocalQuotientCharts.ActualCover F ζ hζ
local notation "X" => KPSmoothLocalQuotientCharts.X F ζ hζ
local instance : IsTopologicalGroup G := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1

theorem action_continuous : Continuous (fun p : G × X =>
    KPSmoothActualFlowData.rightTranslate F ζ hζ p.1 p.2) := by
  have hq : IsOpenQuotientMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    MulAction.isOpenQuotientMap_quotientMk
  apply ((IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff).mpr
  exact continuous_quotient_mk'.comp (continuous_snd.mul continuous_fst)

local instance (K : Subgroup G) : MeasurableSpace K := borel K
local instance (K : Subgroup G) : BorelSpace K := ⟨rfl⟩
def average (K : Subgroup G) (ν : Measure K) (f : X → ℂ) (x : X) : ℂ :=
  ∫ k : K, f (KPSmoothActualFlowData.rightTranslate F ζ hζ k.val x) ∂ν

theorem average_memLp (K : Subgroup G) (hK : IsCompact (K : Set G))
    (ν : Measure K) [IsProbabilityMeasure ν]
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (f : X → ℂ) (hf : Continuous f) (h2 : MemLp f 2 R.quotientHaar) :
    MemLp (average F ζ hζ K ν f) 2 R.quotientHaar := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : BorelSpace X := ⟨rfl⟩
  let Γ := KPSmoothActualFlowData.rationalSubgroup F ζ hζ
  have hopen : IsOpenQuotientMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hΓ : IsClosed (Γ : Set G) :=
    (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1
  letI : T2Space X :=
    (t2Space_iff_of_isOpenQuotientMap hopen).mpr (by
      convert hΓ.preimage (continuous_snd.mul continuous_fst.inv) using 1
      ext p
      exact Quotient.eq.trans (QuotientGroup.rightRel_apply (s := Γ)))
  letI : IsFiniteMeasureOnCompacts R.quotientHaar := ⟨fun K hK =>
    lt_top_iff_ne_top.mpr
      (KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry.quotientHaar_compact_ne_top R K hK)⟩
  letI : SecondCountableTopology G := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : ContinuousConstSMul Γ G := ⟨fun γ => continuous_const.mul continuous_id⟩
  letI : SecondCountableTopology X := ContinuousConstSMul.secondCountableTopology
  letI : SigmaCompactSpace X := by
    letI : SigmaCompactSpace G := sigmaCompactSpace_of_locallyCompact_secondCountable
    rw [← isSigmaCompact_univ_iff]
    have hh := isSigmaCompact_range (continuous_quot_mk :
      Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ))
    change IsSigmaCompact (Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)) at hh
    rw [show Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) = Set.univ from
      Set.range_eq_univ.mpr Quotient.mk_surjective] at hh
    exact hh
  letI : SigmaFinite R.quotientHaar := SigmaFinite.of_isFiniteMeasureOnCompacts _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : BorelSpace X := ⟨rfl⟩
  letI : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  apply ResidualAverageL2.average_memLp ν R.quotientHaar
    (fun k : K => KPSmoothActualFlowData.rightTranslate F ζ hζ k.val)
    ((action_continuous F ζ hζ).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (ResidualSubgroupHaar.quotient_subgroup_measurePreserving K hK R)
  · intro k
    let e : X ≃ₜ X :=
      { toFun := KPSmoothActualFlowData.rightTranslate F ζ hζ k.val
        invFun := KPSmoothActualFlowData.rightTranslate F ζ hζ k.val⁻¹
        left_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | h g => change Quotient.mk _ ((g*k.val)*k.val⁻¹) = Quotient.mk _ g; simp
        right_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | h g => change Quotient.mk _ ((g*k.val⁻¹)*k.val) = Quotient.mk _ g; simp
        continuous_toFun := (action_continuous F ζ hζ).comp (continuous_const.prodMk continuous_id)
        continuous_invFun := (action_continuous F ζ hζ).comp (continuous_const.prodMk continuous_id) }
    exact e.measurableEmbedding
  · exact hf
  · exact h2
end DedekindZetaZeroFree.FourierContinuation.ResidualQuotientAverage

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactProbabilityExistence
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactProbability
open KPContSectorCoveredQuotientVocabulary
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
local instance : MeasurableSpace (K_U F ζ hζ U) := borel (K_U F ζ hζ U)
local instance : BorelSpace (K_U F ζ hζ U) := ⟨rfl⟩
theorem exists_probability : ∃ ν : Measure (K_U F ζ hζ U),
    IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant := by
  letI : IsTopologicalGroup (ActualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace (K_U F ζ hζ U) := isCompact_iff_compactSpace.mp (K_U_compact F ζ hζ U)
  let Q : TopologicalSpace.PositiveCompacts (K_U F ζ hζ U) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  refine ⟨Measure.haarMeasure Q, ?_, inferInstance⟩
  refine ⟨?_⟩
  change Measure.haarMeasure Q Q = 1
  exact Measure.haarMeasure_self
end DedekindZetaZeroFree.FourierContinuation.ResidualCompactProbability

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Residual.FixedVectorAveragePairing
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualQuotientAveragePairing
open ResidualQuotientAverage
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "G" => KPSmoothLocalQuotientCharts.ActualCover F ζ hζ
local notation "Xq" => KPSmoothLocalQuotientCharts.X F ζ hζ
local instance : IsTopologicalGroup G := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup G) : MeasurableSpace K := borel K
local instance (K : Subgroup G) : BorelSpace K := ⟨rfl⟩

theorem fixed_pairing_average (K : Subgroup G) (hK : IsCompact (K : Set G))
    (ν : Measure K) [IsProbabilityMeasure ν]
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (c f : Xq → ℂ) (hc2 : MemLp c 2 R.quotientHaar) (hf2 : MemLp f 2 R.quotientHaar)
    (hc : ∀ (k : K) x, c (KPSmoothActualFlowData.rightTranslate F ζ hζ k.val x) = c x) :
    (∫ x, star (c x) * ResidualQuotientAverage.average F ζ hζ K ν f x ∂ R.quotientHaar) =
      ∫ x, star (c x) * f x ∂ R.quotientHaar := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : BorelSpace Xq := ⟨rfl⟩
  let Γ := KPSmoothActualFlowData.rationalSubgroup F ζ hζ
  have hopen : IsOpenQuotientMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hΓ : IsClosed (Γ : Set G) :=
    (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1
  letI : T2Space Xq :=
    (t2Space_iff_of_isOpenQuotientMap hopen).mpr (by
      convert hΓ.preimage (continuous_snd.mul continuous_fst.inv) using 1
      ext p
      exact Quotient.eq.trans (QuotientGroup.rightRel_apply (s := Γ)))
  letI : IsFiniteMeasureOnCompacts R.quotientHaar := ⟨fun K hK =>
    lt_top_iff_ne_top.mpr
      (KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry.quotientHaar_compact_ne_top R K hK)⟩
  letI : SecondCountableTopology G := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : ContinuousConstSMul Γ G := ⟨fun γ => continuous_const.mul continuous_id⟩
  letI : SecondCountableTopology Xq := ContinuousConstSMul.secondCountableTopology
  letI : SigmaCompactSpace Xq := by
    letI : SigmaCompactSpace G := sigmaCompactSpace_of_locallyCompact_secondCountable
    rw [← isSigmaCompact_univ_iff]
    have hh := isSigmaCompact_range (continuous_quot_mk :
      Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ))
    change IsSigmaCompact (Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)) at hh
    rw [show Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) = Set.univ from
      Set.range_eq_univ.mpr Quotient.mk_surjective] at hh
    exact hh
  letI : SigmaFinite R.quotientHaar := SigmaFinite.of_isFiniteMeasureOnCompacts _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : BorelSpace Xq := ⟨rfl⟩
  letI : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let act : K → Xq → Xq := fun k => KPSmoothActualFlowData.rightTranslate F ζ hζ k.val
  have hact : Continuous (Function.uncurry act) :=
    (action_continuous F ζ hζ).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hmeas : Measurable (fun p : K × Xq => (p.1, act p.1 p.2)) :=
    (continuous_fst.prodMk hact).measurable
  apply ResidualAveragePairing.fixed_pairing_average (X := Xq) ν R.quotientHaar act hmeas
    (ResidualSubgroupHaar.quotient_subgroup_measurePreserving K hK R)
  · intro k
    let e : Xq ≃ₜ Xq :=
      { toFun := KPSmoothActualFlowData.rightTranslate F ζ hζ k.val
        invFun := KPSmoothActualFlowData.rightTranslate F ζ hζ k.val⁻¹
        left_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | h g => change Quotient.mk _ ((g*k.val)*k.val⁻¹) = Quotient.mk _ g; simp
        right_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | h g => change Quotient.mk _ ((g*k.val⁻¹)*k.val) = Quotient.mk _ g; simp
        continuous_toFun := (action_continuous F ζ hζ).comp (continuous_const.prodMk continuous_id)
        continuous_invFun := (action_continuous F ζ hζ).comp (continuous_const.prodMk continuous_id) }
    exact e.measurableEmbedding
  · exact hc2.star.integrable_mul hf2
  · exact hc

end DedekindZetaZeroFree.FourierContinuation.ResidualQuotientAveragePairing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.Orthogonality
section









noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry KPContSectorCoveredQuotientVocabulary KPContSectorSmoothFramesSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (V : KPMsFixedHaarDisintegration.Level F ζ hζ)
local instance : MeasurableSpace (K_U F ζ hζ V) := borel (K_U F ζ hζ V)
local instance : BorelSpace (K_U F ζ hζ V) := ⟨rfl⟩

theorem original_pairing_zero_of_average_orthogonal
    (ν : Measure (K_U F ζ hζ V)) [IsProbabilityMeasure ν]
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (Z T : smoothSections F ζ hζ V R P H)
    (z t : KPContSectorClosedLpSubspace.H F ζ hζ R V)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H Z.val z)
    (ht : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H T.val t)
    (f : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ) (hf : MemLp f 2 R.quotientHaar)
    (hpin : ∀g, originalScalar F ζ hζ V R P H T
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν
        (fun a => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) g)
    (hi : inner ℂ t z = 0) :
    (∫x,star (originalScalar F ζ hζ V R P H Z x)*f x ∂ R.quotientHaar)=0 := by
  have hp : originalScalar F ζ hζ V R P H T =
      ResidualQuotientAverage.average F ζ hζ (K_U F ζ hζ V) ν f := by
    funext x
    induction x using Quotient.inductionOn with
    | h g => exact hpin g
  have hav := ResidualQuotientAveragePairing.fixed_pairing_average F ζ hζ
    (K_U F ζ hζ V) (K_U_compact F ζ hζ V) ν R
    (originalScalar F ζ hζ V R P H Z) f
    (represented_original_memLp F ζ hζ V R P H Z z hz) hf
    (originalScalar_KU_fixed F ζ hζ V R P H Z)
  rw [← hav,← hp]
  exact original_pairing_zero_of_reverse_inner_zero F ζ hζ V R P H Z T z t hz ht hi

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.AveragedBoundaryInnerProduct
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry KPContSectorCoveredQuotientVocabulary KPContSectorSmoothFramesSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (V : KPMsFixedHaarDisintegration.Level F ζ hζ)
local instance : MeasurableSpace (K_U F ζ hζ V) := borel (K_U F ζ hζ V)
local instance : BorelSpace (K_U F ζ hζ V) := ⟨rfl⟩

theorem original_pairing_eq_average_inner
    (ν : Measure (K_U F ζ hζ V)) [IsProbabilityMeasure ν]
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (Z T : smoothSections F ζ hζ V R P H)
    (z t : KPContSectorClosedLpSubspace.H F ζ hζ R V)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H Z.val z)
    (ht : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H T.val t)
    (f : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ) (hf : MemLp f 2 R.quotientHaar)
    (hpin : ∀g, originalScalar F ζ hζ V R P H T
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν
        (fun a => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) g) :
    (∫x,star (f x)*originalScalar F ζ hζ V R P H Z x ∂ R.quotientHaar) = inner ℂ t z := by
  have hp : originalScalar F ζ hζ V R P H T =
      ResidualQuotientAverage.average F ζ hζ (K_U F ζ hζ V) ν f := by
    funext x
    induction x using Quotient.inductionOn with
    | h g => exact hpin g
  have hav := ResidualQuotientAveragePairing.fixed_pairing_average F ζ hζ
    (K_U F ζ hζ V) (K_U_compact F ζ hζ V) ν R
    (originalScalar F ζ hζ V R P H Z) f
    (represented_original_memLp F ζ hζ V R P H Z z hz) hf
    (originalScalar_KU_fixed F ζ hζ V R P H Z)
  rw [←hp,original_pairing_eq_inner F ζ hζ V R P H Z T z t hz ht] at hav
  have he := congrArg star hav.symm
  have hc : star (∫x,star (originalScalar F ζ hζ V R P H Z x)*f x ∂ R.quotientHaar) =
      ∫x,star (f x)*originalScalar F ζ hζ V R P H Z x ∂ R.quotientHaar := by
    rw [Complex.star_def,←integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  rw [hc] at he
  exact he.trans (inner_conj_symm t z)

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end
