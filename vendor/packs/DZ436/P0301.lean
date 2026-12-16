-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0298
public import DZ436.P0282
public import DZ436.P0288
public import DZ436.P0260
public import DZ436.P0279
public import DZ436.P0265
public import DZ436.P0292

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.TwistedMellinBetaFactorization
section








namespace DedekindZetaZeroFree.KPActualFullKernelArithmetic

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneOpenCellKernel KPRankOneLiftedRegulatedDiagonalAlgebra
open KPRankOneCenterInducedDiagonalComparison KPActualScalarBinding

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

private lemma shifted_roots_null_generic
    (L : Type*) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L]
    (dx : Measure L) [dx.IsAddHaarMeasure] (c : Lˣ) :
    KPCubicHaar.multiplicativeHaar L dx {y : Lˣ | (y:L)^3+(c:L)=0} = 0 := by
  classical
  let _ := IsTopologicalAddGroup.rightUniformSpace L
  let _ := isUniformAddGroup_of_addCommGroup (G := L)
  let _ : T2Space L := inferInstance
  let _ : BorelSpace Lˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace L) = borel Lˣ
    rw [@BorelSpace.measurable_eq L _ _ _, Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  have hp : (Polynomial.X^3 + Polynomial.C (c:L) : Polynomial L) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial L => p.coeff 3) h
    simp at h0
  have hf : {x : L | x^3+(c:L)=0}.Finite := by
    convert Polynomial.finite_setOfPred_isRoot hp using 1
    ext x; simp [Polynomial.IsRoot]
  have hfin : {y : Lˣ | (y:L)^3+(c:L)=0}.Finite :=
    hf.preimage (Set.injOn_of_injective Units.val_injective)
  have hz : dx {(0:L)} = 0 := by
    by_contra h
    have hi : (KPCubicUnitIndices.Integers L : Set L).Infinite := by
      exact Set.infinite_coe_iff.mp (inferInstance : Infinite (KPCubicUnitIndices.Integers L))
    have hc : IsCompact (KPCubicUnitIndices.Integers L : Set L) :=
      IsNonarchimedeanLocalField.isCompact_closedBall L 1
    have ht : dx (KPCubicUnitIndices.Integers L : Set L) = ⊤ :=
      hi.meas_eq_top ⟨dx {0}, h, fun x _ => (Measure.addHaar_singleton dx x).ge⟩
    exact hc.measure_lt_top.ne ht
  let _ : NullSingletonClass dx := ⟨fun x => (Measure.addHaar_singleton dx x).trans hz⟩
  have hs : MeasurableSet {y : Lˣ | (y:L)^3+(c:L)=0} := by
    exact (isClosed_eq (Units.continuous_val.pow 3 |>.add continuous_const)
      continuous_const).measurableSet
  unfold KPCubicHaar.multiplicativeHaar
  apply le_antisymm _ zero_le
  calc
    _ ≤ (dx.withDensity (fun x => ENNReal.ofReal ((KPCubicHaar.abs L x)⁻¹)))
      ((fun x : Lˣ => (x:L)) '' {y : Lˣ | (y:L)^3+(c:L)=0}) :=
      Measure.comap_apply_le _ _ hs.nullMeasurableSet
    _ = 0 := (hfin.image _).measure_zero _

private lemma ordinary_hilbert_norm (c x : (LocalField F q)ˣ) :
    ‖(KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ)‖ = 1 := by
  let w := KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x)
  have hpow : w^3=1 := by
    rw [← map_pow]
    have hc : KPHilbert.B3 F ζ hζ (Sum.inr q) c x ^ 3 = 1 :=
      Subtype.ext (KPHilbert.B3 F ζ hζ (Sum.inr q) c x).property
    rw [hc, map_one]
  have hn : ‖(w:ℂ)‖^3=1 := by
    have h := congrArg (fun w : ℂˣ => ‖(w:ℂ)‖) hpow
    simpa using h
  change ‖(w:ℂ)‖=1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (w:ℂ)) (by norm_num : (3:ℕ)≠0)).mp hn

private lemma twisted_mellin_generic
    (L : Type*) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L]
    (dx : Measure L) [dx.IsAddHaarMeasure] (χ : Lˣ → ℂ)
    (hχ : Continuous χ) (hnχ : ∀ x, ‖χ x‖=1)
    (φ : L → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (ρ : ℂ) (hρ : 0 < ρ.re) :
    Integrable (fun x : Lˣ => φ (x:L) * χ x * normPower L x ρ)
      (KPCubicHaar.multiplicativeHaar L dx) := by
  let _ : BorelSpace Lˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace L) = borel Lˣ
    rw [@BorelSpace.measurable_eq L _ _ _, Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  have hab (x : Lˣ) : KPCubicHaar.abs L (x:L) = localAbs L x := by
    simp [KPCubicHaar.abs, localAbs, Units.ne_zero, Real.rpow_intCast]; rfl
  have hi := KPJointRegulator.MellinBetaIntegrability.mellin_integrable L dx φ hφ hcφ ρ hρ
  have hm : Continuous (fun x : Lˣ => normPower L x ρ) := by
    have he := KPJointRegulator.mellin_continuous L (fun _ => 1) (IsLocallyConstant.const (1:ℂ)) ρ
    change Continuous (fun x : Lˣ => (1:ℂ) * Complex.exp (ρ * (Real.log (KPCubicHaar.abs L (x:L)) : ℂ))) at he
    simpa only [one_mul, normPower, hab] using he
  apply hi.congr'
  · exact ((hφ.continuous.comp Units.continuous_val).mul hχ).aestronglyMeasurable.mul hm.aestronglyMeasurable
  · filter_upwards [] with x
    simp only [norm_mul, hnχ, mul_one]
    congr 1
    rw [normPower, hab]

private lemma actual_twisted_mellin_integrable
    (dx : Measure (LocalField F q)) [dx.IsAddHaarMeasure]
    (c : (LocalField F q)ˣ) (φ : LocalField F q → ℂ)
    (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (ρ : ℂ) (hρ : 0 < ρ.re) :
    Integrable (fun x : (LocalField F q)ˣ => φ (x:LocalField F q) *
      (KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ) *
      normPower (LocalField F q) x ρ)
      (KPCubicHaar.multiplicativeHaar (LocalField F q) dx) := by
  let _ : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  let _ : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have hc : Continuous (fun x : (LocalField F q)ˣ =>
      (KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ)) := by
    have he := (KPHilbert.B3_continuous F ζ hζ (Sum.inr q)).comp
      ((continuous_const : Continuous (fun _ : (LocalField F q)ˣ => c)).prodMk continuous_id)
    have hι : Continuous (fun e : rootsOfUnity 3 F =>
        (KPExceptionalRaw.ordinaryIota F ζ hζ e : ℂ)) := continuous_of_discreteTopology
    exact hι.comp he
  exact twisted_mellin_generic (LocalField F q) dx _ hc
    (ordinary_hilbert_norm F ζ hζ q c) φ hφ hcφ ρ hρ
private lemma shifted_tensor_skew
    (L : Type*) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L]
    (dx : Measure L) [dx.IsAddHaarMeasure]
    (m β : Lˣ → ℂ) (hm : Integrable m (KPCubicHaar.multiplicativeHaar L dx))
    (hβ : Integrable β (KPCubicHaar.multiplicativeHaar L dx))
    (a : Lˣ → Lˣ) (ha : Measurable a) :
    let μ := KPCubicHaar.multiplicativeHaar L dx
    Integrable (fun xy : Lˣ×Lˣ => m (xy.1*a xy.2)*β xy.2) (μ.prod μ) ∧
      (∫ y : Lˣ, (∫ x : Lˣ, m (x*a y)*β y ∂μ) ∂μ) =
        (∫ x : Lˣ, m x ∂μ) * (∫ y : Lˣ, β y ∂μ) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace L
  let _ := isUniformAddGroup_of_addCommGroup (G := L)
  let _ : BorelSpace Lˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace L) = borel Lˣ
    rw [@BorelSpace.measurable_eq L _ _ _, Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  let _ := KPJointRegulator.MellinBetaIntegrability.localField_secondCountable L
  let _ : SecondCountableTopology Lˣ := Units.isEmbedding_val₀.secondCountableTopology
  let μ := KPCubicHaar.multiplicativeHaar L dx
  let _ : SigmaFinite μ := KPJointRegulator.MellinBetaIntegrability.multiplicativeHaar_sigmaFinite L dx
  have hcompact : IsCompact (KPCubicUnitIndices.Integers L : Set L) :=
    IsNonarchimedeanLocalField.isCompact_closedBall L 1
  have hopen : IsOpen (KPCubicUnitIndices.Integers L : Set L) := Valued.isOpen_integer L
  have hpos : 0 < dx (KPCubicUnitIndices.Integers L : Set L) :=
    hopen.measure_pos (μ := dx) ⟨0, by simp⟩
  let _ : μ.IsHaarMeasure := (kp_rankone_cubic_haar_power_measure L dx _
    (ENNReal.toReal_pos hpos.ne' hcompact.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hcompact.measure_lt_top.ne).symm).1
  have hp : MeasurePreserving (fun yx : Lˣ×Lˣ => (yx.1,a yx.1*yx.2))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product
      ((ha.comp measurable_fst).mul measurable_snd)
      (Filter.Eventually.of_forall (fun y => map_mul_left_eq_self μ (a y)))
  have hi := hβ.mul_prod hm
  have hcomp := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hswap := ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp
    hcomp.aestronglyMeasurable).mpr hcomp
  have hg : Integrable (fun xy : Lˣ×Lˣ => m (xy.1*a xy.2)*β xy.2) (μ.prod μ) := by
    apply hswap.congr
    filter_upwards [] with xy
    simp [Function.comp_def, mul_comm]
  refine ⟨hg, ?_⟩
  have hf : ∀ y, (∫ x : Lˣ, m (x*a y)*β y ∂μ) = (∫ x : Lˣ, m x ∂μ)*β y := by
    intro y
    rw [integral_mul_const]
    congr 1
    exact integral_mul_right_eq_self m (a y)
  change (∫ y : Lˣ, (∫ x : Lˣ, m (x*a y)*β y ∂μ) ∂μ) = _
  simp_rw [hf]
  exact integral_const_mul _ _

open scoped Classical in
private lemma shifted_unit_measurable
    (L : Type*) [Field L] [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableAdd₂ L]
    [MeasurableMul₂ L] (c : Lˣ) :
    Measurable (fun y : Lˣ => if h : (y:L)^3+(c:L)=0 then (1:Lˣ) else
      Units.mk0 ((y:L)^3+(c:L)) h) := by
  classical
  have hv : Measurable (fun y : Lˣ => (y:L)) := MeasurableSpace.le_map_comap
  have hg : Measurable (fun y : Lˣ => (y:L)^3+(c:L)) :=
    (hv.pow_const 3).add_const _
  have hi : Measurable (fun y : Lˣ =>
      ((if h : (y:L)^3+(c:L)=0 then (1:Lˣ) else Units.mk0 ((y:L)^3+(c:L)) h):L)) := by
    have he : (fun y : Lˣ => ((if h : (y:L)^3+(c:L)=0 then (1:Lˣ) else
      Units.mk0 ((y:L)^3+(c:L)) h):L)) =
      (fun y : Lˣ => if (y:L)^3+(c:L)=0 then 1 else (y:L)^3+(c:L)) := by
      funext y; split_ifs <;> rfl
    rw [he]
    exact Measurable.ite (hg (measurableSet_singleton 0)) measurable_const hg
  rw [measurable_iff_comap_le] at hi ⊢
  unfold Units.instMeasurableSpace
  rw [MeasurableSpace.comap_comp]
  convert hi using 1
  congr 1
  funext y
  dsimp [Function.comp_def]
  split_ifs <;> rfl

private lemma shifted_fiber_formula
    (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (χ : Lˣ →* ℂˣ) (φ : L → ℂ) (t : ℂˣ) (ρ : ℂ)
    (c x y : Lˣ) (hy : (y:L)^3+(c:L) ≠ 0)
    (hχ : χ (Units.mk0 ((y:L)^3+(c:L)) hy) = 1) :
    φ ((x:L)*((y:L)^3+(c:L))) * (χ x:ℂ) * KPCubicExpansion.omega L t y *
      normPower L x ρ =
    (φ ((x * Units.mk0 ((y:L)^3+(c:L)) hy : Lˣ):L) *
      (χ (x * Units.mk0 ((y:L)^3+(c:L)) hy):ℂ) *
      normPower L (x * Units.mk0 ((y:L)^3+(c:L)) hy) ρ) *
    (KPCubicExpansion.omega L t y * Complex.exp (-ρ *
      (Real.log (KPCubicHaar.abs L ((y:L)^3+(c:L))) : ℂ))) := by
  have hab (w : Lˣ) : KPCubicHaar.abs L (w:L) = localAbs L w := by
    simp [KPCubicHaar.abs, localAbs, Units.ne_zero, Real.rpow_intCast]; rfl
  have hn : normPower L (x * Units.mk0 ((y:L)^3+(c:L)) hy) ρ =
      normPower L x ρ * Complex.exp (ρ *
        (Real.log (KPCubicHaar.abs L ((y:L)^3+(c:L))) : ℂ)) := by
    simp only [normPower, localAbs_mul,
      Real.log_mul (ne_of_gt (localAbs_pos L x))
        (ne_of_gt (localAbs_pos L (Units.mk0 _ hy))), Complex.ofReal_add,
      mul_add, Complex.exp_add]
    rw [← hab (Units.mk0 _ hy)]; rfl
  simp only [map_mul, hχ, mul_one, Units.val_mul, Units.val_mk0, hn]
  have he : Complex.exp (ρ * (Real.log (KPCubicHaar.abs L ((y:L)^3+(c:L))) : ℂ)) *
      Complex.exp (-ρ * (Real.log (KPCubicHaar.abs L ((y:L)^3+(c:L))) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination -(φ ((x:L)*((y:L)^3+(c:L))) * (χ x:ℂ) *
    KPCubicExpansion.omega L t y * normPower L x ρ) * he

open scoped Classical in
private lemma shifted_product_of_scalar_estimates
    (L : Type*) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L]
    (dx : Measure L) [dx.IsAddHaarMeasure]
    (χ : Lˣ →* ℂˣ) (φ : L → ℂ) (t : ℂˣ) (ρ : ℂ) (c : Lˣ)
    (hχ : ∀ (y : Lˣ) (hy : (y:L)^3+(c:L) ≠ 0),
      χ (Units.mk0 ((y:L)^3+(c:L)) hy) = 1)
    (hm : Integrable (fun x : Lˣ => φ (x:L)*(χ x:ℂ)*normPower L x ρ)
      (KPCubicHaar.multiplicativeHaar L dx))
    (hb : Integrable (fun y : Lˣ => if (y:L)^3+(c:L)=0 then 0 else
      KPCubicExpansion.omega L t y * Complex.exp (-ρ *
        (Real.log (KPCubicHaar.abs L ((y:L)^3+(c:L))) : ℂ)))
      (KPCubicHaar.multiplicativeHaar L dx)) :
    let μ := KPCubicHaar.multiplicativeHaar L dx
    let g : Lˣ×Lˣ → ℂ := fun xy => φ ((xy.1:L)*((xy.2:L)^3+(c:L))) *
      (χ xy.1:ℂ)*KPCubicExpansion.omega L t xy.2*normPower L xy.1 ρ
    Integrable g (μ.prod μ) ∧
      (∫ y : Lˣ, (∫ x : Lˣ, g (x,y) ∂μ) ∂μ) =
      (∫ x : Lˣ, φ (x:L)*(χ x:ℂ)*normPower L x ρ ∂μ) *
      (∫ y : Lˣ, if (y:L)^3+(c:L)=0 then 0 else
        KPCubicExpansion.omega L t y * Complex.exp (-ρ *
          (Real.log (KPCubicHaar.abs L ((y:L)^3+(c:L))) : ℂ)) ∂μ) := by
  classical
  let _ := IsTopologicalAddGroup.rightUniformSpace L
  let _ := isUniformAddGroup_of_addCommGroup (G := L)
  let _ : BorelSpace Lˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace L) = borel Lˣ
    rw [@BorelSpace.measurable_eq L _ _ _, Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  let μ := KPCubicHaar.multiplicativeHaar L dx
  let _ : SigmaFinite μ := KPJointRegulator.MellinBetaIntegrability.multiplicativeHaar_sigmaFinite L dx
  let m := fun x : Lˣ => φ (x:L)*(χ x:ℂ)*normPower L x ρ
  let β := fun y : Lˣ => if (y:L)^3+(c:L)=0 then (0:ℂ) else
    KPCubicExpansion.omega L t y * Complex.exp (-ρ *
      (Real.log (KPCubicHaar.abs L ((y:L)^3+(c:L))) : ℂ))
  let _ := KPJointRegulator.MellinBetaIntegrability.localField_secondCountable L
  let a := fun y : Lˣ => if hy : (y:L)^3+(c:L)=0 then (1:Lˣ) else
    Units.mk0 ((y:L)^3+(c:L)) hy
  have ha : Measurable a := shifted_unit_measurable L c
  have hp := shifted_tensor_skew L dx m β hm hb a ha
  have hr : ∀ᵐ y : Lˣ ∂μ, (y:L)^3+(c:L) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using shifted_roots_null_generic L dx c
  have hform : ∀ (x y : Lˣ), (y:L)^3+(c:L) ≠ 0 →
      φ ((x:L)*((y:L)^3+(c:L)))*(χ x:ℂ)*KPCubicExpansion.omega L t y*normPower L x ρ =
        m (x*a y)*β y := by
    intro x y hy
    dsimp [m, β, a]
    rw [dite_eq_right hy, ite_eq_right hy]
    exact shifted_fiber_formula L χ φ t ρ c x y hy (hχ y hy)
  have hprod := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hr
  refine ⟨hp.1.congr ?_, ?_⟩
  · filter_upwards [hprod] with xy hxy
    exact (hform xy.1 xy.2 hxy).symm
  · change (∫ y : Lˣ, (∫ x : Lˣ,
      φ ((x:L)*((y:L)^3+(c:L)))*(χ x:ℂ)*KPCubicExpansion.omega L t y*normPower L x ρ
        ∂μ) ∂μ) = _
    rw [← hp.2]
    apply integral_congr_ae
    filter_upwards [hr] with y hy
    apply integral_congr_ae
    filter_upwards [] with x
    exact hform x y hy

open scoped Classical in
private lemma actual_shifted_product
    (dx : Measure (LocalField F q)) [dx.IsAddHaarMeasure]
    (c : (LocalField F q)ˣ) (φ : LocalField F q → ℂ)
    (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (t : ℂˣ) (ρ : ℂ) (hcone : KPJointRegulator.cone (LocalField F q) t ρ) :
    let μ := KPCubicHaar.multiplicativeHaar (LocalField F q) dx
    let χ := fun x : (LocalField F q)ˣ =>
      (KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ)
    let g := fun xy : (LocalField F q)ˣ×(LocalField F q)ˣ =>
      φ ((xy.1:LocalField F q)*((xy.2:LocalField F q)^3+(c:LocalField F q))) *
        χ xy.1*KPCubicExpansion.omega (LocalField F q) t xy.2*
        normPower (LocalField F q) xy.1 ρ
    Integrable g (μ.prod μ) ∧
      (∫ y : (LocalField F q)ˣ, (∫ x : (LocalField F q)ˣ, g (x,y) ∂μ) ∂μ) =
      (∫ x : (LocalField F q)ˣ, φ (x:LocalField F q)*χ x*normPower (LocalField F q) x ρ ∂μ) *
      (∫ y : (LocalField F q)ˣ, if (y:LocalField F q)^3+(c:LocalField F q)=0 then 0 else
        KPCubicExpansion.omega (LocalField F q) t y * Complex.exp (-ρ *
          (Real.log (KPCubicHaar.abs (LocalField F q) ((y:LocalField F q)^3+(c:LocalField F q))) : ℂ)) ∂μ) := by
  let B : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) c
      map_one' := KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 c
      map_mul' := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 c }
  let χ := (KPExceptionalRaw.ordinaryIota F ζ hζ).comp B
  have hs : ∀ (y : (LocalField F q)ˣ) (hy : (y:LocalField F q)^3+(c:LocalField F q) ≠ 0),
      χ (Units.mk0 ((y:LocalField F q)^3+(c:LocalField F q)) hy) = 1 := by
    intro y hy
    change KPExceptionalRaw.ordinaryIota F ζ hζ
      (KPHilbert.B3 F ζ hζ (Sum.inr q) c (Units.mk0 _ hy)) = 1
    rw [steinberg_shifted_cube F ζ hζ q c y hy, map_one]
  exact shifted_product_of_scalar_estimates (LocalField F q) dx χ φ t ρ c hs
    (actual_twisted_mellin_integrable F ζ hζ q dx c φ hφ hcφ ρ hcone.1)
    (actual_shifted_beta_integrable F q dx c t ρ hcone)

private lemma units_borel_generic (L : Type*) [Field L] [TopologicalSpace L]
    [MeasurableSpace L] [BorelSpace L] [ContinuousInv₀ L] : BorelSpace Lˣ := by
  constructor
  unfold Units.instMeasurableSpace
  rw [@BorelSpace.measurable_eq L _ _ _, ← borel_comap,
    ← Units.isEmbedding_val₀.isInducing.eq_induced]

private lemma cube_shear_integrable
    (L : Type*) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L]
    (dx : Measure L) [dx.IsAddHaarMeasure]
    (κ : KPCubicUnitIndices.Integers L) (hκ : IsPrimitiveRoot κ 3)
    (g : Lˣ×Lˣ → ℂ) (hg : Integrable g
      ((KPCubicHaar.multiplicativeHaar L dx).prod (KPCubicHaar.multiplicativeHaar L dx)))
    (a : Lˣ) :
    Integrable (fun uv : Lˣ×Lˣ => g (a*uv.2^3,uv.1/uv.2))
      ((KPCubicHaar.multiplicativeHaar L dx).prod (KPCubicHaar.multiplicativeHaar L dx)) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace L
  let _ := isUniformAddGroup_of_addCommGroup (G := L)
  let _ : BorelSpace Lˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace L) = borel Lˣ
    rw [@BorelSpace.measurable_eq L _ _ _, Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  let _ := KPJointRegulator.MellinBetaIntegrability.localField_secondCountable L
  let _ : SecondCountableTopology Lˣ := Units.isEmbedding_val₀.secondCountableTopology
  let μ := KPCubicHaar.multiplicativeHaar L dx
  let _ : SigmaFinite μ := KPJointRegulator.MellinBetaIntegrability.multiplicativeHaar_sigmaFinite L dx
  have hc : IsCompact (KPCubicUnitIndices.Integers L : Set L) :=
    IsNonarchimedeanLocalField.isCompact_closedBall L 1
  have ho : IsOpen (KPCubicUnitIndices.Integers L : Set L) := Valued.isOpen_integer L
  have hp : 0 < dx (KPCubicUnitIndices.Integers L : Set L) := ho.measure_pos (μ := dx) ⟨0, by simp⟩
  let _ : μ.IsHaarMeasure := (kp_rankone_cubic_haar_power_measure L dx _
    (ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hc.measure_lt_top.ne).symm).1
  let C := CubicCharacters.cubes Lˣ
  let A : Lˣ → Lˣ := fun v => a*v^3
  have hcub := KPCubicHaarTransport.cube_pushforward L κ hκ dx
  change Measure.map (fun v : Lˣ => v^3) μ =
    ENNReal.ofReal ((C.index : ℝ)/3) • μ.restrict (C : Set Lˣ) at hcub
  have hmap : Measure.map A μ = ENNReal.ofReal ((C.index : ℝ)/3) •
      Measure.map (fun v : Lˣ => a*v) (μ.restrict (C : Set Lˣ)) := by
    change Measure.map ((fun v : Lˣ => a*v) ∘ (fun v : Lˣ => v^3)) μ = _
    rw [← Measure.map_map (measurable_const_mul a) (continuous_pow 3).measurable,
      hcub, Measure.map_smul _ (measurable_const_mul a).aemeasurable]
  have hprod : Measure.map (fun xy : Lˣ×Lˣ => (A xy.1,xy.2)) (μ.prod μ) ≤
      ENNReal.ofReal ((C.index : ℝ)/3) • (μ.prod μ) := by
    change Measure.map (Prod.map A id) (μ.prod μ) ≤ _
    rw [← Measure.map_prod_map μ μ (by fun_prop) measurable_id, Measure.map_id, hmap,
      Measure.prod_smul_left]
    apply smul_le_smul_left
    have hm : Measure.map (fun v : Lˣ => a*v) (μ.restrict (C : Set Lˣ)) ≤ μ := by
      calc
        _ ≤ Measure.map (fun v : Lˣ => a*v) μ :=
          Measure.map_mono Measure.restrict_le_self (measurable_const_mul a)
        _ = μ := map_mul_left_eq_self μ a
    exact Measure.prod_mono hm le_rfl
  have htarget : Integrable g (Measure.map (fun xy : Lˣ×Lˣ => (A xy.1,xy.2)) (μ.prod μ)) :=
    (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hprod
  have hi := (integrable_map_measure htarget.aestronglyMeasurable (by fun_prop)).mp htarget
  have hs := (measurePreserving_prod_inv_mul_swap μ μ).integrable_comp hi.aestronglyMeasurable
  have hh := hs.mpr hi
  apply hh.congr
  filter_upwards [] with uv
  simp only [Function.comp_apply, A]
  congr 2
  simp [div_eq_mul_inv, mul_comm]

private lemma winv (K : Type*) [Field K] : (KubotaRankTwo.w K)⁻¹ = KubotaRankTwo.d K (-1) (-1) * KubotaRankTwo.w K := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma Xwinv (K : Type*) [Field K] : KubotaRankTwo.X K (KubotaRankTwo.w K)⁻¹ = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Xwnw (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K ((KubotaRankTwo.w K)⁻¹ * KubotaRankTwo.n K (-((v⁻¹ : Kˣ) : K)) * (KubotaRankTwo.w K)⁻¹) = -v⁻¹ := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply, Units.ne_zero]

private lemma BoneL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 a
private lemma BoneR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a
private lemma BnegR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a (-1) = 1 :=
  (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.2.1
private lemma sigmanR (g : KubotaRankTwo.GL2 (LocalField F q)) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q) g (KubotaRankTwo.n (LocalField F q) s) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, BoneL, BoneR]
private lemma sigww : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    (KubotaRankTwo.w (LocalField F q)) (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwinv, BoneL, BoneR]
private lemma sigwnw (v : (LocalField F q)ˣ) : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)))
    (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwnw, KubotaRankTwo.X_mul_n,
    Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w, inv_one, one_mul,
    mul_one, one_pow]
  have hr : (-v⁻¹) / (-1) = v⁻¹ := by simp
  rw [hr, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 v⁻¹ |>.1, BoneL]
  simp
private lemma Xdnw (K : Type*) [Field K] (v : Kˣ) (s : K) :
    KubotaRankTwo.X K (KubotaRankTwo.d K (v ^ 2) 1 * KubotaRankTwo.n K s * (KubotaRankTwo.w K)⁻¹) = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Bselfpow (a : (LocalField F q)ˣ) (m n : ℤ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (a ^ m) (a ^ n) = 1 := by
  let BL (b : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun x => KPHilbert.B3 F ζ hζ (Sum.inr q) x b
      map_one' := BoneL F ζ hζ q b
      map_mul' := fun x y => (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 x y b }
  let BR : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) a
      map_one' := BoneR F ζ hζ q a
      map_mul' := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a }
  change BL (a ^ n) (a ^ m) = 1
  rw [map_zpow]
  change (BR (a ^ n)) ^ m = 1
  rw [map_zpow]
  change (KPHilbert.B3 F ζ hζ (Sum.inr q) a a ^ n) ^ m = 1
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.1]
  simp
private lemma BnegL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) (-1) a = 1 := by
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1, BnegR]
  simp
private lemma sigdnw (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) s)
      (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xdnw, KubotaRankTwo.X_mul_n,
    KubotaRankTwo.X_d, Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, div_one, one_mul, one_pow]
  rw [BnegL, BoneR]
  simp
private lemma Xscalar (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v) = v := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.scalar]
private lemma Xscalar_mul (K : Type*) [Field K] (v : Kˣ) (g : KubotaRankTwo.GL2 K) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) = v * KubotaRankTwo.X K g := by
  classical
  apply Units.ext
  simp only [KubotaRankTwo.X, Units.val_mk0, Units.val_mul]
  unfold KubotaRankTwo.x
  have he (i j : Fin 2) : (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) i j = (v : K) * g i j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.scalar]
  rw [he 1 0, he 1 1]
  simp only [mul_eq_zero, v.ne_zero, false_or]
  split_ifs <;> rfl
private lemma sigscalar (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) v⁻¹)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        (KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) s) = 1 := by
  change KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((Matrix.GeneralLinearGroup.scalar (Fin 2)) v⁻¹) _ = 1
  unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
  simp only [Xscalar_mul, Xscalar,
    KubotaRankTwo.X_mul_n, Xdnw,
    KubotaRankTwo.det,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, inv_one, mul_one]
  have h1 : v⁻¹ * (-1) / v⁻¹ = -1 := by simp
  rw [h1, BnegL]
  have hB : KPHilbert.B3 F ζ hζ (Sum.inr q) (v⁻¹ ^ 2) (v ^ 2) = 1 := by
    convert Bselfpow F ζ hζ q v (-2) 2 using 1 <;> simp
  simp only [map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, ← inv_pow, hB, one_pow]
private lemma kappa_eq_one (v : (LocalField F q)ˣ) (s : LocalField F q) : kappa F ζ hζ q v s = 1 := by
  rw [kappa, bruhatLeft, bruhatRight, signedWeyl_eq_prescribed_signed]
  have he : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).epsilon = 1 := fun _ => rfl
  have hg : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).g = Matrix.GeneralLinearGroup.scalar (Fin 2) x := fun _ => rfl
  simp only [KPLocalCover.mul_epsilon, KPLocalCover.inv_epsilon, KPLocalCover.mul_g,
    KPLocalCover.inv_g, KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.N,
    KPStandardLocalRootLifts.A, he, hg,
    KPLocalCover.sectionMap_epsilon, KPLocalCover.sectionMap_g]
  simp only [sigww F ζ hζ q, sigmanR F ζ hζ q, sigwnw F ζ hζ q,
    sigdnw F ζ hζ q, sigscalar F ζ hζ q, one_mul, mul_one,
    inv_one, div_one]

private lemma center_lc {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
    [CommGroup D] [Finite D] (T : LocalHeisenbergData H₀ D) (f : CenterModule T) : IsLocallyConstant f.val := by
 let J : Subgroup H₀ := T.ω.toMonoidHom.ker.map T.C.subtype
 have hJ : IsOpen (J : Set H₀) := by
   exact T.center_open.isOpenMap_subtype_val _ T.character_kernel_open
 rw [IsLocallyConstant.iff_eventually_eq]
 intro h
 have hc : Continuous (fun y : H₀ => y * h⁻¹) := continuous_id.mul continuous_const
 have hn : ∀ᶠ y in nhds h, y * h⁻¹ ∈ J :=
   hc.continuousAt.preimage_mem_nhds (by simpa using hJ.mem_nhds J.one_mem)
 filter_upwards [hn] with y hy
 obtain ⟨c, hc, he⟩ := hy
 have hw : T.ω c = 1 := hc
 have hf := f.property c h
 change (c : H₀) = y * h⁻¹ at he
 have hey : (c : H₀) * h = y := by rw [he]; group
 simpa [hey, hw] using hf

private lemma root_cont {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
    [CommGroup D] [Finite D] (T : LocalHeisenbergData H₀ D)
    (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
    (P : Polarization T) (B : Binding F ζ hζ q A P) : Continuous B.rootTorus := by
 have hc := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
   (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2
 have ht : Continuous (fun v => A.torus (B.rootTorus v)) := by
   apply Continuous.subtype_mk
   change Continuous (fun v => (A.torus (B.rootTorus v) : Cover F ζ hζ q))
   simp_rw [B.torus_eq]
   exact hc.comp (continuous_id.pow 2)
 have he : B.rootTorus = fun v => A.retract (A.torus (B.rootTorus v)) := by
   funext v; exact (A.retract_torus _).symm
 rw [he]
 exact A.retract_continuous.comp ht
private lemma normPower_cont_units
    (L : Type*) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L] (ρ : ℂ) : Continuous (fun x : Lˣ => normPower L x ρ) := by
  have hab (x : Lˣ) : KPCubicHaar.abs L (x:L) = localAbs L x := by
    simp [KPCubicHaar.abs, localAbs, Units.ne_zero, Real.rpow_intCast]; rfl
  have he := KPJointRegulator.mellin_continuous L (fun _ => 1) (IsLocallyConstant.const (1:ℂ)) ρ
  change Continuous (fun x : Lˣ => (1:ℂ)*Complex.exp (ρ*(Real.log (KPCubicHaar.abs L (x:L)) : ℂ))) at he
  simpa only [one_mul,normPower,hab] using he

private lemma raw_kernel_continuous
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg) [DecidableEq S.D]
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d)=d) (d:S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (s ρ:ℂ)
    (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    Continuous (fun z : (LocalField F q)ˣ×(LocalField F q)ˣ =>
      doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d φ s ρ h z.1 z.2 1 1) := by
  let V := (centerCoordinates S.heisenberg rep hrep).symm (Pi.single d (1:ℂ))
  have hr := root_cont F ζ hζ q S.heisenberg S.borel P (S.openCell P)
  have hc := (center_lc S.heisenberg V).continuous.comp
    (((continuous_const : Continuous (fun _ : (LocalField F q)ˣ×(LocalField F q)ˣ => h)).mul (S.borel.weyl.continuous.comp (hr.comp continuous_snd))).mul
      (hr.comp continuous_fst))
  have hn1 : Continuous (fun z : (LocalField F q)ˣ×(LocalField F q)ˣ => normPower (LocalField F q) (z.2^2) (-s)) := (normPower_cont_units (LocalField F q) (-s)).comp (continuous_snd.pow 2)
  have hn2 : Continuous (fun z : (LocalField F q)ˣ×(LocalField F q)ˣ => normPower (LocalField F q) (z.1^2) s) := (normPower_cont_units (LocalField F q) s).comp (continuous_fst.pow 2)
  have hn3 : Continuous (fun z : (LocalField F q)ˣ×(LocalField F q)ˣ => normPower (LocalField F q) z.2 ρ) := (normPower_cont_units (LocalField F q) ρ).comp continuous_snd
  have hf : Continuous (fun z : (LocalField F q)ˣ×(LocalField F q)ˣ => φ ((z.1:LocalField F q)+(z.2:LocalField F q))) := hφ.continuous.comp ((Units.continuous_val.comp continuous_fst).add
    (Units.continuous_val.comp continuous_snd))
  have he : (fun z : (LocalField F q)ˣ×(LocalField F q)ˣ =>
      doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d φ s ρ h z.1 z.2 1 1) =
    (fun z => normPower (LocalField F q) (z.2^2) (-s)*normPower (LocalField F q) (z.1^2) s*
      (φ ((z.1:LocalField F q)+(z.2:LocalField F q)) * V.val
        (h*S.borel.weyl ((S.openCell P).rootTorus z.2)*(S.openCell P).rootTorus z.1))*
        normPower (LocalField F q) z.2 ρ) := by
    funext z
    simp only [doubleKernel,reverseIncrement,sourceTranslation,one_pow,mul_one,
      kappa_eq_one F ζ hζ q,map_one,Units.val_one,one_mul]
    simp only [map_smul]
    rfl
  rw [he]
  exact (hn1.mul hn2).mul (hf.mul hc) |>.mul hn3

private theorem actual_iterated_kernel
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    [DecidableEq S.D]
    (dx : Measure (LocalField F q)) [dx.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel S.iwasawa dx)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r t : ℂˣ)
    (ht : (t : ℂ) = (residueCardinality (LocalField F q) : ℂ)⁻¹ * (r : ℂ)^6)
    (ρ : ℂ) (hcone : KPJointRegulator.cone (LocalField F q) t ρ)
    (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    KPRankOneReverseRegulatorShells.H F ζ hζ q S.heisenberg S.borel P
      S.iwasawa dx J (S.openCell P) rep hrep d φ hφ hcφ r ρ h =
      ∫ η : (LocalField F q)ˣ, (∫ ξ : (LocalField F q)ˣ,
        doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
          rep hrep d φ (KPRankOneReverseRegulatorShells.additiveParameter F q r) ρ
            h ξ η 1 1 ∂KPCubicHaar.multiplicativeHaar (LocalField F q) dx)
              ∂KPCubicHaar.multiplicativeHaar (LocalField F q) dx := by
  have hz := KPRankOneLiftedDiagonal.joint_cone_forward_convergence F q r t
    (by exact ht) ρ hcone
  have he (e : rootsOfUnity 3 F) : (S.openCell P).centralTorus e = (S.central e : _) := by
    apply Subtype.val_injective
    rw [← S.torus_full, (S.openCell P).central_eq, S.central_actual]
  have hm : ∀ e, (S.openCell P).centralTorus e ∈ S.heisenberg.C := by
    intro e; rw [he]; exact (S.central e).property
  have hc : ∀ e, S.heisenberg.ω ⟨(S.openCell P).centralTorus e, hm e⟩ =
      (S.openCell P).eta e := by
    intro e
    rw [S.openCell_ordinary]
    convert S.central_character e using 1
    congr 1
    apply Subtype.val_injective
    exact he e
  rw [KPRankOneLiftedDiagonal.center_iterated_kernel F ζ hζ q S.heisenberg
    S.borel P S.iwasawa dx J (S.openCell P) hm hc rep hrep d φ hφ hcφ r ρ hz h]
  apply integral_congr_ae
  filter_upwards [] with η
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [doubleKernel, reverseIncrement, sourceTranslation, one_pow, mul_one,
    Units.val_one]
  rw [add_comm]

open scoped Classical in

theorem actual_full_H_joint_factorization
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    [DecidableEq S.D]
    (dx : Measure (LocalField F q)) [dx.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel S.iwasawa dx)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r t : ℂˣ)
    (ht : (t : ℂ) = (residueCardinality (LocalField F q) : ℂ)⁻¹ * (r : ℂ) ^ 6)
    (ρ : ℂ) (hcone : KPJointRegulator.cone (LocalField F q) t ρ)
    (cRep : KPLocalTorus.CubeClasses (LocalField F q)ˣ → (LocalField F q)ˣ)
    (hcRep : ∀ k, QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ)
      (cRep k) = k) :
    letI : Fintype S.D := Fintype.ofFinite S.D
    letI : Fintype (KPLocalTorus.CubeClasses (LocalField F q)ˣ) :=
      Fintype.ofEquiv S.D S.cubeClassEquiv.toEquiv
    let μ := KPCubicHaar.multiplicativeHaar (LocalField F q) dx
    let s := KPRankOneReverseRegulatorShells.additiveParameter F q r
    let M : (LocalField F q)ˣ → ℂ := fun c =>
      ∫ x : (LocalField F q)ˣ,
        φ (x : LocalField F q) *
          (KPExceptionalRaw.ordinaryIota F ζ hζ
            (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ) *
          normPower (LocalField F q) x ρ ∂μ
    let β : (LocalField F q)ˣ → ℂ := fun c =>
      ∫ y : (LocalField F q)ˣ,
        if (y : LocalField F q) ^ 3 + (c : LocalField F q) = 0 then 0 else
          KPCubicExpansion.omega (LocalField F q) t y *
            Complex.exp (-ρ * (Real.log (KPCubicHaar.abs (LocalField F q)
              ((y : LocalField F q) ^ 3 + (c : LocalField F q))) : ℂ)) ∂μ
    let U : (LocalField F q)ˣ → KPExceptionalRaw.actualTorus F ζ hζ q → ℂ :=
      fun c h => doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d (fun _ => 1) s 0 h 1 c 1 1
    (∀ (a b : (LocalField F q)ˣ) (h : KPExceptionalRaw.actualTorus F ζ hζ q),
      Integrable (fun uv : (LocalField F q)ˣ × (LocalField F q)ˣ =>
        doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
          rep hrep d φ s ρ h a b uv.1 uv.2) (μ.prod μ)) ∧
    ∀ h : KPExceptionalRaw.actualTorus F ζ hζ q,
      KPRankOneReverseRegulatorShells.H F ζ hζ q S.heisenberg S.borel P
          S.iwasawa dx J (S.openCell P) rep hrep d φ hφ hcφ r ρ h =
        (KPCubicHaar.abs (LocalField F q) (3 : LocalField F q) / 3 : ℝ) *
          ∑ k : KPLocalTorus.CubeClasses (LocalField F q)ˣ,
            U (cRep k) h * normPower (LocalField F q) (cRep k) ρ *
              M (cRep k) * β (cRep k) := by
  classical
  letI : Fintype S.D := Fintype.ofFinite S.D
  letI : Fintype (KPLocalTorus.CubeClasses (LocalField F q)ˣ) :=
    Fintype.ofEquiv S.D S.cubeClassEquiv.toEquiv
  let _ : BorelSpace (LocalField F q)ˣ := units_borel_generic (LocalField F q)
  let _ := KPJointRegulator.MellinBetaIntegrability.localField_secondCountable (LocalField F q)
  let _ : SecondCountableTopology (LocalField F q)ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let μ := KPCubicHaar.multiplicativeHaar (LocalField F q) dx
  let _ : SigmaFinite μ := KPJointRegulator.MellinBetaIntegrability.multiplicativeHaar_sigmaFinite (LocalField F q) dx
  let s := KPRankOneReverseRegulatorShells.additiveParameter F q r
  let g := fun (c : (LocalField F q)ˣ) (xy : (LocalField F q)ˣ×(LocalField F q)ˣ) =>
    φ ((xy.1:LocalField F q)*((xy.2:LocalField F q)^3+(c:LocalField F q))) *
      (KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c xy.1) : ℂ) *
      KPCubicExpansion.omega (LocalField F q) t xy.2 * normPower (LocalField F q) xy.1 ρ
  let U := fun (c : (LocalField F q)ˣ) (h : KPExceptionalRaw.actualTorus F ζ hζ q) =>
    doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P) rep hrep d
      (fun _ => 1) s 0 h 1 c 1 1
  have hr : (r:ℂ) = KPRankOneRootParameter.r (LocalField F q) s :=
    (KPRankOneReverseRegulatorShells.root_parameter_additiveParameter F q r).symm
  have hg (c : (LocalField F q)ˣ) : Integrable (g c) (μ.prod μ) :=
    (actual_shifted_product F ζ hζ q dx c φ hφ hcφ t ρ hcone).1
  have hp := hζ.pow (by norm_num : 0 < 12) (by norm_num : 12 = 4*3)
  have hpK : IsPrimitiveRoot (algebraMap F (LocalField F q) (ζ^4)) 3 :=
    hp.map_of_injective (algebraMap F (LocalField F q)).injective
  have hv : ValuativeRel.valuation (LocalField F q) (algebraMap F (LocalField F q) (ζ^4)) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by norm_num : (3:ℕ)≠0)).mp
    rw [← map_pow, hpK.pow_eq_one, map_one]
  let κ : KPCubicUnitIndices.Integers (LocalField F q) := ⟨_, hv.le⟩
  have hκ : IsPrimitiveRoot κ 3 := hpK.of_map_of_injective
    (f := (KPCubicUnitIndices.Integers (LocalField F q)).subtype) Subtype.val_injective
  have hpoint (a b u v : (LocalField F q)ˣ) (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
      doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d φ s ρ h a b u v =
      normPower (LocalField F q) (b/a) ρ * U (b/a) h * g (b/a) (a*v^3,u/v) := by
    rw [actual_doubleKernel_all_ratios F ζ hζ q S P rep hrep d φ s ρ r t hr ht]
    dsimp [g,U]
    ring
  constructor
  · intro a b h
    have hi := cube_shear_integrable (LocalField F q) dx κ hκ (g (b/a)) (hg _) a
    have hh := hi.const_mul (normPower (LocalField F q) (b/a) ρ * U (b/a) h)
    apply hh.congr
    filter_upwards [] with uv
    exact (hpoint a b uv.1 uv.2 h).symm
  · intro h
    let f : (LocalField F q)ˣ×(LocalField F q)ˣ → ℂ := fun z =>
      doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d φ s ρ h z.1 z.2 1 1
    let T := fun (c : (LocalField F q)ˣ) (xy : (LocalField F q)ˣ×(LocalField F q)ˣ) =>
      (xy.1*xy.2^3,c*xy.1)
    have hT (c : (LocalField F q)ˣ) : Measurable (T c) := by
      dsimp [T]; fun_prop
    have hcomp (c : (LocalField F q)ˣ) :
        (fun xy => f (T c xy)) = (fun xy => normPower (LocalField F q) c ρ * U c h * g c xy) := by
      funext xy
      have he : f (T c xy) = doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d φ s ρ h xy.1 (c*xy.1) xy.2 1 := by
        dsimp [f,T,doubleKernel,reverseIncrement,sourceTranslation]
        simp
      rw [he,hpoint]
      simp [U,g,div_eq_mul_inv,mul_assoc]
    have hc : Continuous f := raw_kernel_continuous F ζ hζ q S P rep hrep d φ hφ s ρ h
    have hmapint (c : (LocalField F q)ˣ) : Integrable f (Measure.map (T c) (μ.prod μ)) := by
      apply (integrable_map_measure hc.aestronglyMeasurable (hT c).aemeasurable).mpr
      change Integrable (fun xy => f (T c xy)) _
      rw [hcomp]
      exact (hg c).const_mul _
    have hpush := actual_cube_ratio_pushforward F q dx κ hκ cRep hcRep
    change μ.prod μ = ENNReal.ofReal (KPCubicHaar.abs (LocalField F q) 3/3) •
      ∑ k, Measure.map (T (cRep k)) (μ.prod μ) at hpush
    have hf : Integrable f (μ.prod μ) := by
      rw [hpush]
      apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
      exact (integrable_finsetSum_measure).mpr (fun k _ => hmapint (cRep k))
    rw [actual_iterated_kernel F ζ hζ q S P dx J rep hrep d φ hφ hcφ r t ht ρ hcone h]
    change (∫ η : (LocalField F q)ˣ, (∫ ξ : (LocalField F q)ˣ, f (ξ,η) ∂μ) ∂μ) = _
    rw [← integral_prod_symm f hf, hpush, integral_smul_measure, integral_finsetSum_measure]
    · have hδ : 0 < KPCubicHaar.abs (LocalField F q) (3:LocalField F q) := KPCubicHaar.abs_pos _ (by norm_num)
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Complex.real_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_map (hT _).aemeasurable hc.aestronglyMeasurable, hcomp,
        integral_const_mul, integral_prod_symm _ (hg _)]
      rw [(actual_shifted_product F ζ hζ q dx (cRep k) φ hφ hcφ t ρ hcone).2]
      dsimp [U]
      ring
    · intro k hk
      exact hmapint (cRep k)

end
end DedekindZetaZeroFree.KPActualFullKernelArithmetic

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.CubicShellCoefficientsAndBorelPhases
section







section

noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetBruhatTests.Raw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem relative_borel_retract_actual
    (u : (LocalField F q)ˣ) (b : BL F ζ hζ q S P)
    (hb : (b : ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q)
          (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ))) :
    ((retractL F ζ hζ q S P b).val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)) := by
  let a : actualTorus F ζ hζ q :=
    ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)), by
      refine ⟨KubotaRankTwo.d (LocalField F q) (u⁻¹ ^ (2 : ℕ)) 1, ?_, ?_, ?_⟩
      · rfl
      · simp [KubotaRankTwo.d]
      · simp [KubotaRankTwo.d]⟩
  let n := S.borel.upperRoot
    (Multiplicative.ofAdd (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q))
  have hn : (n : ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q)
        (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) :=
    (S.openCell P).upper_eq _
  have he : inBorel F ζ hζ q S P b = n * S.borel.torus a := by
    apply Subtype.ext
    change (b : ActualCover F ζ hζ q) = (n : ActualCover F ζ hζ q) * _
    rw [hb, hn, S.torus_full]
  have hr : (retractL F ζ hζ q S P b).val = a := by
    change S.borel.retract (inBorel F ζ hζ q S P b) = a
    rw [he, map_mul, S.borel.retract_upperRoot, S.borel.retract_torus, one_mul]
  exact congrArg Subtype.val hr

theorem relative_borel_weyl_retract_actual
    (hP : IsTamePolarization F ζ hζ q S P)
    (u : (LocalField F q)ˣ) (b : BL F ζ hζ q S P)
    (hb : (b : ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q)
          (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ))) :
    ((weylHL F ζ hζ q S P hP (retractL F ζ hζ q S P b)).val :
        ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u ^ (2 : ℕ)) := by
  change (S.borel.weyl (retractL F ζ hζ q S P b).val : ActualCover F ζ hζ q) = _
  rw [← S.torus_full, S.borel.weyl_from_lift, S.torus_full,
    (S.openCell P).weyl_eq, relative_borel_retract_actual F ζ hζ q S P u b hb]
  simpa only [KPRankOneOpenCellKernel.signedWeyl,
    KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW,
    inv_pow, inv_inv] using
    ActualFiniteBorel.Geometry.signedW_conjugates_A F ζ hζ q (u⁻¹ ^ (2 : ℕ))

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeLiteral KPTameTransposeKernelUnfolding

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

private theorem relative_borel_cubic_radial_value
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (v : (KPTameCompact.O F q)ˣ) (y u : (LocalField F q)ˣ)
    (hu : u = KPTameCompact.unitInclusion F q v * y^3)
    (b : BL F ζ hζ q S P)
    (hb : (b : ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q)
          (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ))) :
    chi F ζ hζ q S P hP .minus b = normPower (LocalField F q) u (-(2/3 : ℂ)) := by
  have hp : KPPGLLocalCover.A F ζ hζ (Sum.inr q)
      (KPTameCompact.unitInclusion F q (v^2)) *
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) ((y^2)^3) =
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u^2) := by
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) _ ) *
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) _) = _
    rw [← map_mul, KPStandardLocalRootLifts.A_mul,
      ((KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1 _ _).2]
    simp only [one_pow, map_one, one_mul]
    congr 2
    rw [hu, mul_pow, map_pow]
    simp only [← pow_mul]

  have hw := relative_borel_weyl_retract_actual F ζ hζ q S P hP u b hb
  have he : (((weylHL F ζ hζ q S P hP (retractL F ζ hζ q S P b)).val) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) 1 *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q (v^2)) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) ((y^2)^3) := by
    rw [map_one, one_mul, hp]
    exact hw
  have hn := hnormalized (weylHL F ζ hζ q S P hP (retractL F ζ hζ q S P b)) 1 (v^2) (y^2) he
  simp only [map_one, Units.val_one, one_mul] at hn
  rw [chi, chiH, hn]
  have hc : S.borel.coordinate (retractL F ζ hζ q S P b).val = u⁻¹ ^ (2 : ℕ) := by
    exact S.coordinate_lift _ _ (relative_borel_retract_actual F ζ hζ q S P u b hb)
  rw [hc]
  have hv : localAbs (LocalField F q) (KPTameCompact.unitInclusion F q v) = 1 := by
    have hv' : valuation (LocalField F q) (KPTameCompact.unitInclusion F q v : LocalField F q) = 1 :=
      (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit v
    simp [localAbs, hv']
  have hAbs : localAbs (LocalField F q) u = localAbs (LocalField F q) (y^3) := by
    rw [hu, localAbs_mul, hv, one_mul]
  have hInv : localAbs (LocalField F q) u⁻¹ = (localAbs (LocalField F q) u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
  have hPow : localAbs (LocalField F q) ((y^2)^3) = localAbs (LocalField F q) (y^3) ^ 2 := by
    rw [← pow_mul, show (2:ℕ)*3 = 3*2 by norm_num, pow_mul, pow_two, localAbs_mul, pow_two]
  simp only [normPower]
  rw [hPow, show localAbs (LocalField F q) (u⁻¹^2) = (localAbs (LocalField F q) u)⁻¹^2 by
    rw [pow_two, localAbs_mul, hInv, pow_two]]
  rw [Real.log_pow, Real.log_pow, Real.log_inv, hAbs]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eventual_negative_cubic_shell_kernel_value
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
    IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π (0, 0)) m f →
    ∀ k : ℕ, ∀ v : (KPTameCompact.O F q)ˣ, ∀ u : (LocalField F q)ˣ,
    u = KPTameCompact.unitInclusion F q v * (π⁻¹ ^ k)^3 →
    ∀ b : BL F ζ hζ q S P,
    (b : ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q)
        (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)) →
    ∀ s : ℂ, ∀ x : LocalField F q,
    ((KPTameTransposeKernelUnfolding.deformedTest F ζ hζ q S P hP f s).val
      (KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) (u : LocalField F q) *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1 =
    normPower (LocalField F q) u (2*s-2/3) *
      (DiagonalLiftGeometry.diagonalAnchorTwist F ζ hζ q S π 0 s *
        (rootLevelSet F ζ hζ q m).indicator
          (fun _ => (1 : ℂ)) (x + 1 / (u : LocalField F q))) := by
  obtain ⟨M, hM⟩ := DiagonalLiftGeometry.eventual_deformed_test_kernel_profile F ζ hζ q S P hP htame π hπ
  refine ⟨M, fun m hm f hf k v u hu b hb s x => ?_⟩
  rw [hM m hm 0 f (by simpa only [Fin.val_zero, Int.ofNat_zero] using hf) u b hb s x,
    relative_borel_cubic_radial_value F ζ hζ q S P hP hnormalized v (π⁻¹^k) u hu b hb]
  simp only [Fin.val_zero, pow_zero, Units.val_one, one_div]
  have hi : localAbs (LocalField F q) u⁻¹ = (localAbs (LocalField F q) u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
  have hnp : normPower (LocalField F q) u (-(2/3 : ℂ)) *
      normPower (LocalField F q) (u⁻¹^2) (KPRankOneShellContinuation.sourceParameter .minus s) =
      normPower (LocalField F q) u (2*s-2/3) := by
    simp only [normPower, KPRankOneShellContinuation.sourceParameter]
    rw [pow_two, localAbs_mul, hi, ← pow_two, Real.log_pow, Real.log_inv, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hnp]
end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeLiteral KPTameTransposeKernelUnfolding
open KPRankOneRootParameter KPRankOneShellContinuation
open _root_.DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase renaming eventual_negative_cubic_shell_kernel_value → eventual_negative_cubic_shell_kernel_value
variable (F : Type) [Field F] [NumberField F]
 (q : HeightOneSpectrum (𝓞 F))

private theorem negative_cubic_radial_weight (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
   (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
 (k : ℕ) (v : (KPTameCompact.O F q)ˣ) (s : ℂ) :
 normPower (LocalField F q) (KPTameCompact.unitInclusion F q v * (π⁻¹ ^ k)^3) (2*s-2/3) =
 (residueCardinality (LocalField F q) : ℂ)⁻¹^(2*k) *
   (evaluationUnit (LocalField F q) .minus s : ℂ)^(6*k) := by
 have hAbs : localAbs (LocalField F q) (KPTameCompact.unitInclusion F q v * (π⁻¹ ^ k)^3) =
     (residueCardinality (LocalField F q) : ℝ) ^ (3*k) := by
   have hv : localAbs (LocalField F q) (KPTameCompact.unitInclusion F q v) = 1 := by
     have hv' : valuation (LocalField F q) (KPTameCompact.unitInclusion F q v : LocalField F q) = 1 :=
       (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit v
     simp [localAbs, hv']
   have hp : localAbs (LocalField F q) π = (residueCardinality (LocalField F q) : ℝ)⁻¹ := by
     simp [localAbs, hπ, Real.rpow_neg_one]
   have hi : localAbs (LocalField F q) π⁻¹ = (localAbs (LocalField F q) π)⁻¹ := by
     apply eq_inv_of_mul_eq_one_left
     rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
   have hpow (a : (LocalField F q)ˣ) (n : ℕ) : localAbs (LocalField F q) (a^n) = localAbs (LocalField F q) a ^ n := by
     induction n with
     | zero => simp [localAbs_one]
     | succ n hn => rw [pow_succ, localAbs_mul, hn, pow_succ]
   rw [localAbs_mul, hv, one_mul, hpow, hpow, hi, hp, inv_inv, ← pow_mul]
   congr 1
   omega
 have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast Nat.card_pos
 have hqexp : Complex.exp (Real.log (residueCardinality (LocalField F q) : ℝ)) =
     (residueCardinality (LocalField F q) : ℂ) := by
   rw [← Complex.ofReal_exp, Real.exp_log hq]
   simp
 unfold normPower
 rw [hAbs, Real.log_pow]
 change _ = _ * ((r (LocalField F q) s)⁻¹)^(6*k)
 rw [r, ← Complex.exp_neg, ← hqexp, ← Complex.exp_neg, ← Complex.exp_nat_mul,
   ← Complex.exp_nat_mul, ← Complex.exp_add]
 congr 1
 push_cast
 ring
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
 (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 (hP : IsTamePolarization F ζ hζ q S P)

theorem eventual_negative_cubic_shell_outer_mass_value
 (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
 (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
 (hnormalized : RawNormalizedExtension F ζ hζ q S P)
 (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
   (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
 ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
 IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π (0, 0)) m f →
 ∀ k : ℕ, ∀ v : (KPTameCompact.O F q)ˣ, ∀ u : (LocalField F q)ˣ,
 u = KPTameCompact.unitInclusion F q v * (π⁻¹ ^ k)^3 →
 ∀ b : BL F ζ hζ q S P,
 (b : ActualCover F ζ hζ q) =
   KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
   KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)) →
 ∀ s : ℂ,
 (∫ x in lowShell F q,
   ((deformedTest F ζ hζ q S P hP f s).val
     (kernelW (LocalField F q) S.borel .minus *
       KPPGLLocalCover.N F ζ hζ (Sum.inr q) (u : LocalField F q) *
       (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
         KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1 ∂μ) =
 ((residueCardinality (LocalField F q) : ℂ)⁻¹^(2*k) *
   (evaluationUnit (LocalField F q) .minus s : ℂ)^(6*k)) *
   (DiagonalLiftGeometry.diagonalAnchorTwist F ζ hζ q S π 0 s *
     (rootMass F ζ hζ q μ m : ℂ)) := by
 obtain ⟨M, hM⟩ := eventual_negative_cubic_shell_kernel_value F ζ hζ q S P hP htame hnormalized π hπ
 obtain ⟨D, hD⟩ := KPTameJacquetBruhatTests.BruhatGeometry.eventually_actual_raw_bruhat_geometry
   F ζ hζ q S P hP htame π hπ .minus
 refine ⟨max M D, fun m hm f hf k v u hu b hb s => ?_⟩
 obtain ⟨K, hK, hc, hn, hd, hr, ho, hz, hs, hchart⟩ := hD m ((le_max_right M D).trans hm)
 have hφ : Function.support ((rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ))) ⊆
     (valuation (LocalField F q)).integer := by
   intro x hx
   apply hs
   by_contra h
   exact hx (Set.indicator_of_notMem h _)
 have hp : KPCubicExpansion.valuationExponent (LocalField F q) π = 1 := by
   simp [KPCubicExpansion.valuationExponent, hπ]
 have hv : KPCubicExpansion.valuationExponent (LocalField F q) (KPTameCompact.unitInclusion F q v) = 0 :=
   KPCubicExpansion.valuationExponent_unit v
 have he : KPCubicExpansion.valuationExponent (LocalField F q) u = -(3*(k : ℤ)) := by
   rw [hu, KPCubicExpansion.valuationExponent_mul, hv, zero_add,
     ← zpow_natCast _ 3, KPCubicExpansion.valuationExponent_zpow,
     ← zpow_natCast _ k, KPCubicExpansion.valuationExponent_zpow,
     ← zpow_neg_one π, KPCubicExpansion.valuationExponent_zpow, hp]
   ring
 have hi : (u : LocalField F q)⁻¹ ∈ (valuation (LocalField F q)).integer := by
   rw [← Units.val_inv_eq_inv_val]
   rw [RootResidualGeometry.unit_mem_integer_iff_exponent_nonneg,
     ← zpow_neg_one u, KPCubicExpansion.valuationExponent_zpow, he]
   have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
   omega
 simp_rw [hM m ((le_max_left M D).trans hm) f hf k v u hu b hb s]
 rw [show normPower (LocalField F q) u (2*s-2/3) =
     (residueCardinality (LocalField F q) : ℂ)⁻¹^(2*k) *
       (evaluationUnit (LocalField F q) .minus s : ℂ)^(6*k) by
   rw [hu]
   exact negative_cubic_radial_weight F q π hπ k v s]
 rw [integral_const_mul, integral_const_mul]
 congr 2
 change (∫ x in (valuation (LocalField F q)).integer, _ ∂μ) = _
 rw [RootResidualGeometry.integral_integer_translate_of_support (LocalField F q) μ _ hφ _ (by simpa only [one_div] using hi)]
 rw [← integral_indicator (valuation (LocalField F q)).isClosed_integer.measurableSet]
 have hind : ((valuation (LocalField F q)).integer : Set (LocalField F q)).indicator
     ((rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ))) =
     (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ)) := by
   funext x
   by_cases hx : x ∈ (valuation (LocalField F q)).integer
   · simp [Set.indicator_of_mem hx]
   · have hx' : x ∉ rootLevelSet F ζ hζ q m := fun h => hx (hs h)
     simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
 have hmset : MeasurableSet (rootLevelSet F ζ hζ q m) := ho.measurableSet
 rw [hind, integral_indicator hmset]
 simp [rootMass, measureReal_def]
end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase

end

end

section
noncomputable section

namespace DedekindZetaZeroFree.KPTameTransposeBaseChart.AugmentationSteps.CubeShell

open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation
open KPTameTransposeLiteral

open _root_.DedekindZetaZeroFree.KPTameValuationCoordinates renaming unit_of_exponent_zero → unit_of_exponent_zero
open _root_.DedekindZetaZeroFree.NonarchimedeanHaarScaling renaming char_abs → char_abs
open _root_.DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RelativeBorelPhase renaming eventual_negative_cubic_shell_outer_mass_value → eventual_negative_cubic_shell_outer_mass_value
variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
private theorem shell_units (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
 (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
 (k : ℕ) (u : LocalField F q) (hu : u ∈ expandingReverseCubeShell F q k) :
 ∃ (v : (KPTameCompact.O F q)ˣ) (w : (LocalField F q)ˣ),
 (w : LocalField F q) = u ∧ w = KPTameCompact.unitInclusion F q v * (π⁻¹ ^ k)^3 := by
 change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  (valuation (LocalField F q) u) = WithZero.exp (3*(k : ℤ)) at hu
 have hn : u ≠ 0 := by
  intro h
  simpa [h] using hu.symm
 let w := Units.mk0 u hn
 have hw : KPCubicExpansion.valuationExponent (LocalField F q) w = -(3*(k : ℤ)) := by
  simp only [KPCubicExpansion.valuationExponent, w, Units.val_mk0, hu, WithZero.log_exp]
 have hp : KPCubicExpansion.valuationExponent (LocalField F q) π = 1 := by
  simp [KPCubicExpansion.valuationExponent, hπ]
 have hz : KPCubicExpansion.valuationExponent (LocalField F q) (w * ((π⁻¹ ^ k)^3)⁻¹) = 0 := by
  simp only [KPCubicExpansion.valuationExponent_mul, hw]
  rw [← zpow_neg_one ((π⁻¹ ^ k)^3), KPCubicExpansion.valuationExponent_zpow,
   ← zpow_natCast (π⁻¹ ^ k) 3, KPCubicExpansion.valuationExponent_zpow,
   ← zpow_natCast π⁻¹ k, KPCubicExpansion.valuationExponent_zpow,
   ← zpow_neg_one π, KPCubicExpansion.valuationExponent_zpow, hp]
  ring
 obtain ⟨v, hv⟩ := unit_of_exponent_zero (LocalField F q) _ hz
 refine ⟨v, w, rfl, ?_⟩
 change KPTameCompact.unitInclusion F q v = _ at hv
 rw [hv]
 group
private theorem integer_units_set :
 (((valuation (LocalField F q)).integer : Set (LocalField F q)) \
  ((valuation (LocalField F q)).integer.subtype '' (IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer : Set (valuation (LocalField F q)).integer))) =
 {x | valuation (LocalField F q) x = 1} := by
 ext x
 simp only [Set.mem_sdiff, Set.mem_image, Set.mem_ofPred_eq]
 constructor
 · rintro ⟨hx, hn⟩
   let a : (valuation (LocalField F q)).integer := ⟨x, hx⟩
   have ha : IsUnit a := by
    by_contra h
    exact hn ⟨a, (IsLocalRing.mem_maximalIdeal a).mpr h, rfl⟩
   exact (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers (valuation (LocalField F q)))).mp ha
 · intro hx
   refine ⟨hx.le, ?_⟩
   rintro ⟨a, ha, he⟩
   have hu : IsUnit a := (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers (valuation (LocalField F q)))).mpr (he ▸ hx)
   exact (IsLocalRing.mem_maximalIdeal a).mp ha hu
private theorem shell_smul (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
 (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) (k : ℕ) :
 expandingReverseCubeShell F q k = ((π⁻¹ ^ k)^3) • {x | valuation (LocalField F q) x = 1} := by
 ext u
 constructor
 · intro hu
   obtain ⟨v, w, hw, he⟩ := shell_units F q π hπ k u hu
   refine ⟨(KPTameCompact.unitInclusion F q v : LocalField F q), ?_, ?_⟩
   · exact (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit v
   · change (((π⁻¹ ^ k)^3 : (LocalField F q)ˣ) : LocalField F q) * _ = u
     rw [← hw, he, Units.val_mul, mul_comm]
 · rintro ⟨x, hx, rfl⟩
   change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) (valuation (LocalField F q) (_ * x)) = _
   rw [map_mul, hx, mul_one]
   simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_inv₀, hπ]
   rw [← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
   congr 1
   simp
private theorem shell_mass (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
 (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
 (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) (k : ℕ) :
 μ.real (expandingReverseCubeShell F q k) = (residueCardinality (LocalField F q) : ℝ)^(3*k) *
 μ.real (((valuation (LocalField F q)).integer : Set (LocalField F q)) \
  ((valuation (LocalField F q)).integer.subtype '' (IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer : Set (valuation (LocalField F q)).integer))) := by
 let := IsTopologicalAddGroup.rightUniformSpace (LocalField F q)
 have := isUniformAddGroup_of_addCommGroup (G := LocalField F q)
 have : μ.Regular := inferInstance
 rw [shell_smul F q π hπ k, measureReal_def, ← distribHaarChar_mul μ]
 simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
 rw [char_abs (LocalField F q) μ]
 have habs : KPCubicHaar.abs (LocalField F q) (↑((π⁻¹^k)^3)) = (residueCardinality (LocalField F q) : ℝ)^(3*k) := by
  simp only [KPCubicHaar.abs, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_nsmul, WithZero.log_exp]
  rw [ite_eq_right (pow_ne_zero 3 (pow_ne_zero k (inv_ne_zero π.ne_zero)))]
  simp only [neg_neg, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  change (residueCardinality (LocalField F q) : ℝ) ^ (3*(k : ℤ)) = _
  norm_cast
 rw [habs, integer_units_set F q]
 rfl
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
 (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 (hP : IsTamePolarization F ζ hζ q S P)
include hP in
private theorem relative_exists (v : (KPTameCompact.O F q)ˣ) (y u : (LocalField F q)ˣ)
 (hu : u = KPTameCompact.unitInclusion F q v * y^3) :
 ∃ b : BL F ζ hζ q S P, (b : ActualCover F ζ hζ q) =
 KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
 KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)) := by
 let a : actualTorus F ζ hζ q := ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹^2), by
  refine ⟨KubotaRankTwo.d (LocalField F q) (u⁻¹^2) 1, rfl, ?_, ?_⟩ <;> simp [KubotaRankTwo.d]⟩
 have ha : a ∈ HL F ζ hζ q S P := by
  change S.heisenberg.π a ∈ P.L
  have hc : S.cubeClassEquiv (S.heisenberg.π a) ∈ P.L.map S.cubeClassEquiv.toMonoidHom := by
   rw [hP, S.cube_class, S.coordinate_lift a (u⁻¹^2) rfl]
   refine ⟨u⁻¹^2, ?_, rfl⟩
   rw [hu, mul_inv, mul_pow, ← map_inv, ← map_pow, ← inv_pow, ← pow_mul]
   apply Subgroup.mul_mem
   · exact Subgroup.mem_sup_left ⟨v⁻¹^2, rfl⟩
   · exact Subgroup.mem_sup_right ⟨y⁻¹^2, by simp [← pow_mul]⟩
  obtain ⟨d, hd, he⟩ := hc
  exact S.cubeClassEquiv.injective he ▸ hd
 let b := S.borel.upperRoot (Multiplicative.ofAdd (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q)) * S.borel.torus a
 have hb : b ∈ (HL F ζ hζ q S P).comap S.borel.retract := by
  change S.borel.retract b ∈ HL F ζ hζ q S P
  simpa [b, map_mul, S.borel.retract_upperRoot, S.borel.retract_torus] using ha
 refine ⟨⟨b.val, ⟨b, hb, rfl⟩⟩, ?_⟩
 change (b : ActualCover F ζ hζ q) = _
 simp only [b, Subgroup.coe_mul, (S.openCell P).upper_eq, S.torus_full]
 rfl

theorem eventual_baseChart_reverse_cube_shell_coefficient
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ k : ℕ, ∀ s : ℂ,
      convergenceHalfPlane .minus s →
      (∫ u in expandingReverseCubeShell F q k, ∫ x in lowShell F q,
        chartDeformedScalar F ζ hζ q S P hP
          (diagonalLift F ζ hζ q π (0, 0)) m s
          (kernelW (LocalField F q) S.borel .minus *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
            (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) ∂μ ∂μ) =
        KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry.diagonalAnchorTwist
          F ζ hζ q S π (0 : Fin 3) s *
        (((rootMass F ζ hζ q μ m : ℂ) *
          (μ.real (((valuation (LocalField F q)).integer : Set (LocalField F q)) \
            ((valuation (LocalField F q)).integer.subtype ''
              (IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer :
                Set (valuation (LocalField F q)).integer))) : ℂ)) *
          ((residueCardinality (LocalField F q) : ℂ) *
            (evaluationUnit (LocalField F q) .minus s : ℂ) ^ 6) ^ k) := by
  obtain ⟨M₁, hM₁⟩ := KPTameTransposeLiteralMass.eventual_base_minus_test_exists F ζ hζ q S P hP htame π hπ
  obtain ⟨M₂, hM₂⟩ := eventual_minusTest_eq_chartDeformedScalar F ζ hζ q S P hP htame π hπ
  obtain ⟨M₃, hM₃⟩ := eventual_negative_cubic_shell_outer_mass_value F q ζ hζ S P hP μ htame hnormalized π hπ
  refine ⟨max M₁ (max M₂ M₃), fun m hm k s hs => ?_⟩
  obtain ⟨f, hf⟩ := hM₁ m ((le_max_left _ _).trans hm)
  have hm₂ := (le_max_left M₂ M₃).trans ((le_max_right M₁ _).trans hm)
  have hm₃ := (le_max_right M₂ M₃).trans ((le_max_right M₁ _).trans hm)
  have hinner : ∀ u ∈ expandingReverseCubeShell F q k,
    (∫ x in lowShell F q, chartDeformedScalar F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π (0, 0)) m s
      (kernelW (LocalField F q) S.borel .minus * KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) ∂μ) =
    ((residueCardinality (LocalField F q) : ℂ)⁻¹^(2*k) *
      (evaluationUnit (LocalField F q) .minus s : ℂ)^(6*k)) *
      (KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry.diagonalAnchorTwist F ζ hζ q S π 0 s *
        (rootMass F ζ hζ q μ m : ℂ)) := by
    intro u hu
    obtain ⟨v, w, hw, he⟩ := shell_units F q π hπ k u hu
    obtain ⟨b, hb⟩ := relative_exists F q ζ hζ S P hP v (π⁻¹^k) w he
    rw [← hw]
    simp_rw [← hM₂ m hm₂ _ f hf s]
    exact hM₃ m hm₃ f hf k v w he b hb s
  let := IsTopologicalAddGroup.rightUniformSpace (LocalField F q)
  have := isUniformAddGroup_of_addCommGroup (G := LocalField F q)
  have hmeas : MeasurableSet (expandingReverseCubeShell F q k) := by
    rw [shell_smul F q π hπ k, ← integer_units_set F q]
    apply MeasurableSet.const_smul
    exact (valuation (LocalField F q)).isClosed_integer.measurableSet.diff
      ((MeasurableEmbedding.subtype_coe (valuation (LocalField F q)).isClosed_integer.measurableSet).measurableSet_image.mpr
        (show MeasurableSet (IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer : Set (valuation (LocalField F q)).integer) from (IsNoetherianRing.isClosed_ideal _).measurableSet))
  rw [setIntegral_congr_fun hmeas hinner]
  simp only [integral_const, measureReal_restrict_apply_univ, Complex.real_smul]
  rw [shell_mass F q μ π hπ k]
  push_cast
  have hq : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := 𝓀[LocalField F q])).ne'
  rw [mul_pow, ← pow_mul]
  have hc : (residueCardinality (LocalField F q) : ℂ)^(3*k) *
    (residueCardinality (LocalField F q) : ℂ)⁻¹^(2*k) =
    (residueCardinality (LocalField F q) : ℂ)^k := by
    rw [show 3*k = k + 2*k by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, mul_one]
  calc
    _ = ((residueCardinality (LocalField F q) : ℂ)^(3*k) *
        (residueCardinality (LocalField F q) : ℂ)⁻¹^(2*k)) *
      (μ.real (((valuation (LocalField F q)).integer : Set (LocalField F q)) \
        ((valuation (LocalField F q)).integer.subtype '' (IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer : Set (valuation (LocalField F q)).integer))) : ℂ) *
      (evaluationUnit (LocalField F q) .minus s : ℂ)^(6*k) *
      (KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry.diagonalAnchorTwist F ζ hζ q S π 0 s *
        (rootMass F ζ hζ q μ m : ℂ)) := by ring
    _ = _ := by rw [hc]; ring

end DedekindZetaZeroFree.KPTameTransposeBaseChart.AugmentationSteps.CubeShell

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.TamePolarizationObstruction
section










noncomputable section
namespace DedekindZetaZeroFree.TameQiConditionalObstruction
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation KPTameTransposeLiteral
open KPTameTransposeBaseChart KPTameTransposeBaseChart.AugmentationSteps
open KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry
variable (F : Type) [Field F] [NumberField F]
 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
 (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 (hP : IsTamePolarization F ζ hζ q S P)
def unitRegion : Set (LocalField F q) :=
 ((valuation (LocalField F q)).integer : Set (LocalField F q)) \
  ((valuation (LocalField F q)).integer.subtype ''
   (IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer : Set (valuation (LocalField F q)).integer))
theorem anchor_monomial (π : (LocalField F q)ˣ) :
 ∃ d : ℤ, ∀ s : ℂ, diagonalAnchorTwist F ζ hζ q S π 0 s =
 (evaluationUnit (LocalField F q) .minus s : ℂ)^d := by
 let y := S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart
  (eta F ζ hζ q π 0 * KPPGLLocalCover.W F ζ hζ (Sum.inr q))))
 let d := WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
  (LocalField F q) (valuation (LocalField F q) (y : LocalField F q)))
 refine ⟨-d, fun s => ?_⟩
 have hqpos : 0 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast Nat.card_pos
 have hl : (Real.log (localAbs (LocalField F q) y) : ℂ) =
  (d : ℂ) * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) := by
  rw [localAbs, Real.log_rpow hqpos]
  simp only [d]
  push_cast
  rfl
 change normPower (LocalField F q) y (-s) = _
 simp only [normPower, hl, evaluationUnit, reduceCtorEq, ite_false,
  rUnit, Units.val_inv_eq_inv_val, Units.val_mk0, r, ← Complex.exp_neg]
 rw [← Complex.exp_int_mul]
 congr 1
 push_cast
 ring
include hP in
theorem eventual_all_tests
 (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
 (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
 (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
 ∃ M : ℕ, ∀ m ≥ M, ∃ f : Fin 3 → scalarSections F ζ hζ q S P hP .minus,
 ∀ i : Fin 3, IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π ((i.val : ℤ),0)) m (f i) := by
 obtain ⟨M, hM⟩ := KPTameJacquetBruhatTests.BruhatGeometry.eventually_actual_raw_bruhat_geometry F ζ hζ q S P hP htame π hπ .minus
 refine ⟨M, fun m hm => ?_⟩
 obtain ⟨K, hK, _hc, hw, hd, _⟩ := hM m hm
 obtain ⟨f, hf⟩ := KPTameJacquetBruhatTests.BruhatScalarTests.scalar_characteristic_sections F ζ hζ q S P hP .minus π m K hK hw hd
 have heta (i : Fin 3) : KPTameJacquetBruhatTests.Raw.eta F ζ hζ q π i = diagonalLift F ζ hζ q π ((i.val : ℤ),0) := by
  simp [KPTameJacquetBruhatTests.Raw.eta, diagonalLift, KPPGLLocalCover.A, KPStandardLocalRootLifts.A]
 have h1 : (1 : ActualCover F ζ hζ q) ∈ splitCongruenceSet F ζ hζ q m := by
  refine ⟨1, ?_⟩
  change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (1 : KPLocalCube.LocalGL2 F q)) = 1
  rw [show KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (1 : KPLocalCube.LocalGL2 F q) = 1 from rfl, map_one]
 refine ⟨f, fun i => ⟨(hf.1 i).1, ?_, ?_⟩⟩
 · intro g hg
   obtain ⟨b, k, hk, rfl⟩ := (hf.1 i).2 hg
   exact ⟨b, k, hk, by rw [heta]⟩
 · have h := hf.2.2 i 1 h1
   rw [← heta]
   simpa using h
include hP in
theorem eventual_cleared_base_value
 (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
 (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
 (hnormalized : RawNormalizedExtension F ζ hζ q S P)
 (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
 (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
 ∃ M : ℕ, ∀ m ≥ M, ∀ s : ℂ, convergenceHalfPlane .minus s →
 denominator (LocalField F q) .minus s * baseChartChamberIntegral F ζ hζ q S P hP μ π m s =
 diagonalAnchorTwist F ζ hζ q S π 0 s * ((rootMass F ζ hζ q μ m : ℂ) * (μ.real (unitRegion F q) : ℂ)) := by
 obtain ⟨M₁, hM₁⟩ := CubeShell.eventual_baseChart_cube_shell_decomposition F ζ hζ q S P hP μ htame π hπ
 obtain ⟨M₂, hM₂⟩ := CubeShell.eventual_baseChart_reverse_cube_shell_coefficient F ζ hζ q S P hP μ htame hnormalized π hπ
 refine ⟨max M₁ M₂, fun m hm => ?_⟩
 let c : ℂ := (rootMass F ζ hζ q μ m : ℂ) *
   (μ.real (((valuation (LocalField F q)).integer : Set (LocalField F q)) \
     ((valuation (LocalField F q)).integer.subtype ''
       (IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer :
         Set (valuation (LocalField F q)).integer))) : ℂ)
 let a : ℂ → ℂ := fun s =>
   KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry.diagonalAnchorTwist
     F ζ hζ q S π (0 : Fin 3) s
 have hchamber (s : ℂ) (hs : convergenceHalfPlane .minus s) :
     denominator (LocalField F q) .minus s *
       baseChartChamberIntegral F ζ hζ q S P hP μ π m s = a s * c := by
   let z : ℂ := (residueCardinality (LocalField F q) : ℂ) *
     (evaluationUnit (LocalField F q) .minus s : ℂ) ^ 6
   have hz : z = (t (LocalField F q) s)⁻¹ := by
     change (residueCardinality (LocalField F q) : ℂ) *
       (KPRankOneRootParameter.r (LocalField F q) s)⁻¹ ^ 6 = (t (LocalField F q) s)⁻¹
     simp [t, mul_inv_rev, inv_pow, mul_comm]
   have hnorm : ‖z‖ < 1 := by
     rw [hz]
     simpa using
       (convergence_iff_geometric (LocalField F q) .minus s).mp hs
   have hden : denominator (LocalField F q) .minus s = 1 - z := rfl
   rw [hM₁ m (le_trans (le_max_left _ _) hm) s hs]
   simp_rw [hM₂ m (le_trans (le_max_right _ _) hm) _ s hs]
   rw [hden]
   change (1 - z) * (∑' k : ℕ, a s * (c * z ^ k)) = a s * c
   simp_rw [← mul_assoc]
   exact CubeShell.geometric_denominator_tsum z (a s * c) hnorm
 exact hchamber
end DedekindZetaZeroFree.TameQiConditionalObstruction

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RationalCenterProductFormula
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem localValue_diagUnit (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F)
    (y : (KPHilbert.Completion F v)ˣ) :
    localValue F ζ hζ v
      (⟨KubotaRankTwo.d (KPHilbert.Completion F v) y 1, ε⟩ :
        KPLocalCover.CubicGL2Raw F ζ hζ v) =
      KPGlobalTorusFunctionData.iota F ζ hζ ε *
        positiveComplex (sixthPower (Units.mk0 (localAbs F v y)
          (ne_of_gt (localAbs_pos F v y)))) := by
  have h1 : IsUnit ((KubotaRankTwo.d (KPHilbert.Completion F v) y 1 :
      Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0) := by
    rw [KubotaRankTwo.coe_d]; exact Units.isUnit y
  have h2 : IsUnit ((KubotaRankTwo.d (KPHilbert.Completion F v) y 1 :
      Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) := by
    rw [KubotaRankTwo.coe_d]; exact isUnit_one
  rw [localValue, dif_pos ⟨h1, h2⟩]
  have hunit : h1.unit * h2.unit⁻¹ = y := by
    ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec, IsUnit.unit_spec,
      KubotaRankTwo.coe_d]
    simp
  congr 1
  congr 1
  congr 1
  apply Units.ext
  show localAbs F v (h1.unit * h2.unit⁻¹) = localAbs F v y
  rw [hunit]

private theorem localAbs_one (v : KPHilbert.Place F) :
    localAbs F v (1 : (KPHilbert.Completion F v)ˣ) = 1 := by
  cases v with
  | inl w => simp [localAbs]
  | inr q => simp [localAbs]

private theorem localValue_central (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F) :
    localValue F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v ε) =
      KPGlobalTorusFunctionData.iota F ζ hζ ε := by
  have h := localValue_diagUnit F ζ hζ v ε 1
  have hd : KubotaRankTwo.d (KPHilbert.Completion F v) (1 : (KPHilbert.Completion F v)ˣ) 1 = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  change localValue F ζ hζ v ⟨1, ε⟩ = _
  simpa [hd, localAbs_one F v] using h

private theorem rawProduct_productOne (x : rawCenter F ζ hζ)
    (hx : x.val ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ) :
    rawProduct F ζ hζ x = 1 := by
  obtain ⟨ε, hε, hx⟩ := hx
  unfold rawProduct
  have hf : (fun v => localValue F ζ hζ v (x.val v)) =
      fun v => KPGlobalTorusFunctionData.iota F ζ hζ (ε v) := by
    funext v
    rw [← hx]
    exact localValue_central F ζ hζ v (ε v)
  rw [hf, ← MonoidHom.map_finprod _ (KPAdelicCoverRestrictedProduct.centralTuples_finiteSupport F ε)]
  change KPGlobalTorusFunctionData.iota F ζ hζ (KPAdelicCoverRestrictedProduct.centralProduct F ε) = 1
  rw [MonoidHom.mem_ker.mp hε, map_one]

private theorem localValue_scalar (v : KPHilbert.Place F)
    (u : (KPHilbert.Completion F v)ˣ) :
    localValue F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v u) = 1 := by
  have hu : (KPScalarSplitCentral.scalarHom F ζ hζ v u).g 0 0 = u := by
    simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
      KPScalarSplitCentral.scalarMatrix, KPLocalCover.sectionMap, Matrix.scalar]
  have hu' : (KPScalarSplitCentral.scalarHom F ζ hζ v u).g 1 1 = u := by
    simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
      KPScalarSplitCentral.scalarMatrix, KPLocalCover.sectionMap, Matrix.scalar]
  have h1 : IsUnit ((KPScalarSplitCentral.scalarHom F ζ hζ v u).g 0 0) := hu ▸ u.isUnit
  have h2 : IsUnit ((KPScalarSplitCentral.scalarHom F ζ hζ v u).g 1 1) := hu' ▸ u.isUnit
  have he1 : h1.unit = u := Units.ext (h1.unit_spec.trans hu)
  have he2 : h2.unit = u := Units.ext (h2.unit_spec.trans hu')
  rw [localValue, dif_pos ⟨h1, h2⟩]
  simp [he1, he2, localAbs_one F v, KPScalarSplitCentral.scalarHom,
    KPScalarSplitCentral.scalarLift, KPLocalCover.sectionMap]

private theorem rawProduct_splitScalar (u : Ideles F) (x : rawCenter F ζ hζ)
    (hx : x.val = KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u) :
    rawProduct F ζ hζ x = 1 := by
  unfold rawProduct
  have hf : (fun v => localValue F ζ hζ v (x.val v)) = fun _ => 1 := by
    funext v
    rw [hx]
    exact localValue_scalar F ζ hζ v _
  rw [hf]
  exact finprod_one

private theorem rawProduct_independent (x y : rawCenter F ζ hζ)
    (hxy : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ y.val)) :
    rawProduct F ζ hζ x = rawProduct F ζ hζ y := by
  let q := KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
  let t := KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ
  have hd : q (x.val * y.val⁻¹) ∈ KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (q (x.val * y.val⁻¹)) = 1
    simpa only [q, map_mul, map_inv, hxy, mul_inv_cancel]
  obtain ⟨u, hu⟩ := hd
  have ht : (t u) ∈ rawCenter F ζ hζ := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (q (t u)) ∈
      (Z F ζ hζ).map (E F ζ hζ).subtype
    have he : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (q (t u)) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨u, rfl⟩
    rw [he]
    exact Subgroup.one_mem _
  let s : rawCenter F ζ hζ := ⟨t u, ht⟩
  have hm : ((x * y⁻¹) * s⁻¹).val ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((x.val * y.val⁻¹) * (t u)⁻¹) = 1
    rw [map_mul, map_inv]
    have hu' : q (t u) = q (x.val * y.val⁻¹) := hu
    rw [hu', mul_inv_cancel]
  have hmul := (raw_character_laws F ζ hζ).2.1
  have hunit : rawProduct F ζ hζ (x * y⁻¹) = 1 := by
    have he : x * y⁻¹ = ((x * y⁻¹) * s⁻¹) * s := by group
    rw [he, hmul, rawProduct_productOne F ζ hζ _ hm,
      rawProduct_splitScalar F ζ hζ u s rfl, mul_one]
  have he : x = (x * y⁻¹) * y := by group
  rw [he, hmul, hunit, one_mul]

private theorem localAbs_inl_coe (w : InfinitePlace F) (a : Fˣ) :
    ((localAbs F (Sum.inl w) (Units.map (algebraMap F w.Completion) a) : ℝ≥0) : ℝ) =
      (w (a:F)) ^ 2 := by
  have h : ((localAbs F (Sum.inl w) (Units.map (algebraMap F w.Completion) a) : ℝ≥0) : ℝ)
      = ‖(algebraMap F w.Completion (a:F))‖ ^ 2 := rfl
  rw [h]
  have h2 : ‖(algebraMap F w.Completion (a:F))‖ = w (a:F) := by
    rw [InfinitePlace.Completion.algebraMap_apply, InfinitePlace.Completion.norm_coe]
    rfl
  rw [h2]

private theorem localAbs_inr_coe (q : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    ((localAbs F (Sum.inr q) (Units.map (algebraMap F (q.adicCompletion F)) a) : ℝ≥0) : ℝ) =
      (NumberField.FinitePlace.equivHeightOneSpectrum.symm q) (a:F) := by
  have h : ((localAbs F (Sum.inr q) (Units.map (algebraMap F (q.adicCompletion F)) a) : ℝ≥0) : ℝ)
      = ‖(algebraMap F (q.adicCompletion F) (a:F))‖ := rfl
  rw [h]
  have h2 : ‖(algebraMap F (q.adicCompletion F) (a:F))‖ =
      (NumberField.FinitePlace.equivHeightOneSpectrum.symm q) (a:F) := by
    rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply]
    rfl
  rw [h2]

theorem rational_raw_product (a : Fˣ) (x : rawCenter F ζ hζ)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) =
        (KPGlobalTorusFunctionData.s F ζ hζ a).val) :
    rawProduct F ζ hζ x = 1 := by
  let x₀ : rawCenter F ζ hζ :=
    ⟨KPAdelicCoverRestrictedProduct.rationalTuple F ζ hζ (KubotaRankTwo.d F a 1), by
      show KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
            (KPAdelicCoverRestrictedProduct.rationalTuple F ζ hζ (KubotaRankTwo.d F a 1)))
          ∈ (Z F ζ hζ).map (E F ζ hζ).subtype
      rw [show KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
            (KPAdelicCoverRestrictedProduct.rationalTuple F ζ hζ (KubotaRankTwo.d F a 1)))
          = (KPGlobalTorusFunctionData.s F ζ hζ a).val from rfl]
      exact hx ▸ x.property⟩
  have hx0 : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x₀.val) =
      (KPGlobalTorusFunctionData.s F ζ hζ a).val := rfl
  rw [rawProduct_independent F ζ hζ x x₀ (hx.trans hx0.symm)]
  let A : KPHilbert.Place F → ℝ≥0 :=
    fun v => localAbs F v (Units.map (algebraMap F (KPHilbert.Completion F v)) a)
  have hApos : ∀ v, 0 < A v := fun v =>
    localAbs_pos F v (Units.map (algebraMap F (KPHilbert.Completion F v)) a)
  let L : KPHilbert.Place F → (ℝ≥0)ˣ := fun v => Units.mk0 (A v) (ne_of_gt (hApos v))
  have hx0v : ∀ v, x₀.val v =
      (⟨KubotaRankTwo.d (KPHilbert.Completion F v)
        (Units.map (algebraMap F (KPHilbert.Completion F v)) a) 1, 1⟩ :
        KPLocalCover.CubicGL2Raw F ζ hζ v) := by
    intro v
    show (KPAdelicCoverRestrictedProduct.rationalTuple F ζ hζ (KubotaRankTwo.d F a 1)) v = _
    rw [KPAdelicCoverRestrictedProduct.rationalTuple_eval]
    unfold KPAdelicCoverRestrictedProduct.rationalCoordinates KPLocalCover.sectionMap
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.coe_d, Matrix.GeneralLinearGroup.map_apply]
  have hval : ∀ v, localValue F ζ hζ v (x₀.val v) =
      (positiveComplex.comp sixthPower) (L v) := by
    intro v
    rw [hx0v v, localValue_diagUnit F ζ hζ v 1]
    simp [L, A]

  have hqfin : (Function.mulSupport
      (fun q : HeightOneSpectrum (𝓞 F) => A (Sum.inr q))).Finite := by
    have hpre : ((NumberField.FinitePlace.equivHeightOneSpectrum (K := F)).symm ⁻¹'
        Function.mulSupport (fun w : NumberField.FinitePlace F => w (a:F))).Finite :=
      Set.Finite.preimage ((NumberField.FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn)
        (NumberField.FinitePlace.hasFiniteMulSupport (Units.ne_zero a))
    refine hpre.subset ?_
    rintro q hq
    simp only [Set.mem_preimage, Function.mem_mulSupport] at hq ⊢
    intro h1
    apply hq
    have hAq : A (Sum.inr q) =
        localAbs F (Sum.inr q) (Units.map (algebraMap F (q.adicCompletion F)) a) := rfl
    rw [hAq]
    apply NNReal.coe_injective
    rw [localAbs_inr_coe F q a]
    simpa using h1
  have hAfin : Function.HasFiniteMulSupport A := by
    have hset : Function.mulSupport A =
        (Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F) ∩ Function.mulSupport A) ∪
        (Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F) ∩
          Function.mulSupport A) := by
      ext v
      constructor
      · intro hv
        cases v with
        | inl w => exact Or.inl ⟨⟨w, rfl⟩, hv⟩
        | inr q => exact Or.inr ⟨⟨q, rfl⟩, hv⟩
      · rintro (⟨⟨w, rfl⟩, hv⟩ | ⟨⟨q, rfl⟩, hv⟩) <;> exact hv
    rw [Function.HasFiniteMulSupport, hset]
    apply Set.Finite.union
    · exact (Set.finite_range _).subset Set.inter_subset_left
    · refine (hqfin.image Sum.inr).subset ?_
      rintro v ⟨⟨q, rfl⟩, hv⟩
      exact ⟨q, hv, rfl⟩
  have hLfin : Function.HasFiniteMulSupport L := by
    rw [Function.HasFiniteMulSupport]
    rw [show Function.mulSupport L = Function.mulSupport A from by
      ext v
      simp only [Function.mem_mulSupport]
      constructor
      · intro h hA
        apply h
        apply Units.ext
        show ((Units.mk0 (A v) (ne_of_gt (hApos v)) : (ℝ≥0)ˣ) : ℝ≥0) = (1 : ℝ≥0)
        rw [Units.val_mk0, hA]
      · intro h hL
        apply h
        have := congrArg (fun u : (ℝ≥0)ˣ => (u : ℝ≥0)) hL
        simpa [L, Units.val_mk0] using this]
    exact hAfin

  have hL1 : ∏ᶠ v : KPHilbert.Place F, L v = 1 := by
    have hcoe : (Units.coeHom ℝ≥0) (∏ᶠ v, L v) = ∏ᶠ v, A v := by
      rw [MonoidHom.map_finprod (Units.coeHom ℝ≥0) hLfin]
      apply finprod_congr
      intro v
      exact Units.val_mk0 (ne_of_gt (hApos v))
    apply Units.ext
    change (Units.coeHom ℝ≥0) (∏ᶠ v, L v) = (Units.coeHom ℝ≥0) 1
    rw [hcoe, map_one]
    apply NNReal.coe_injective
    have hcoe2 : ((∏ᶠ v, A v : ℝ≥0) : ℝ) =
        ∏ᶠ v : KPHilbert.Place F, ((A v : ℝ≥0) : ℝ) :=
      MonoidHom.map_finprod NNReal.toRealHom.toMonoidHom hAfin
    rw [hcoe2]
    have hdisj : Disjoint (Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F))
        (Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, rfl⟩ ⟨q, hq⟩
      exact Sum.inl_ne_inr hq.symm
    have hf1 : (Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F) ∩
        Function.mulSupport (fun v : KPHilbert.Place F => ((A v : ℝ≥0) : ℝ))).Finite :=
      (Set.finite_range _).subset Set.inter_subset_left
    have hf2 : (Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F) ∩
        Function.mulSupport (fun v : KPHilbert.Place F => ((A v : ℝ≥0) : ℝ))).Finite := by
      refine (hqfin.image Sum.inr).subset ?_
      rintro v ⟨⟨q, rfl⟩, hv2⟩
      refine ⟨q, ?_, rfl⟩
      simp only [Function.mem_mulSupport] at hv2 ⊢
      intro h
      exact hv2 (by simp [h])
    have hsplit : ∏ᶠ v : KPHilbert.Place F, ((A v : ℝ≥0) : ℝ) =
        (∏ᶠ w : InfinitePlace F, ((A (Sum.inl w) : ℝ≥0) : ℝ)) *
        (∏ᶠ q : HeightOneSpectrum (𝓞 F), ((A (Sum.inr q) : ℝ≥0) : ℝ)) := by
      rw [← finprod_mem_univ (fun v : KPHilbert.Place F => ((A v : ℝ≥0) : ℝ))]
      rw [← Set.range_inl_union_range_inr (α := InfinitePlace F) (β := HeightOneSpectrum (𝓞 F))]
      rw [finprod_mem_union' hdisj hf1 hf2, finprod_mem_range Sum.inl_injective,
        finprod_mem_range Sum.inr_injective]
    rw [hsplit]
    have hInf : (∏ᶠ w : InfinitePlace F, ((A (Sum.inl w) : ℝ≥0) : ℝ)) =
        ∏ w : InfinitePlace F, (w (a:F)) ^ w.mult := by
      rw [finprod_eq_prod_of_fintype]
      apply Finset.prod_congr rfl
      intro w _
      have hAw : A (Sum.inl w) =
          localAbs F (Sum.inl w) (Units.map (algebraMap F w.Completion) a) := rfl
      rw [hAw, localAbs_inl_coe F w a, (KPHilbert.infinite_isComplex F ζ hζ w).mult_eq_two]
    have hFin : (∏ᶠ q : HeightOneSpectrum (𝓞 F), ((A (Sum.inr q) : ℝ≥0) : ℝ)) =
        ∏ᶠ w : NumberField.FinitePlace F, w (a:F) := by
      rw [← finprod_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K:=F)).symm
        (f := fun w : NumberField.FinitePlace F => w (a:F))]
      apply finprod_congr
      intro q
      have hAq : A (Sum.inr q) =
          localAbs F (Sum.inr q) (Units.map (algebraMap F (q.adicCompletion F)) a) := rfl
      rw [hAq, localAbs_inr_coe F q a]
    rw [hInf, hFin]
    simpa using NumberField.prod_abs_eq_one (Units.ne_zero a)
  unfold rawProduct
  rw [show (fun v => localValue F ζ hζ v (x₀.val v)) =
      fun v => (positiveComplex.comp sixthPower) (L v) from funext hval]
  rw [← MonoidHom.map_finprod (positiveComplex.comp sixthPower) hLfin, hL1]
  simp

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension

end
