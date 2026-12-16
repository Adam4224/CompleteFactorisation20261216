-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0305
public import DZ436.P0287
public import DZ436.P0278
public import DZ436.P0290
public import DZ436.P0302
public import DZ436.P0280
public import DZ436.P0272
public import DZ436.P0327
public import DZ436.P0301
public import DZ436.P0255
public import DZ436.P0292
public import DZ436.P0298
public import DZ436.P0256
public import DZ436.P0254

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.CubicCompositionRegularEvaluation
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPActualScalarBinding.ResidueSteps

open KPLocalStoneVonNeumann KPRankOneCubicResidueReduction
open KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneGenericComposition KPRankOneRootParameter

noncomputable section

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

 def Regular {F : Type*} [Field F] (u : F) (r : RatFunc F) : Prop :=
  r.denom.eval u ≠ 0

private lemma regular_C {F : Type*} [Field F] (u c : F) : Regular u (RatFunc.C c) := by
  simp [Regular]
private lemma regular_X {F : Type*} [Field F] (u : F) : Regular u (RatFunc.X : RatFunc F) := by
  simp [Regular]
private lemma regular_add {F : Type*} [Field F] {u : F} {r s : RatFunc F}
    (hr : Regular u r) (hs : Regular u s) : Regular u (r+s) := by
  exact fun h => (mul_ne_zero hr hs) (by
    simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r s) h)
private lemma regular_mul_eval {F : Type*} [Field F] {u : F} {r s : RatFunc F}
    (hr : Regular u r) (hs : Regular u s) : Regular u (r*s) := by
  exact fun h => (mul_ne_zero hr hs) (by
    simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r s) h)
private lemma regular_inv {F : Type*} [Field F] {u : F} {r : RatFunc F}
    (_hr : Regular u r) (hv : RatFunc.eval (RingHom.id F) u r ≠ 0) : Regular u r⁻¹ := by
  intro h
  have hn := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd r) h
  apply hv
  simp [RatFunc.eval, hn]
private lemma eval_inv {F : Type*} [Field F] {u : F} {r : RatFunc F}
    (hr : Regular u r) (hv : RatFunc.eval (RingHom.id F) u r ≠ 0) :
    RatFunc.eval (RingHom.id F) u r⁻¹ = (RatFunc.eval (RingHom.id F) u r)⁻¹ := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hv
  have hm := RatFunc.eval_mul (f := RingHom.id F) (a := u) hr (regular_inv hr hv)
  rw [mul_inv_cancel₀ hr0, RatFunc.eval_one] at hm
  exact eq_inv_of_mul_eq_one_right hm.symm

 def Evaluates {F : Type*} [Field F] (u : F) (r : RatFunc F) (v : F) : Prop :=
  Regular u r ∧ RatFunc.eval (RingHom.id F) u r = v
private lemma Evaluates.const {F : Type*} [Field F] (u v : F) : Evaluates u (RatFunc.C v) v :=
  ⟨regular_C u v, by simp⟩
private lemma Evaluates.var {F : Type*} [Field F] (u : F) : Evaluates u RatFunc.X u :=
  ⟨regular_X u, by simp⟩
private lemma Evaluates.add {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r+s) (a+b) := by
  refine ⟨regular_add hr.1 hs.1, ?_⟩
  rw [RatFunc.eval_add (RingHom.id F) u hr.1 hs.1, hr.2, hs.2]
private lemma Evaluates.mul {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r*s) (a*b) := by
  refine ⟨regular_mul_eval hr.1 hs.1, ?_⟩
  rw [RatFunc.eval_mul (RingHom.id F) u hr.1 hs.1, hr.2, hs.2]
private lemma Evaluates.neg {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) : Evaluates u (-r) (-a) := by
  simpa only [map_neg, map_one, neg_one_mul] using (Evaluates.const u (-1)).mul hr
private lemma Evaluates.sub {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r-s) (a-b) := by
  simpa only [sub_eq_add_neg] using hr.add hs.neg
private lemma Evaluates.inv {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (ha : a ≠ 0) : Evaluates u r⁻¹ a⁻¹ := by
  have hv : RatFunc.eval (RingHom.id F) u r ≠ 0 := hr.2 ▸ ha
  exact ⟨regular_inv hr.1 hv, by rw [eval_inv hr.1 hv, hr.2]⟩
private lemma Evaluates.div {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) (hb : b ≠ 0) : Evaluates u (r/s) (a/b) := by
  simpa only [div_eq_mul_inv] using hr.mul (hs.inv hb)
private lemma Evaluates.pow {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (n : ℕ) : Evaluates u (r^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using Evaluates.const u 1
  | succ n ih => simpa only [pow_succ] using ih.mul hr
private lemma Evaluates.sum {F I : Type*} [Field F] {u : F} (s : Finset I)
    {r : I → RatFunc F} {a : I → F} (h : ∀ i ∈ s, Evaluates u (r i) (a i)) :
    Evaluates u (∑ i ∈ s, r i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using Evaluates.const u 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma betaFactor_evaluates
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ξ : CubicUnitCharacters.Character K)
    (w : ℂ) (B : RatFunc ℂ) (b : ℂ) (hB : Evaluates w B b) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    Evaluates w (KPRankoneCubicScalarSum.betaFactor K ξ B)
      (KPRankoneCubicScalarSum.betaFactor K ξ b) := by
  classical
  have hA := (Evaluates.const w (CubicUnitCharacters.residueCard K : ℂ)⁻¹)
  have h1 := Evaluates.const w 1
  by_cases hξ : ξ=1
  · have hBi := hB.inv hb0
    have hden : (1-b)*(1-b⁻¹) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hb1.symm)
        (sub_ne_zero.mpr (by intro h; exact hb1 (inv_eq_one.mp h.symm)))
    have h := ((h1.sub (hA.mul hB)).mul (h1.sub (hA.mul hBi))).div
      ((h1.sub hB).mul (h1.sub hBi)) hden
    simpa only [KPRankoneCubicScalarSum.betaFactor,hξ,ite_true,
      KPRankoneCubicScalarSum.unramifiedFactor,map_one,map_inv₀,map_natCast] using h
  · simpa only [KPRankoneCubicScalarSum.betaFactor,hξ,ite_false,map_natCast,map_inv₀] using
      hA.pow (CubicUnitCharacters.conductor K ξ)

private theorem residue_scalar_regular_eval
    (dx : Measure (KPExceptionalRaw.LocalField F q))
    (w : ℂ) (hw0 : w ≠ 0) (hw6 : w^6 ≠ 1) :
    Evaluates w (rationalResidueScalar (KPExceptionalRaw.LocalField F q) dx)
      (residueScalar (KPExceptionalRaw.LocalField F q) dx (w^2)) := by
  classical
  let K := KPExceptionalRaw.LocalField F q
  haveI := KPCubicHaar.cubeUnits_finiteIndex (K := K)
  haveI : Finite (CubicUnitCharacters.Character K) :=
    Nat.finite_of_card_ne_zero (by
      rw [KPCubicExpansion.card_unit_cubic_characters]
      exact Subgroup.index_ne_zero_of_finite)
  letI := Fintype.ofFinite (CubicUnitCharacters.Character K)
  letI := Fintype.ofFinite CubicCharacters.Mu3
  have hb (ε : CubicCharacters.Mu3) := (Evaluates.const w ((ε : ℂˣ) : ℂ)).mul ((Evaluates.var w).pow 2)
  have hb0 (ε : CubicCharacters.Mu3) : ((ε : ℂˣ) : ℂ)*w^2 ≠ 0 :=
    mul_ne_zero (ε : ℂˣ).ne_zero (pow_ne_zero _ hw0)
  have hb1 (ε : CubicCharacters.Mu3) : ((ε : ℂˣ) : ℂ)*w^2 ≠ 1 := by
    intro he
    have hp := congrArg (fun z : ℂ => z^3) he
    have hε : (((ε : ℂˣ) : ℂ))^3 = 1 := by
      exact congrArg Units.val ((mem_rootsOfUnity 3 (ε : ℂˣ)).mp ε.property)
    rw [mul_pow,hε,one_mul,← pow_mul,one_pow] at hp
    exact hw6 hp
  have hs := Evaluates.sum Finset.univ (fun ξ _ => Evaluates.sum Finset.univ (fun ε _ =>
    betaFactor_evaluates K ξ w _ _ (hb ε) (hb0 ε) (hb1 ε)))
  have h := (Evaluates.const w (((integerMass K dx^2*KPCubicHaar.abs K (3 : K) : ℝ) : ℂ)/9)).mul hs
  simpa only [rationalResidueScalar,residueScalar,KPRankoneCubicScalarSum.finiteScalar,
    finsum_eq_sum_of_fintype] using h

theorem regular_point_residue
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    (dx : Measure (KPExceptionalRaw.LocalField F q)) [dx.IsAddHaarMeasure]
    (hμ : 0 < integerMass (KPExceptionalRaw.LocalField F q) dx)
    (ω : (valuation (KPExceptionalRaw.LocalField F q)).integer)
    (hω : IsPrimitiveRoot ω 3) :
    ∀ (s z : ℂ), z ≠ 0 → z ^ 3 = t (KPExceptionalRaw.LocalField F q) s →
      denominator (KPExceptionalRaw.LocalField F q) .plus s ≠ 0 →
      denominator (KPExceptionalRaw.LocalField F q) .minus s ≠ 0 →
      ∀ (J : CompactOpenLevel (KPExceptionalRaw.ActualCover F ζ hζ q)),
        (J.toOpenSubgroup : Subgroup (KPExceptionalRaw.ActualCover F ζ hζ q)) ≤
          S.iwasawa.compact.toOpenSubgroup →
        ∀ (p : LevelLaurentOperator (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus)
          (pRev : LevelLaurentOperator (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus),
        IsLevelNumerator (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J dx .plus p →
        IsLevelNumerator (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J dx .minus pRev →
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev s).comp
          (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p s) =
            residueScalar (KPExceptionalRaw.LocalField F q) dx z • LinearMap.id ∧
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p s).comp
          (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev s) =
            residueScalar (KPExceptionalRaw.LocalField F q) dx z • LinearMap.id := by
  intro s z hz hzt hdplus hdminus J hJ p pRev hp hpRev
  let K := KPExceptionalRaw.LocalField F q
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq (residueCardinality K : ℂ) (by decide : 0 < 6)
  have hq0 : (residueCardinality K : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField (Valuation.integer (valuation K)))).ne'
  have hα0 : α ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at hα
    exact hq0 hα.symm
  let w := r K s / α
  have hr0 : r K s ≠ 0 := Complex.exp_ne_zero _
  have hw0 : w ≠ 0 := div_ne_zero hr0 hα0
  have hroot : α * w = r K s := by dsimp [w]; field_simp
  have htw : w^6 = t K s := by
    dsimp [w]
    rw [div_pow,hα]
    unfold t
    ring
  have ht1 : t K s ≠ 1 := by
    intro he
    apply hdplus
    change 1 - t K s = 0
    rw [he,sub_self]
  have hw6 : w^6 ≠ 1 := htw ▸ ht1
  have hsc := residue_scalar_regular_eval F q dx w hw0 hw6
  have hsz : residueScalar K dx (w^2) = residueScalar K dx z := by
    unfold residueScalar
    exact KPRankoneCubicScalarSum.finiteScalar_cube_root_independent K ω.val
      (hω.map_of_injective (f := (valuation K).integer.subtype) Subtype.val_injective) (integerMass K dx) (KPCubicHaar.abs K (3 : K))
      (w^2) z (t K s) (pow_ne_zero _ hw0) hz (by rw [← pow_mul]; exact htw) hzt ht1
  have hforward := forward_two_cell_residue F ζ hζ q S P dx hμ ω hω α hα J hJ p pRev hp hpRev
  have hreverse := reverse_two_cell_residue F ζ hζ q S P dx hμ ω hω α hα J hJ p pRev hp hpRev
  have hplus := KPActualResidueSources.actual_level_composition_specialize_regular
    F ζ hζ q S P dx J hJ α hα p pRev (rationalResidueScalar K dx) .plus s w
      hw0 hroot hdplus hdminus hsc.1 (by simpa only [ite_true, KPRankOneGenericComposition.rationalStandard, KPRankOneGeneric.rationalStandard, KPRankOneGenericComposition.rationalDenominator, KPRankOneGeneric.rationalDenominator] using hforward)
  have hminus := KPActualResidueSources.actual_level_composition_specialize_regular
    F ζ hζ q S P dx J hJ α hα p pRev (rationalResidueScalar K dx) .minus s w
      hw0 hroot hdplus hdminus hsc.1 (by simpa only [show Sign.minus ≠ Sign.plus from by decide,ite_false, KPRankOneGenericComposition.rationalStandard, KPRankOneGeneric.rationalStandard, KPRankOneGenericComposition.rationalDenominator, KPRankOneGeneric.rationalDenominator] using hreverse)
  rw [hsc.2,hsz] at hplus hminus
  exact ⟨hplus,hminus⟩

end
end DedekindZetaZeroFree.KPActualScalarBinding.ResidueSteps

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.RegularPointValues
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPActualScalarBinding
open KPLocalStoneVonNeumann KPRankOneCubicResidueReduction
noncomputable section

theorem actual_regular_point_output
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    (dx : Measure (KPExceptionalRaw.LocalField F q)) [dx.IsAddHaarMeasure]
    (hμ : dx ((valuation (KPExceptionalRaw.LocalField F q)).integer : Set _) = 1)
    (ω : (valuation (KPExceptionalRaw.LocalField F q)).integer)
    (hω : IsPrimitiveRoot ω 3) :
    RegularPointResidueOutput (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa dx := by
  have hm : 0 < integerMass (KPExceptionalRaw.LocalField F q) dx := by
    simp [integerMass, hμ]
  exact ResidueSteps.regular_point_residue F ζ hζ q S P dx hm ω hω

end
end DedekindZetaZeroFree.KPActualScalarBinding

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.VanishingOppositeCompositions
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

private theorem exists_cube_root (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F)) :
    ∃ η : (valuation (LocalField F q)).integer, IsPrimitiveRoot η 3 := by
  have hinj : Function.Injective (algebraMap F (LocalField F q)) :=
    (algebraMap F (LocalField F q)).injective
  let η : LocalField F q := (algebraMap F (LocalField F q) ζ) ^ 4
  have hη : IsPrimitiveRoot η 3 := by
    simpa [η] using (hζ.map_of_injective hinj).pow_of_dvd (p := 4) (by norm_num) (by norm_num)
  have hv : valuation (LocalField F q) η = 1 := by
    have hp : (valuation (LocalField F q) η) ^ 3 = 1 := by
      rw [← map_pow, hη.pow_eq_one, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide)).mp hp
  exact ⟨⟨η, hv.le⟩, hη.of_map_of_injective
    (f := (valuation (LocalField F q)).integer.subtype) Subtype.val_injective⟩

 def sourceRaw : KPActualScalarBinding.ActualKPBinding F ζ hζ q where
  D := S.D
  groupD := S.groupD
  finiteD := S.finiteD
  cubeClassEquiv := S.cubeClassEquiv
  heisenberg := S.heisenberg
  borel := S.borel
  borel_eq := S.borel_eq
  torus_full := S.torus_full
  coordinate_lift := S.coordinate_lift
  cube_class := S.cube_class
  center_exact := S.center_exact
  cube_actual := S.cube_actual
  central := S.central
  central_actual := S.central_actual
  central_character := S.central_character
  center_parameterization := S.center_parameterization
  prescribed_center := S.prescribed_center
  split_scalars := S.split_scalars
  polarization := S.polarization
  iwasawa := S.iwasawa
  openCell := S.openCell
  openCell_ordinary := S.openCell_ordinary

set_option backward.isDefEq.respectTransparency false in
private theorem actual_compact_reverse_forward_zero
    (φ : compactPicture S.borel P S.iwasawa .plus) :
    actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0
      (actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0 φ) = 0 := by
  obtain ⟨η, hη⟩ := exists_cube_root F ζ hζ q
  have hR := KPActualScalarBinding.actual_regular_point_output F ζ hζ q
    (sourceRaw F ζ hζ q S) P μ hμ η hη
  obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P .plus φ
  have hp := actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ .plus
  have hpRev := actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ .minus
  rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .plus 0 J hJ ⟨φ, hφ⟩]
  rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .minus 0 J hJ
    (continuedLevel (LocalField F q) S.borel P S.iwasawa J .plus
      (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .plus) 0 ⟨φ, hφ⟩)]
  have hz := (both_level_compositions_zero (K := LocalField F q) S.borel P S.iwasawa J hJ
    μ hμ η hη hR (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .plus)
    (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .minus) hp hpRev).1
  have hv := LinearMap.congr_fun hz ⟨φ, hφ⟩
  have hv' : (continuedLevel (LocalField F q) S.borel P S.iwasawa J .minus
      (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .minus) 0)
      ((continuedLevel (LocalField F q) S.borel P S.iwasawa J .plus
        (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .plus) 0) ⟨φ, hφ⟩) = 0 := hv
  rw [hv']
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem actual_compact_forward_reverse_zero
    (φ : compactPicture S.borel P S.iwasawa .minus) :
    actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0
      (actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0 φ) = 0 := by
  obtain ⟨η, hη⟩ := exists_cube_root F ζ hζ q
  have hR := KPActualScalarBinding.actual_regular_point_output F ζ hζ q
    (sourceRaw F ζ hζ q S) P μ hμ η hη
  obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P .minus φ
  have hp := actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ .plus
  have hpRev := actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ .minus
  rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .minus 0 J hJ ⟨φ, hφ⟩]
  rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .plus 0 J hJ
    (continuedLevel (LocalField F q) S.borel P S.iwasawa J .minus
      (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .minus) 0 ⟨φ, hφ⟩)]
  have hz := (both_level_compositions_zero (K := LocalField F q) S.borel P S.iwasawa J hJ
    μ hμ η hη hR (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .plus)
    (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .minus) hp hpRev).2
  have hv := LinearMap.congr_fun hz ⟨φ, hφ⟩
  have hv' : (continuedLevel (LocalField F q) S.borel P S.iwasawa J .plus
      (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .plus) 0)
      ((continuedLevel (LocalField F q) S.borel P S.iwasawa J .minus
        (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .minus) 0) ⟨φ, hφ⟩) = 0 := hv
  rw [hv']
  rfl

set_option backward.isDefEq.respectTransparency false in

theorem actual_zero_opposite_compositions :
    (actualCanonicalForwardMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap = 0 ∧
    (actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ).toLinearMap = 0 := by
  have hforward : (actualCanonicalForwardMap F ζ hζ q S P μ hμ).toLinearMap =
      forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext h
    exact (forwardIntegralContinuationLinearWitness_eq_integral F ζ hζ q S P μ hμ
      f g h).symm
  rw [hforward]
  constructor
  · apply LinearMap.ext
    intro f
    change (compactTrivialization S.borel P S.iwasawa .minus 0)
      (actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0
        ((compactTrivialization S.borel P S.iwasawa .plus 0).symm
          ((compactTrivialization S.borel P S.iwasawa .plus 0)
            (actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0
              ((compactTrivialization S.borel P S.iwasawa .minus 0).symm f))))) = 0
    rw [LinearEquiv.symm_apply_apply,
      actual_compact_forward_reverse_zero F ζ hζ q S P μ hμ]
    exact (compactTrivialization S.borel P S.iwasawa .minus 0).map_zero
  · apply LinearMap.ext
    intro f
    change (compactTrivialization S.borel P S.iwasawa .plus 0)
      (actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0
        ((compactTrivialization S.borel P S.iwasawa .minus 0).symm
          ((compactTrivialization S.borel P S.iwasawa .minus 0)
            (actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0
              ((compactTrivialization S.borel P S.iwasawa .plus 0).symm f))))) = 0
    rw [LinearEquiv.symm_apply_apply,
      actual_compact_reverse_forward_zero F ζ hζ q S P μ hμ]
    exact (compactTrivialization S.borel P S.iwasawa .plus 0).map_zero

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ReverseIntertwinerRangeEvaluation
section







namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.RankoneSteps.JacquetWeightSteps
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalJacquetImage
open scoped Valued
open ValuativeRel
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option autoImplicit false
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}
variable (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T) (ε : Sign)
 def evalOne : sectionSpace A P ε 0 →ₗ[ℂ] InducedModule P where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
 theorem evalOne_root (x : Multiplicative K) :
  (evalOne A P ε).comp ((principalSeries A P ε 0).comp (KPLocalJacquetImage.root A) x) = evalOne A P ε := by
  apply LinearMap.ext
  intro f
  change f.val (1 * KPLocalJacquetImage.root A x) = f.val 1
  rw [one_mul, ← mul_one (KPLocalJacquetImage.root A x)]
  change f.val ((A.upperRoot x : G) * 1) = _
  rw [f.property.1]
  cases ε <;> simp [inducingAction, inducingScalar, deltaHalf, normPower,
    borelAction, A.retract_upperRoot, map_one, localAbs]

def principalSeriesJacquetEvaluation :
  (jacquetRepresentation (V := sectionSpace A P ε 0) A (principalSeries A P ε 0)).IntertwiningMap
    ((inducingAction A P ε 0).comp A.torus) where
  toLinearMap := Representation.Coinvariants.lift _ (evalOne A P ε) (evalOne_root A P ε)
  isIntertwining' h := by
    apply Representation.Coinvariants.hom_ext
    apply LinearMap.ext
    intro f
    change f.val (1 * (A.torus h : G)) = inducingAction A P ε 0 (A.torus h) (f.val 1)
    simpa using f.property.1 (A.torus h) 1

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem jacquetEvaluation_comp_ne_zero (ρ : Representation ℂ G V)
  (f : ρ.IntertwiningMap (principalSeries A P ε 0)) (hf : f ≠ 0) :
  (principalSeriesJacquetEvaluation A P ε).comp (jacquetMap (V := V) (W := sectionSpace A P ε 0) A f) ≠ 0 := by
  intro hz
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext g
  have h := congrArg (fun l : (jacquetRepresentation (V := V) A ρ).IntertwiningMap ((inducingAction A P ε 0).comp A.torus) => l (Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root A)) (ρ g v))) hz
  change (f (ρ g v)).val 1 = 0 at h
  rw [f.isIntertwining] at h
  simpa [principalSeries, vectorRightTranslation] using h

def jacquetRangeEvaluation (ρ : Representation ℂ G V)
  (f : ρ.IntertwiningMap (principalSeries A P ε 0)) :
  (jacquetMap (V := V) (W := sectionSpace A P ε 0) A f).range.toRepresentation.IntertwiningMap
  ((inducingAction A P ε 0).comp A.torus) where
  toLinearMap := {
    toFun := fun v => principalSeriesJacquetEvaluation A P ε v.val
    map_add' := fun _ _ => (principalSeriesJacquetEvaluation A P ε).map_add _ _
    map_smul' := fun _ _ => (principalSeriesJacquetEvaluation A P ε).map_smul _ _ }
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun ((principalSeriesJacquetEvaluation A P ε).isIntertwining' h) v.val

theorem jacquetRangeEvaluation_surjective (ρ : Representation ℂ G V)
  (f : ρ.IntertwiningMap (principalSeries A P ε 0)) (hf : f ≠ 0)
  [Representation.IsIrreducible ((inducingAction A P ε 0).comp A.torus)] :
  Function.Surjective (jacquetRangeEvaluation A P ε ρ f) := by
  apply (Representation.IsIrreducible.surjective_or_eq_zero (jacquetRangeEvaluation A P ε ρ f)).resolve_right
  intro hz
  apply jacquetEvaluation_comp_ne_zero A P ε ρ f hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  exact congrArg (fun l => l ⟨jacquetMap (V := V) (W := sectionSpace A P ε 0) A f v, v, rfl⟩) hz

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.RankoneSteps.JacquetWeightSteps

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ExceptionalIntertwinerImageIdentifications
section










section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.RankoneSteps
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalJacquetImage
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem jacquetMap_injective_of_smooth (A : LocalBorelData (K := K) (G := G) T)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f)
    (hσ : SmoothRepresentation σ) :
    Function.Injective (jacquetMap A f) := by
  have hs : KPCoinvariants.IsSmooth (σ.comp (KPLocalJacquetImage.root A)) := by
    apply KPCoinvariants.restrict_smooth σ _ (KPLocalJacquetImage.root A)
    · exact continuous_subtype_val.comp A.upperRoot_continuous
    · intro v
      obtain ⟨J, hJ⟩ := hσ v
      exact Subgroup.isOpen_mono (show J.toSubgroup ≤ σ.stabilizer v from hJ) J.isOpen
  apply KPCoinvariants.TransversalAverages.coinvariants_map_injective_of_annihilating_averages
    (ρ.comp (KPLocalJacquetImage.root A)) (σ.comp (KPLocalJacquetImage.root A)) _ hf
  intro v hv
  have he : KPCoinvariants.twistedRepresentation (σ.comp (KPLocalJacquetImage.root A)) 1 =
      σ.comp (KPLocalJacquetImage.root A) := by ext n w; simp [KPCoinvariants.twistedRepresentation]
  obtain ⟨J, L, R, _, _, _, _, _, _, hR, _, _, hk⟩ :=
    KPCoinvariants.killsRelation (σ.comp (KPLocalJacquetImage.root A)) hs 1 (by fun_prop)
      (IsLocallyConstant.of_constant _ (by intros; simp)) v (by simpa [he] using hv)
  exact ⟨R, hR, by simpa [KPCoinvariants.psiAverage] using hk⟩

theorem jacquetMap_surjective (A : LocalBorelData (K := K) (G := G) T)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f) :
    Function.Surjective (jacquetMap A f) := by
  intro w
  obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective (σ.comp (KPLocalJacquetImage.root A)) w
  obtain ⟨u, rfl⟩ := hf v
  exact ⟨Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root A)) u, rfl⟩

theorem jacquet_image_equiv (A : LocalBorelData (K := K) (G := G) T)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (hσ : SmoothRepresentation σ) :
    Nonempty ((jacquetRepresentation A f.range.toRepresentation).Equiv
      (jacquetMap A f).range.toRepresentation) := by
  let q : ρ.IntertwiningMap f.range.toRepresentation :=
    { toLinearMap := f.toLinearMap.rangeRestrict
      isIntertwining' g := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change f (ρ g v) = σ g (f v)
        exact congrArg (fun l : V →ₗ[ℂ] W => l v) (f.isIntertwining' g) }
  let i : f.range.toRepresentation.IntertwiningMap σ :=
    { toLinearMap := f.range.toSubmodule.subtype
      isIntertwining' g := rfl }
  let j := jacquetMap A i
  have hj : Function.Injective j := jacquetMap_injective_of_smooth A i Subtype.val_injective hσ
  have hq : Function.Surjective (jacquetMap A q) := jacquetMap_surjective A q (by
    rintro ⟨v, u, rfl⟩
    exact ⟨u, rfl⟩)
  have hcomp : ∀ v, j ((jacquetMap A q) v) = (jacquetMap A f) v := by
    intro v
    obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective (ρ.comp (KPLocalJacquetImage.root A)) v
    rfl
  let m : (jacquetRepresentation A f.range.toRepresentation).IntertwiningMap
      (jacquetMap A f).range.toRepresentation :=
    { toLinearMap := j.toLinearMap.codRestrict (jacquetMap A f).range.toSubmodule (by
        intro v
        obtain ⟨u, rfl⟩ := hq v
        exact ⟨u, (hcomp u).symm⟩)
      isIntertwining' g := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact congrArg (fun l => l v) (j.isIntertwining' g) }
  refine ⟨m.ofBijective ⟨?_, ?_⟩⟩
  · intro v w h
    exact hj (congrArg Subtype.val h)
  · rintro ⟨v, u, rfl⟩
    exact ⟨(jacquetMap A q) u, Subtype.ext (hcomp u)⟩

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.RankoneSteps

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Cubic.ExceptionalLengthTwo
section










noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair

open scoped NumberField Valued
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

 def lengthRawInducing : KPExceptionalRaw.RawFiniteInducingData F ζ hζ q where
  D := S.D
  groupD := S.groupD
  finiteD := S.finiteD
  cubeClassEquiv := S.cubeClassEquiv
  heisenberg := S.heisenberg
  borel := S.borel
  borel_eq := S.borel_eq
  torus_full := S.torus_full
  coordinate_lift := S.coordinate_lift
  cube_class := S.cube_class
  center_exact := S.center_exact
  cube_actual := S.cube_actual
  central := S.central
  central_actual := S.central_actual
  central_character := S.central_character
  center_parameterization := S.center_parameterization
  prescribed_center := S.prescribed_center
  split_scalars := S.split_scalars
  polarization := S.polarization
  iwasawa := S.iwasawa
  openCell := S.openCell
  openCell_ordinary := S.openCell_ordinary

theorem actual_principal_series_length_le_two : by
    letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
    letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
    exact
      Module.length (MonoidAlgebra ℂ (ActualCover F ζ hζ q))
        (IPlus S.borel P).asModule ≤ 2 ∧
      Module.length (MonoidAlgebra ℂ (ActualCover F ζ hζ q))
        (IMinus S.borel P).asModule ≤ 2 := by
  let R := lengthRawInducing F ζ hζ q S
  letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  have hs := KPJacquetExceptionalFactorSeparation.exceptional_factors_simple S.borel P
  letI := hs.2.1
  letI := hs.2.2
  constructor
  · have hle := KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.length_le_of_strictMono_submodules
      (KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.jacquetSubmoduleImage S.borel (IPlus S.borel P))
      (KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.independent_plus_jacquet_strictMono F ζ hζ q R P)
    obtain ⟨i, p, hi, hp, he⟩ :=
      KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.independent_plus_jacquet_short_exact F ζ hζ q R P
    have hlen := KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.length_two_of_short_exact
      (KPLocalJacquetImage.jacquetRepresentation S.borel (IPlus S.borel P))
      (KPJacquetExceptionalFactorSeparation.factorMinus S.borel P)
      (KPJacquetExceptionalFactorSeparation.factorPlus S.borel P) i p hi hp he
    exact hle.trans hlen.le
  · have hle := KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.length_le_of_strictMono_submodules
      (KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.jacquetSubmoduleImage S.borel (IMinus S.borel P))
      (KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.MinusLengthSteps.independent_minus_jacquet_strictMono F ζ hζ q R P)
    obtain ⟨i, p, hi, hp, he⟩ :=
      KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.MinusLengthSteps.independent_minus_jacquet_short_exact F ζ hζ q R P
    have hlen := KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.length_two_of_short_exact
      (KPLocalJacquetImage.jacquetRepresentation S.borel (IMinus S.borel P))
      (KPJacquetExceptionalFactorSeparation.factorPlus S.borel P)
      (KPJacquetExceptionalFactorSeparation.factorMinus S.borel P) i p hi hp he
    exact hle.trans hlen.le

private theorem length_ge_two_of_opposite_maps
    {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (A : ρ.IntertwiningMap σ) (B : σ.IntertwiningMap ρ)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hcomp : A.toLinearMap.comp B.toLinearMap = 0) :
    2 ≤ Module.length (MonoidAlgebra ℂ G) ρ.asModule := by
  have hbot : A.ker.asSubmodule ≠ ⊥ := by
    intro H
    apply hB
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    have hw : B w ∈ A.ker.asSubmodule := LinearMap.congr_fun hcomp w
    rw [H] at hw
    exact hw
  have htop : A.ker.asSubmodule ≠ ⊤ := by
    intro H
    apply hA
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ A.ker.asSubmodule := by rw [H]; trivial
    exact hv
  let p : LTSeries (Submodule (MonoidAlgebra ℂ G) ρ.asModule) :=
    RelSeries.fromListIsChain [⊥, A.ker.asSubmodule, ⊤] (by simp)
      (List.IsChain.cons_cons (bot_lt_iff_ne_bot.mpr hbot)
        (List.isChain_pair.mpr (lt_top_iff_ne_top.mpr htop)))
  have hp := Order.LTSeries.length_le_krullDim p
  rw [← Module.coe_length] at hp
  apply WithBot.coe_le_coe.mp
  simpa [p] using hp

theorem actual_principal_series_length_ge_two_of_opposite_maps
    (μ : MeasureTheory.Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (hA : actualCanonicalForwardMap F ζ hζ q S P μ hμ ≠ 0)
    (hB : actualCanonicalReverseMap F ζ hζ q S P μ hμ ≠ 0)
    (hAB : (actualCanonicalForwardMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap = 0)
    (hBA : (actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ).toLinearMap = 0) : by
    letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
    letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
    exact
      2 ≤ Module.length (MonoidAlgebra ℂ (ActualCover F ζ hζ q))
        (IPlus S.borel P).asModule ∧
      2 ≤ Module.length (MonoidAlgebra ℂ (ActualCover F ζ hζ q))
        (IMinus S.borel P).asModule := by
  letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  exact ⟨length_ge_two_of_opposite_maps _ _ _ _ hA hB hAB,
    length_ge_two_of_opposite_maps _ _ _ _ hB hA hBA⟩

theorem actual_principal_series_length_two : by
    letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
    letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
    exact
      Module.length (MonoidAlgebra ℂ (ActualCover F ζ hζ q))
        (IPlus S.borel P).asModule = 2 ∧
      Module.length (MonoidAlgebra ℂ (ActualCover F ζ hζ q))
        (IMinus S.borel P).asModule = 2 := by
  let O : TopologicalSpace.PositiveCompacts (LocalField F q) :=
    ⟨⟨((ValuativeRel.valuation (LocalField F q)).integer : Set (LocalField F q)),
      IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1⟩,
      by
        rw [(ValuativeRel.valuation (LocalField F q)).isOpen_integer.interior_eq]
        exact ⟨0, by simp⟩⟩
  let μ := MeasureTheory.Measure.addHaarMeasure O
  have hμ : μ ((ValuativeRel.valuation (LocalField F q)).integer : Set (LocalField F q)) = 1 :=
    MeasureTheory.Measure.addHaarMeasure_self
  have hnonzero := actual_zero_maps_nonzero F ζ hζ q S P μ hμ
  have hcomp := actual_zero_opposite_compositions F ζ hζ q S P μ hμ
  have hge := actual_principal_series_length_ge_two_of_opposite_maps F ζ hζ q S P μ hμ
    hnonzero.1 hnonzero.2 hcomp.1 hcomp.2
  have hle := actual_principal_series_length_le_two F ζ hζ q S P
  exact ⟨le_antisymm hle.1 hge.1, le_antisymm hle.2 hge.2⟩

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.InducingTransportGeometry
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteral
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

theorem transport_test (h : HL F ζ hζ q S P)
    (a : ActualCover F ζ hζ q) (m : ℕ)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (c : ℂ) (hc : chiH F ζ hζ q S P hP .minus h = c) (hc0 : c ≠ 0)
    (hf : IsMinusTest F ζ hζ q S P hP a m f) :
    IsMinusTest F ζ hζ q S P hP
      ((S.borel.torus h : ActualCover F ζ hζ q) * a) m (c⁻¹ • f) := by
  let b : BL F ζ hζ q S P :=
    ⟨(S.borel.torus h : ActualCover F ζ hζ q),
      ⟨S.borel.torus h, by
        change S.borel.retract (S.borel.torus h) ∈ HL F ζ hζ q S P
        rw [S.borel.retract_torus]
        exact h.property, rfl⟩⟩
  have hb : retractL F ζ hζ q S P b = h := by
    apply Subtype.ext
    change S.borel.retract (inBorel F ζ hζ q S P b) = h
    have hi : inBorel F ζ hζ q S P b = S.borel.torus h := Subtype.ext rfl
    rw [hi, S.borel.retract_torus]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [map_smul, hf.1 k hk]
  · intro g hg
    have hg' : g ∈ Function.support f.val := by
      simpa only [Function.mem_support, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] using (show f.val g ≠ 0 from fun hz => hg (by simp [hz]))
    obtain ⟨b', k, hk, he⟩ := hf.2.1 hg'
    refine ⟨b' * b⁻¹, k, hk, ?_⟩
    rw [he]
    change (b' : ActualCover F ζ hζ q) * a * k * _ =
      ((b' : ActualCover F ζ hζ q) * (b : ActualCover F ζ hζ q)⁻¹) *
        ((b : ActualCover F ζ hζ q) * a) * k * _
    group
  · change c⁻¹ * f.val (((b : ActualCover F ζ hζ q) * a) * _) = 1
    rw [mul_assoc, f.property.1 b, chi, hb, hc, hf.2.2]
    simp [hc0]

end DedekindZetaZeroFree.KPTameTransposeLiteral

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ReverseFiniteMinor.StandardTestConductorsAndDiagonalValues
section










section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorConductor
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPTameTransposeLiteralCoefficients KPTameTransposeLiteral
open _root_.DedekindZetaZeroFree.TameInverseRootValueAudit renaming eventual_actual_inverse_root_outer_gauss → eventual_actual_inverse_root_outer_gauss
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem eventual_actual_conductor_shell_integral
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    [Fintype (Residue F q)]
    (κ : MulChar (Residue F q) ℂ) (hκ : HasPiFirstOrientation F ζ hζ q π κ)
    (ψbar : AddChar (Residue F q) ℂ) (hbar : HasConductorOneResidue F q π ψ ψbar) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin 3,
      ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m f →
      let f₀ := (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f
      (∫ x in conductorOneShell F q π,
        ((actualCanonicalReverseMap F ζ hζ q S P μ hμ f₀).val
          (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)).val 1 *
          (ψ (Multiplicative.ofAdd (-x)) : ℂ) ∂μ) =
        (rootMass F ζ hζ q μ m : ℂ) *
          ((residueCardinality (LocalField F q) : ℂ) ^ (-(i.val : ℤ) - 2)) *
            g κ ψbar ((i.val : ZMod 3) + 1) := by
  obtain ⟨M, hM⟩ := eventual_actual_inverse_root_outer_gauss F ζ hζ q S P hP htame
    hnormalized μ hμ π hπ ψ hψ κ hκ ψbar hbar
  refine ⟨M, ?_⟩
  intro m hm i f hf
  dsimp only
  rw [KPTameTransposeLiteralShell.conductor_shell_haar_substitution F q μ π hπ]
  simp only [neg_div, neg_neg]
  have hvalue := hM m hm i f hf
  simp only [neg_div] at hvalue
  rw [hvalue]
  have hQ : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Residue F q)).ne'
  have hexp : -(i.val : ℤ) - 2 = 1 + (-(i.val : ℤ) - 3) := by omega
  rw [hexp, zpow_add₀ hQ, zpow_one]
  ring

end DedekindZetaZeroFree.ActualReverseMinorConductor

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorLowShellDiagonal
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPRankOneShellContinuation KPRankOneShellRepair KPTameTransposeLiteral
open KPTameTransposeBaseChart
open KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

open _root_.DedekindZetaZeroFree.TameQiConditionalObstruction renaming unitRegion → unitRegion
open _root_.DedekindZetaZeroFree.TameQiConditionalObstruction renaming eventual_all_tests → eventual_all_tests
open _root_.DedekindZetaZeroFree.TameQiConditionalObstruction renaming eventual_cleared_base_value → eventual_cleared_base_value
open _root_.DedekindZetaZeroFree.TameQiConditionalObstruction renaming anchor_monomial → anchor_monomial
open _root_.DedekindZetaZeroFree.ActualReverseMinorLowShell renaming actual_lowShell_continuation_of_numerator → actual_lowShell_continuation_of_numerator
open _root_.DedekindZetaZeroFree.ActualReverseMinorTestIntegral renaming testCompact → testCompact
open _root_.DedekindZetaZeroFree.ActualReverseMinorTestIntegral renaming testDeformation → testDeformation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

private theorem eventual_diagonal_chamber_monomial
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ (M : ℕ) (d : ℤ), ∀ m ≥ M, ∀ (i : Fin 3)
      (fᵢ : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m fᵢ →
      ∀ s : ℂ, convergenceHalfPlane .minus s →
      denominator (LocalField F q) .minus s *
        (∫ x in lowShell F q, ∫ u : LocalField F q,
          diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s x u ∂μ ∂μ) =
        (Finsupp.single (d + (i.val : ℤ))
          ((rootMass F ζ hζ q μ m : ℂ) * (μ.real (unitRegion F q) : ℂ))).sum
          (fun n c => (evaluationUnit (LocalField F q) .minus s : ℂ) ^ n * c) := by
  obtain ⟨D, hD⟩ := eventual_all_tests F ζ hζ q S P hP htame π hπ
  obtain ⟨A, hA⟩ := eventual_cleared_base_value F ζ hζ q S P hP μ htame hnormalized π hπ
  obtain ⟨B, hB⟩ := eventual_minusTest_eq_chartDeformedScalar F ζ hζ q S P hP htame π hπ
  obtain ⟨T, hT⟩ := eventual_u_first_transport F ζ hζ q S P hP μ htame hnormalized π hπ
  obtain ⟨d, hd⟩ := anchor_monomial F ζ hζ q S π
  refine ⟨max D (max A (max B T)), d, ?_⟩
  intro m hm i fᵢ hfᵢ s hs
  have hmD : D ≤ m := (le_max_left _ _).trans hm
  have hmA : A ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmB : B ≤ m := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hmT : T ≤ m := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  obtain ⟨f, hf⟩ := hD m hmD
  have hf0 : IsMinusTest F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π (0, 0)) m (f 0) := by simpa using hf 0
  let c : ℂ := (rootMass F ζ hζ q μ m : ℂ) * (μ.real (unitRegion F q) : ℂ)
  have hbase : denominator (LocalField F q) .minus s *
      (∫ x in lowShell F q, ∫ u : LocalField F q,
        diagonalDoubleKernel F ζ hζ q S P hP π 0 (f 0) s x u ∂μ ∂μ) =
      (evaluationUnit (LocalField F q) .minus s : ℂ) ^ d * c := by
    have he : (∫ x in lowShell F q, ∫ u : LocalField F q,
        diagonalDoubleKernel F ζ hζ q S P hP π 0 (f 0) s x u ∂μ ∂μ) =
        baseChartChamberIntegral F ζ hζ q S P hP μ π m s := by
      unfold diagonalDoubleKernel baseChartChamberIntegral
      simp_rw [hB m hmB _ (f 0) hf0 s]
    rw [he, hA m hmA s hs, hd]
  rw [hT m hmT i (f 0) fᵢ hf0 hfᵢ s hs]
  simp only [Finsupp.sum_single_index, mul_zero]
  change denominator (LocalField F q) .minus s *
    ((evaluationUnit (LocalField F q) .minus s : ℂ) ^ (i.val : ℤ) * _) =
    (evaluationUnit (LocalField F q) .minus s : ℂ) ^ (d + (i.val : ℤ)) * c
  rw [mul_left_comm, hbase, zpow_add₀ (Units.ne_zero _)]
  ring

private theorem unit_region_complex_mass
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    (μ.real (unitRegion F q) : ℂ) =
      1 - (residueCardinality (LocalField F q) : ℂ)⁻¹ := by
  have hm := KPTameTransposeBaseMassSteps.normalized_unit_complement_mass
    (LocalField F q) μ hμ
  change μ.real (unitRegion F q) =
    1 - (residueCardinality (LocalField F q) : ℝ)⁻¹ at hm
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
    Complex.ofReal_natCast] using congrArg Complex.ofReal hm

theorem eventual_actual_lowShell_diagonal_value
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
      (fᵢ : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m fᵢ →
      (∫ x in lowShell F q,
        ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
          ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm fᵢ)).val
          (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)).val 1 ∂μ) =
        -(rootMass F ζ hζ q μ m : ℂ) / (residueCardinality (LocalField F q) : ℂ) := by
  obtain ⟨M, d, hM⟩ := eventual_diagonal_chamber_monomial
    F ζ hζ q S P hP μ htame hnormalized π hπ
  refine ⟨M, ?_⟩
  intro m hm i fᵢ hfᵢ
  let p : ℤ →₀ ℂ := Finsupp.single (d + (i.val : ℤ))
    ((rootMass F ζ hζ q μ m : ℂ) * (μ.real (unitRegion F q) : ℂ))
  have hp := hM m hm i fᵢ hfᵢ
  have hendpoint := actual_lowShell_continuation_of_numerator F ζ hζ q S P μ hμ
    (eta F ζ hζ q π i)
    ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm fᵢ) p
  have hr (u : LocalField F q) :
      (S.borel.upperRoot (Multiplicative.ofAdd u) : ActualCover F ζ hζ q) =
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u := by
    simpa only [KPRankOneOpenCellKernel.nLift] using (S.openCell P).upper_eq u
  have hrep : ∀ s : ℂ, convergenceHalfPlane .minus s →
      denominator (LocalField F q) .minus s *
        (∫ x in lowShell F q, ∫ u : LocalField F q,
          ((testDeformation F ζ hζ q S P
            ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm fᵢ) s).val
            (kernelW (LocalField F q) S.borel .minus *
              S.borel.upperRoot (Multiplicative.ofAdd u) *
              (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
                KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1 ∂μ ∂μ) =
        p.sum (fun n c => (evaluationUnit (LocalField F q) .minus s : ℂ) ^ n * c) := by
    intro s hs
    simpa only [diagonalDoubleKernel, deformedTest, testDeformation, testCompact, hr, p]
      using hp s hs
  have he := hendpoint hrep
  change (∫ x in lowShell F q, _ ∂μ) = _ at he
  rw [he]
  simp only [p, Finsupp.sum_single_index]
  rw [unit_region_complex_mass F q μ hμ]
  have hQ : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := 𝓀[LocalField F q])).ne'
  have hQ1 : (residueCardinality (LocalField F q) : ℂ) ≠ 1 := by
    have H : 1 < residueCardinality (LocalField F q) := Finite.one_lt_card
    exact_mod_cast H.ne'
  have hden : denominator (LocalField F q) .minus 0 =
      1 - (residueCardinality (LocalField F q) : ℂ) := by
    simp [denominator, KPRankOneRootParameter.r]
  rw [hden]
  field_simp
  <;> ring

end DedekindZetaZeroFree.ActualReverseMinorLowShellDiagonal

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorStandardConductor
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPTameTransposeLiteralCoefficients KPTameTransposeLiteral KPTameValuationCoordinates
open _root_.DedekindZetaZeroFree.ActualReverseMinorConductor renaming eventual_actual_conductor_shell_integral → eventual_actual_conductor_shell_integral
open _root_.DedekindZetaZeroFree.ActualReverseMinorLowShellDiagonal renaming eventual_actual_lowShell_diagonal_value → eventual_actual_lowShell_diagonal_value
open _root_.DedekindZetaZeroFree.KPTameTransposeLiteral renaming transport_test → transport_test
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

def standardConductorIntegral (π : (LocalField F q)ˣ)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (i : Fin 3)
    (f : scalarSections F ζ hζ q S P hP .minus) : ℂ :=
  ∫ x in conductorOneShell F q π,
    ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
      ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f)).val
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)).val 1 *
      (ψ (Multiplicative.ofAdd (-x)) : ℂ) ∂μ

private theorem standardConductorIntegral_smul
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (i : Fin 3) (c : ℂ) (f : scalarSections F ζ hζ q S P hP .minus) :
    standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ i (c • f) =
      c * standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ i f := by
  simp only [standardConductorIntegral, map_smul]
  change (∫ x in conductorOneShell F q π, (c * _) * _ ∂μ) = _
  simp_rw [mul_assoc]
  exact integral_const_mul c _

theorem eventual_actual_standard_conductor_shell_value
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    [Fintype (Residue F q)]
    (κ : MulChar (Residue F q) ℂ) (hκ : HasPiFirstOrientation F ζ hζ q π κ)
    (ψbar : AddChar (Residue F q) ℂ) (hbar : HasConductorOneResidue F q π ψ ψbar) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin 3,
      ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP
        (eta F ζ hζ q π ⟨(1 - (i.val : ZMod 3)).val, ZMod.val_lt _⟩) m f →
      standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ i f =
        (rootMass F ζ hζ q μ m : ℂ) *
          (residueCardinality (LocalField F q) : ℂ) ^
            (transportExponent i - (i.val : ℤ) - 2) *
          g κ ψbar ((i.val : ZMod 3) + 1) := by
  obtain ⟨M, hM⟩ := eventual_actual_conductor_shell_integral F ζ hζ q S P hP htame
    hnormalized μ hμ π hπ ψ hψ κ hκ ψbar hbar
  refine ⟨M, ?_⟩
  intro m hm i f hf
  obtain ⟨h, heq, hc⟩ := actual_minus_transports F ζ hζ q S P hP π hπ i
  let Q : ℂ := residueCardinality (LocalField F q)
  let c : ℂ := Q ^ transportExponent i
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact_mod_cast (Nat.card_pos (α := Residue F q)).ne'
  have hc0 : c ≠ 0 := zpow_ne_zero _ hQ
  have htf : IsMinusTest F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m (c⁻¹ • f) := by
    rw [heq]
    exact transport_test F ζ hζ q S P hP h _ m f c hc hc0 hf
  have hv := hM m hm i (c⁻¹ • f) htf
  change standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ i (c⁻¹ • f) = _ at hv
  rw [standardConductorIntegral_smul] at hv
  calc
    standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ i f =
        c * (c⁻¹ * standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ i f) := by
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    _ = c * ((rootMass F ζ hζ q μ m : ℂ) * Q ^ (-(i.val : ℤ) - 2) *
        g κ ψbar ((i.val : ZMod 3) + 1)) := by rw [hv]
    _ = _ := by
      change Q ^ transportExponent i * (_ * Q ^ (-(i.val : ℤ) - 2) * _) = _
      have he : transportExponent i - (i.val : ℤ) - 2 =
          transportExponent i + (-(i.val : ℤ) - 2) := by omega
      rw [he, zpow_add₀ hQ]
      ring

private theorem eventual_actual_standard_conductor_diag_two
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    [Fintype (Residue F q)]
    (κ : MulChar (Residue F q) ℂ) (hκ : HasPiFirstOrientation F ζ hζ q π κ)
    (ψbar : AddChar (Residue F q) ℂ) (hbar : HasConductorOneResidue F q π ψ ψbar) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP (eta F ζ hζ q π 2) m f →
      standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ 2 f =
        -(rootMass F ζ hζ q μ m : ℂ) *
          (residueCardinality (LocalField F q) : ℂ) ^ (-2 : ℤ) := by
  obtain ⟨M, hM⟩ := eventual_actual_standard_conductor_shell_value F ζ hζ q S P hP μ hμ
    htame hnormalized π hπ ψ hψ κ hκ ψbar hbar
  refine ⟨M, ?_⟩
  intro m hm f hf
  have hv := hM m hm 2 f
  have hl : (⟨(1 - ((2 : Fin 3).val : ZMod 3)).val, ZMod.val_lt _⟩ : Fin 3) = 2 := by
    decide
  rw [hl] at hv
  have he := hv hf
  have hg : g κ ψbar ((2 : Fin 3).val + 1) = -1 := by
    have hl : (((2 : Fin 3).val : ZMod 3) + 1) = 0 := by decide
    rw [hl]
    exact KPTameGauss.cubicGaussSum_zero κ ψbar hbar.1
  rw [hg] at he
  norm_num [transportExponent] at he ⊢
  convert he using 1

theorem eventual_actual_first_two_shells_diag_two
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    (hconductor : HasConductorIntegers F q ψ)
    [Fintype (Residue F q)]
    (κ : MulChar (Residue F q) ℂ) (hκ : HasPiFirstOrientation F ζ hζ q π κ)
    (ψbar : AddChar (Residue F q) ℂ) (hbar : HasConductorOneResidue F q π ψ ψbar) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP (eta F ζ hζ q π 2) m f →
      let R := (scalarCoordinateEquiv F ζ hζ q S P hP .plus)
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ
          ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f))
      (∫ x in lowShell F q,
        jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π 2) R x ∂μ) +
        standardConductorIntegral F ζ hζ q S P hP μ hμ π ψ 2 f =
          -(rootMass F ζ hζ q μ m : ℂ) *
            ((residueCardinality (LocalField F q) : ℂ)⁻¹ +
              (residueCardinality (LocalField F q) : ℂ) ^ (-2 : ℤ)) := by
  obtain ⟨A, hA⟩ := eventual_actual_lowShell_diagonal_value F ζ hζ q S P hP
    htame hnormalized μ hμ π hπ
  obtain ⟨B, hB⟩ := eventual_actual_standard_conductor_diag_two F ζ hζ q S P hP μ hμ
    htame hnormalized π hπ ψ hψ κ hκ ψbar hbar
  refine ⟨max A B, ?_⟩
  intro m hm f hf
  have ha := hA m ((le_max_left _ _).trans hm) 2 f
  have hd : diagonalLift F ζ hζ q π (((2 : Fin 3).val : ℤ), 0) =
      eta F ζ hζ q π 2 := by
    simp [diagonalLift, eta, KPPGLLocalCover.A, KPStandardLocalRootLifts.A]
  rw [hd] at ha
  have hv := ha hf
  have hi : (∫ x in lowShell F q,
      jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π 2)
        ((scalarCoordinateEquiv F ζ hζ q S P hP .plus)
          (actualCanonicalReverseMap F ζ hζ q S P μ hμ
            ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f))) x ∂μ) =
      (∫ x in lowShell F q,
        ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
          ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f)).val
          (eta F ζ hζ q π 2 * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)).val 1 ∂μ) := by
    apply setIntegral_congr_fun (valuation (LocalField F q)).isOpen_integer.measurableSet
    intro x hx
    have hneg : -x ∈ (valuation (LocalField F q)).integer :=
      (valuation (LocalField F q)).integer.neg_mem hx
    have hp := (hconductor 1).mpr ((valuation (LocalField F q)).integer.one_mem) ⟨-x, hneg⟩
    simp only [mul_one] at hp
    simp only [jacquetIntegrand, hp, Units.val_one, mul_one]
    rfl
  dsimp only
  rw [hi, hv, hB m ((le_max_right _ _).trans hm) f hf]
  simp only [div_eq_mul_inv]
  ring

include S P hμ in

theorem actual_first_two_shells_diag_two_value_ne_zero
    (m : ℕ) (hm : 0 < m) :
    -(rootMass F ζ hζ q μ m : ℂ) *
      ((residueCardinality (LocalField F q) : ℂ)⁻¹ +
        (residueCardinality (LocalField F q) : ℂ) ^ (-2 : ℤ)) ≠ 0 := by
  have hmass : (rootMass F ζ hζ q μ m : ℂ) ≠ 0 := by
    exact_mod_cast (KPTameTransposeUnitNumeratorSteps.rootMass_pos F ζ hζ q S P μ hμ m hm).ne'
  have hQ : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := Residue F q))
  apply mul_ne_zero (neg_ne_zero.mpr hmass)
  have hpos : 0 < (residueCardinality (LocalField F q) : ℝ)⁻¹ +
      (residueCardinality (LocalField F q) : ℝ) ^ (-2 : ℤ) :=
    add_pos (inv_pos.mpr hQ) (zpow_pos hQ _)
  have he : ((residueCardinality (LocalField F q) : ℂ)⁻¹ +
      (residueCardinality (LocalField F q) : ℂ) ^ (-2 : ℤ)) =
      ((residueCardinality (LocalField F q) : ℝ)⁻¹ +
        (residueCardinality (LocalField F q) : ℝ) ^ (-2 : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [he]
  exact_mod_cast hpos.ne'

end DedekindZetaZeroFree.ActualReverseMinorStandardConductor

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ReverseFiniteMinor.HigherShellCancellation
section







section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorHigherShell
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair KPTameJacquetTestDuality
open KPTameTransposeKernelUnfoldingRaw KPTameValuationCoordinates
open KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation
open _root_.DedekindZetaZeroFree.ActualReverseMinorLowShell renaming numerator_family → numerator_family
open _root_.DedekindZetaZeroFree.ActualReverseMinorTestIntegral renaming actual_test_family_chamber → actual_test_family_chamber
open _root_.DedekindZetaZeroFree.ActualReverseMinorTestIntegral renaming actual_test_family_zero → actual_test_family_zero
open _root_.DedekindZetaZeroFree.ActualReverseMinorTestIntegral renaming testDeformation → testDeformation
open _root_.DedekindZetaZeroFree.ActualReverseMinorTestIntegral renaming testCompact → testCompact
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

private theorem actual_reverse_coordinate_eq_of_chamber_eq
    (f : sectionSpace S.borel P .minus 0)
    (g₁ g₂ : ActualCover F ζ hζ q)
    (heq : ∀ s : ℂ, convergenceHalfPlane .minus s →
      (∫ u : LocalField F q,
        ((testDeformation F ζ hζ q S P f s).val
          (kernelW (LocalField F q) S.borel .minus *
            S.borel.upperRoot (Multiplicative.ofAdd u) * g₁)).val 1 ∂μ) =
      (∫ u : LocalField F q,
        ((testDeformation F ζ hζ q S P f s).val
          (kernelW (LocalField F q) S.borel .minus *
            S.borel.upperRoot (Multiplicative.ofAdd u) * g₂)).val 1 ∂μ)) :
    ((actualCanonicalReverseMap F ζ hζ q S P μ hμ f).val g₁).val 1 =
      ((actualCanonicalReverseMap F ζ hζ q S P μ hμ f).val g₂).val 1 := by
  obtain ⟨H, _, hH, hspec⟩ := numerator_family F ζ hζ q S P μ hμ f
  have hch : ∀ s, convergenceHalfPlane .minus s → H g₁ s = H g₂ s := by
    intro s hs
    rw [hspec s (denominator_ne_zero_of_convergence (LocalField F q) .minus s hs),
      hspec s (denominator_ne_zero_of_convergence (LocalField F q) .minus s hs),
      actual_test_family_chamber F ζ hζ q S P μ hμ f s hs,
      actual_test_family_chamber F ζ hζ q S P μ hμ f s hs, heq s hs]
  have he : H g₁ 0 = H g₂ 0 := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun s _ => (hH g₁).analyticAt s) (fun s _ => (hH g₂).analyticAt s)
      isPreconnected_univ (Set.mem_univ (-1 : ℂ)) _ (Set.mem_univ (0 : ℂ))
    have hn : ∀ᶠ s : ℂ in 𝓝 (-1 : ℂ), s.re < -(1 / 6 : ℝ) :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num)
    filter_upwards [hn] with s hs
    exact hch s hs
  rw [hspec 0 (denominator_ne_zero_at_zero (LocalField F q) .minus),
    hspec 0 (denominator_ne_zero_at_zero (LocalField F q) .minus),
    actual_test_family_zero F ζ hζ q S P μ hμ,
    actual_test_family_zero F ζ hζ q S P μ hμ] at he
  exact mul_left_cancel₀ (denominator_ne_zero_at_zero (LocalField F q) .minus) he

variable (coordinates : ∀ ε : Sign,
  sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε)
  (hcoordinates : ∀ ε f g, (coordinates ε f).val g = (f.val g).val 1)

include hcoordinates in

theorem eventual_actual_higher_shell_cancellation
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hconductor : HasConductorIntegers F q ψ)
    (i : Fin 3) (f' : DiagonalValuations) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π f') m f →
      ∀ r : ℕ, 2 ≤ r →
        (∫ x in expandingBall F q π r \ expandingBall F q π (r-1),
          ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
            ((coordinates .minus).symm f)).val
            (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)).val 1 *
                (ψ (Multiplicative.ofAdd (-x)) : ℂ) ∂μ) = 0 := by
  obtain ⟨t, htball, ht⟩ :=
    KPTameTransposeKernelUnfoldingRaw.HigherShellCancellation.exists_conductor_one_translation
      F q π hπ ψ hconductor
  obtain ⟨M, hM⟩ := deep_diagonal_test_cubic_unit_conjugation
    F ζ hζ q S P hP coordinates hcoordinates htame π f'
  refine ⟨M, ?_⟩
  intro m hm f hf r hr
  apply KPTameTransposeKernelUnfoldingRaw.HigherShellCancellation.integral_zero_of_translation
    F q π hπ μ ψ t htball ht _ r hr
  intro x hx
  apply actual_reverse_coordinate_eq_of_chamber_eq F ζ hζ q S P μ hμ
  intro s hs
  obtain ⟨c, hc, hxt⟩ := high_shell_translation_is_cubic_unit_multiple
    F q htame π hπ r hr x hx t htball
  have hroot (u : LocalField F q) :
      (S.borel.upperRoot (Multiplicative.ofAdd u) : ActualCover F ζ hζ q) =
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u := (S.openCell P).upper_eq u
  simp only [hroot, hxt]
  simpa only [eta, testDeformation, testCompact, deformedTest] using
    reverse_integral_cubic_unit_change_variable F ζ hζ q S μ (π ^ i.val) c hc
      (fun g => ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1)
      (hM m hm f hf c hc s) x

end DedekindZetaZeroFree.ActualReverseMinorHigherShell

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorStableAssembly
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair KPTameJacquetTestDuality
open KPTameTransposeKernelUnfoldingRaw KPTameValuationCoordinates
open _root_.DedekindZetaZeroFree.ActualReverseMinorHigherShell renaming eventual_actual_higher_shell_cancellation → eventual_actual_higher_shell_cancellation
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))

private theorem valuation_norm_le (x y : LocalField F q) :
    valuation (LocalField F q) x ≤ valuation (LocalField F q) y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.Compatible.vle_iff_le]
  change Valued.v x ≤ Valued.v y ↔ _
  exact (Valued.toNormedField.norm_le_iff).symm

private theorem ball_norm (π : (LocalField F q)ˣ) (r : ℕ) (x : LocalField F q) :
    x ∈ expandingBall F q π r ↔ ‖x‖ ≤ ‖(π : LocalField F q)‖⁻¹ ^ r := by
  let a : LocalField F q := ((π ^ r : (LocalField F q)ˣ) : LocalField F q)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (π ^ r).ne_zero
  have hn : ‖a‖ = ‖(π : LocalField F q)‖⁻¹ ^ r := by
    simp [a, norm_inv, norm_pow, inv_pow]
  have hm : ∀ y : LocalField F q, y ∈ (valuation (LocalField F q)).integer ↔ ‖y‖ ≤ 1 := by
    intro y
    rw [Valuation.mem_integer_iff, ← map_one (valuation (LocalField F q)), valuation_norm_le]
    simp
  change (∃ u : (valuation (LocalField F q)).integer, x = a * (u : LocalField F q)) ↔ _
  rw [← hn]
  constructor
  · rintro ⟨u, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hm _).mp u.property)
  · intro hx
    refine ⟨⟨x / a, (hm _).mpr ?_⟩, (mul_div_cancel₀ x ha).symm⟩
    rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]
    exact hx

private theorem stableIntegral_of_higher_shell_cancellation
    (μ : Measure (LocalField F q)) (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (g : LocalField F q → ℂ)
    (hint : ∀ r : ℕ, IntegrableOn g (expandingBall F q π r) μ)
    (hcancel : ∀ r : ℕ, 2 ≤ r →
      (∫ x in expandingBall F q π r \ expandingBall F q π (r - 1), g x ∂μ) = 0) :
    HasStableIntegral F q μ π g
      ((∫ x in lowShell F q, g x ∂μ) +
       (∫ x in conductorOneShell F q π, g x ∂μ)) := by
  have hv : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.lt_iff_lt.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) <
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  have hn : 1 ≤ ‖(π : LocalField F q)‖⁻¹ := by
    have hh := not_le.mpr hv
    rw [← map_one (valuation (LocalField F q)), valuation_norm_le] at hh
    have hp : 0 < ‖(π : LocalField F q)‖ := norm_pos_iff.mpr π.ne_zero
    exact le_of_lt (one_lt_inv₀ hp |>.mpr (by simpa using not_le.mp hh))
  have hmeas : ∀ r, MeasurableSet (expandingBall F q π r) := by
    intro r
    have hset : expandingBall F q π r =
        (fun x : LocalField F q => ‖x‖) ⁻¹' Set.Iic (‖(π : LocalField F q)‖⁻¹ ^ r) := by
      ext x
      exact ball_norm F q π r x
    rw [hset]
    exact measurableSet_Iic.preimage (by fun_prop)
  have hmono : Monotone (expandingBall F q π) := by
    intro r s hrs x hx
    rw [ball_norm] at hx ⊢
    exact hx.trans (pow_le_pow_right₀ hn hrs)
  have hzero : expandingBall F q π 0 = lowShell F q := by
    ext x
    simp only [expandingBall, lowShell, pow_zero, Units.val_one, inv_one, one_mul,
      Set.mem_setOf_eq, Valuation.mem_integer_iff]
    constructor
    · rintro ⟨o, rfl⟩
      exact (Valuation.mem_integer_iff _ _).mp o.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hbase : (∫ x in expandingBall F q π 1, g x ∂μ) =
      (∫ x in lowShell F q, g x ∂μ) +
      (∫ x in conductorOneShell F q π, g x ∂μ) := by
    have he := setIntegral_sdiff (hmeas 0) (hint 1) (hmono (by omega : 0 ≤ 1))
    rw [hzero] at he
    unfold conductorOneShell
    linear_combination -he
  have heq : ∀ r : ℕ, 1 ≤ r →
      (∫ x in expandingBall F q π r, g x ∂μ) =
      (∫ x in expandingBall F q π 1, g x ∂μ) := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro hr
      by_cases h : r = 0
      · subst r
        rfl
      · have he := setIntegral_sdiff (hmeas r) (hint (r + 1))
          (hmono (Nat.le_succ r))
        have hc := hcancel (r + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hc
        rw [hc] at he
        exact (sub_eq_zero.mp he.symm).trans (ih (by omega))
  exact ⟨1, fun r hr => ⟨hint r, (heq r hr).trans hbase⟩⟩

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (coordinates : ∀ ε : Sign,
    sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε)
  (hcoordinates : ∀ ε f g, (coordinates ε f).val g = (f.val g).val 1)

include hcoordinates in
theorem eventual_actual_stable_value_eq_two_shells
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    (hconductor : HasConductorIntegers F q ψ)
    (i : Fin 3) (f' : DiagonalValuations) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π f') m f →
      let Rf := coordinates .plus
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ ((coordinates .minus).symm f))
      HasStableValue F ζ hζ q S P hP .plus π ψ μ (eta F ζ hζ q π i) Rf
        ((∫ x in lowShell F q,
          jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π i) Rf x ∂μ) +
        (∫ x in conductorOneShell F q π,
          jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π i) Rf x ∂μ)) := by
  obtain ⟨M, hM⟩ := eventual_actual_higher_shell_cancellation F ζ hζ q S P hP μ hμ
    coordinates hcoordinates htame π hπ ψ hconductor i f'
  refine ⟨M, ?_⟩
  intro m hm f hf
  dsimp only
  let Rf := coordinates .plus
    (actualCanonicalReverseMap F ζ hζ q S P μ hμ ((coordinates .minus).symm f))
  have hint (r : ℕ) := KPTameJacquetBruhatTests.jacquet_integrable_on_expanding_ball
    F ζ hζ q S P hP .plus π ψ hψ μ (eta F ζ hζ q π i) Rf r
  have hcancel (r : ℕ) (hr : 2 ≤ r) :
      (∫ x in expandingBall F q π r \ expandingBall F q π (r - 1),
        jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π i) Rf x ∂μ) = 0 := by
    simpa only [Rf, jacquetIntegrand, hcoordinates] using hM m hm f hf r hr
  exact stableIntegral_of_higher_shell_cancellation F q μ π hπ _ hint hcancel

end DedekindZetaZeroFree.ActualReverseMinorStableAssembly

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ReverseFiniteMinor.OffDiagonalBorelCancellation
section







noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorOffDiagonal
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
open KPTameTransposeLowShellSupport
open _root_.DedekindZetaZeroFree.KPTameTransposeLowShellSupport renaming eventual_actual_compact_normalizers → eventual_actual_compact_normalizers
open _root_.DedekindZetaZeroFree.KPTameTransposeLowShellSupport renaming unitDilation_preservesLowShellHaar → unitDilation_preservesLowShellHaar
open _root_.DedekindZetaZeroFree.KPTameTransposeLowShellSupport renaming unitDilation → unitDilation
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

 def offDiagonalReverseLinear
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    scalarSections F ζ hζ q S P hP .minus →ₗ[ℂ]
      scalarSections F ζ hζ q S P hP .plus :=
  (scalarCoordinateEquiv F ζ hζ q S P hP .plus).toLinearMap.comp
    ((actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm.toLinearMap)

private theorem offDiagonalReverseLinear_intertwines
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (t : ActualCover F ζ hζ q) (f : scalarSections F ζ hζ q S P hP .minus) :
    offDiagonalReverseLinear F ζ hζ q S P hP μ hμ
      (scalarAction F ζ hζ q S P hP .minus t f) =
    scalarAction F ζ hζ q S P hP .plus t
      (offDiagonalReverseLinear F ζ hζ q S P hP μ hμ f) := by
  let v := (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f
  have he : (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm
      (scalarAction F ζ hζ q S P hP .minus t f) = IMinus S.borel P t v := by
    apply (scalarCoordinateEquiv F ζ hζ q S P hP .minus).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = scalarAction F ζ hζ q S P hP .minus t
      (scalarCoordinateEquiv F ζ hζ q S P hP .minus v)
    rw [LinearEquiv.apply_symm_apply]
  change (scalarCoordinateEquiv F ζ hζ q S P hP .plus)
    (actualCanonicalReverseMap F ζ hζ q S P μ hμ _) = _
  erw [he]
  exact congrArg (scalarCoordinateEquiv F ζ hζ q S P hP .plus)
    (actualCanonicalReverseLinear_intertwines F ζ hζ q S P μ hμ t v)

private theorem actual_lowShell_covariance
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (a e t : ActualCover F ζ hζ q) (m : ℕ)
    (hnormalW : ∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m)
    (hnormalT : ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
      t⁻¹ * k * t ∈ splitCongruenceSet F ζ hζ q m)
    (bminus bplus : BL F ζ hζ q S P)
    (hbminus : a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) * t =
      bminus * (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q)))
    (σ : LocalField F q → LocalField F q)
    (hσ : MeasurePreserving σ (μ.restrict (lowShell F q)) (μ.restrict (lowShell F q)))
    (hσemb : MeasurableEmbedding σ)
    (hbplus : ∀ x ∈ lowShell F q,
      (e * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) (σ x)) * t =
      bplus * (e * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP a m f) :
    let J : ℂ := ∫ x in lowShell F q,
      (offDiagonalReverseLinear F ζ hζ q S P hP μ hμ f).val
        (e * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∂μ
    chi F ζ hζ q S P hP .minus bminus * J =
      chi F ζ hζ q S P hP .plus bplus * J := by
  let R := offDiagonalReverseLinear F ζ hζ q S P hP μ hμ
  let g : LocalField F q → ActualCover F ζ hζ q := fun x =>
    e * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) x
  have hfEigen : scalarAction F ζ hζ q S P hP .minus t f =
      chi F ζ hζ q S P hP .minus bminus • f := by
    apply Subtype.ext
    funext x
    exact minusTest_unit_eigen_of_chart_normalization F ζ hζ q S P hP a t m
      hnormalW hnormalT bminus hbminus f hf x
  have hREigen : scalarAction F ζ hζ q S P hP .plus t (R f) =
      chi F ζ hζ q S P hP .minus bminus • R f := by
    rw [← offDiagonalReverseLinear_intertwines F ζ hζ q S P hP μ hμ]
    rw [hfEigen, map_smul]
  have hpoint : ∀ x ∈ lowShell F q,
      chi F ζ hζ q S P hP .minus bminus * (R f).val (g (σ x)) =
      chi F ζ hζ q S P hP .plus bplus * (R f).val (g x) := by
    intro x hx
    have he := congrArg (fun v : scalarSections F ζ hζ q S P hP .plus =>
      v.val (g (σ x))) hREigen
    change (R f).val (g (σ x) * t) =
      chi F ζ hζ q S P hP .minus bminus * (R f).val (g (σ x)) at he
    rw [hbplus x hx, (R f).property.1] at he
    exact he.symm
  have hsubst : (∫ x in lowShell F q, (R f).val (g (σ x)) ∂μ) =
      ∫ x in lowShell F q, (R f).val (g x) ∂μ :=
    hσ.integral_comp hσemb (fun x => (R f).val (g x))
  dsimp only
  change chi F ζ hζ q S P hP .minus bminus * (∫ x in lowShell F q, (R f).val (g x) ∂μ) =
    chi F ζ hζ q S P hP .plus bplus * (∫ x in lowShell F q, (R f).val (g x) ∂μ)
  calc
    _ = chi F ζ hζ q S P hP .minus bminus * (∫ x in lowShell F q, (R f).val (g (σ x)) ∂μ) := by rw [hsubst]
    _ = ∫ x in lowShell F q, chi F ζ hζ q S P hP .minus bminus * (R f).val (g (σ x)) ∂μ := (integral_const_mul _ _).symm
    _ = ∫ x in lowShell F q, chi F ζ hζ q S P hP .plus bplus * (R f).val (g x) ∂μ :=
      setIntegral_congr_fun (valuation (LocalField F q)).isOpen_integer.measurableSet hpoint
    _ = _ := integral_const_mul _ _

set_option backward.isDefEq.respectTransparency false in

private theorem actual_lowShell_zero_of_full_chi_ne
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (a e t : ActualCover F ζ hζ q) (m : ℕ)
    (hnormalW : ∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m)
    (hnormalT : ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
      t⁻¹ * k * t ∈ splitCongruenceSet F ζ hζ q m)
    (bminus bplus : BL F ζ hζ q S P)
    (hbminus : a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) * t =
      bminus * (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q)))
    (σ : LocalField F q → LocalField F q)
    (hσ : MeasurePreserving σ (μ.restrict (lowShell F q)) (μ.restrict (lowShell F q)))
    (hσemb : MeasurableEmbedding σ)
    (hbplus : ∀ x ∈ lowShell F q,
      (e * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) (σ x)) * t =
      bplus * (e * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP a m f)
    (hchi : chi F ζ hζ q S P hP .minus bminus ≠
      chi F ζ hζ q S P hP .plus bplus) :
    let J : ℂ := ∫ x in lowShell F q,
      (offDiagonalReverseLinear F ζ hζ q S P hP μ hμ f).val
        (e * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∂μ
    J = 0 := by
  have hcov := actual_lowShell_covariance F ζ hζ q S P hP μ hμ a e t m hnormalW hnormalT bminus bplus hbminus
    σ hσ hσemb hbplus f hf
  dsimp only at hcov ⊢
  by_contra hJ
  exact hchi (mul_right_cancel₀ hJ hcov)

theorem actual_lowShell_integral_zero_of_differenceLabel_ne_zero
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (hnorm : KPTameTransposeLiteral.RawNormalizedExtension F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (i : Fin 3) (f' : DiagonalValuations)
    (hne : ((f'.1 - f'.2 - (i.val : ℤ) : ℤ) : ZMod 3) ≠ 0) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π f') m f →
      (∫ x in lowShell F q,
        ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
          ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f)).val
            (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)).val 1 ∂μ) = 0 := by
  set_option maxHeartbeats 1000000 in
  obtain ⟨u, hu⟩ := exists_tame_cubic_unit_detecting_exponent F ζ hζ q htame π hπ
    (f'.1 - f'.2 - (i.val : ℤ)) hne
  let a := KPTameLowShellConcreteCharts.diagonalTorus F ζ hζ q π f'
  let e := ActualFiniteTorus.torusLift F ζ hζ q (π ^ i.val)
  let bm := KPTameLowShellConcreteCharts.conjugateUnitBorel F ζ hζ q S P hP a u
  let bp := KPTameLowShellConcreteCharts.conjugateUnitBorel F ζ hζ q S P hP e u
  have hratio := KPTameLowShellConcreteCharts.concrete_chi_ratio F ζ hζ q S P hP
    hnorm π f' i u
  have hchi : chi F ζ hζ q S P hP .minus bm ≠ chi F ζ hζ q S P hP .plus bp := by
    intro heq
    have hp : chi F ζ hζ q S P hP .plus bp ≠ 0 := by
      exact mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)
    change chi F ζ hζ q S P hP .minus bm / chi F ζ hζ q S P hP .plus bp = _ at hratio
    rw [heq, div_self hp] at hratio
    exact hu hratio.symm
  obtain ⟨M, hM⟩ := eventual_actual_compact_normalizers F ζ hζ q htame
  refine ⟨M, fun m hm f hf => ?_⟩
  have hn := hM m hm
  have hnT : ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
    (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)⁻¹)⁻¹ * k *
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)⁻¹ ∈
        splitCongruenceSet F ζ hζ q m := by
    simpa only [map_inv] using hn.2 u⁻¹
  have hs : MeasurePreserving (fun x : LocalField F q =>
      x / (KPTameCompact.unitInclusion F q u : LocalField F q))
    (μ.restrict (lowShell F q)) (μ.restrict (lowShell F q)) := by
    convert unitDilation_preservesLowShellHaar F q μ hμ u⁻¹ using 1
    funext x
    change x / (KPTameCompact.unitInclusion F q u : LocalField F q) =
      (KPTameCompact.unitInclusion F q u⁻¹ : LocalField F q) * x
    simp [div_eq_mul_inv, mul_comm]
    all_goals rfl
  have hse : MeasurableEmbedding (fun x : LocalField F q =>
      x / (KPTameCompact.unitInclusion F q u : LocalField F q)) := by
    convert (unitDilation F q u⁻¹).toHomeomorph.measurableEmbedding using 1
    funext x
    change x / (KPTameCompact.unitInclusion F q u : LocalField F q) =
      (KPTameCompact.unitInclusion F q u⁻¹ : LocalField F q) * x
    simp [div_eq_mul_inv, mul_comm]
  simpa [e, ActualFiniteTorus.torusLift, ActualFiniteTorus.normalWord,
    ActualFiniteTorus.central, eta, offDiagonalReverseLinear,
    LinearMap.comp_apply, scalarCoordinateEquiv] using
    actual_lowShell_zero_of_full_chi_ne F ζ hζ q S P hP μ hμ a e
    (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)⁻¹)
    m hn.1 hnT bm bp
    (KPTameLowShellConcreteCharts.inner_chart F ζ hζ q S P hP a u)
    _ hs hse
    (fun x hx => KPTameLowShellConcreteCharts.concrete_outer_chart F ζ hζ q S P hP e u x)
    f hf hchi

end DedekindZetaZeroFree.ActualReverseMinorOffDiagonal

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TameTransposeShellCoefficients
section









section

noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralCoefficients

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
open _root_.DedekindZetaZeroFree.KPTameTransposeLiteralCoefficients renaming B_powers → B_powers
open _root_.DedekindZetaZeroFree.KPTameTransposeLiteralCoefficients renaming diagonal_scalar → diagonal_scalar

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

variable (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ξ : (valuation (LocalField F q)).integer) (hξ : IsPrimitiveRoot ξ 3)

theorem normalized_tame_extension_exists
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ P' : Polarization S.heisenberg,
      IsTamePolarization F ζ hζ q S P' ∧
        IsNormalizedTameExtension F ζ hζ q S P' := by
  exact KPTameTransposeLiteral.normalized_extension_exists F ζ hζ q S htame

end DedekindZetaZeroFree.KPTameTransposeLiteralCoefficients

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RationalCentralCharacter
section










section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem localValue_standard_diagonal (v : KPHilbert.Place F)
    (y : (KPHilbert.Completion F v)ˣ) :
    localValue F ζ hζ v (KPStandardLocalRootLifts.A F ζ hζ v y) =
      positiveComplex (sixthPower (Units.mk0 (localAbs F v y)
        (ne_of_gt (localAbs_pos F v y)))) := by
  have h1 : IsUnit ((KubotaRankTwo.d (KPHilbert.Completion F v) y 1 :
      Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0) := by
    rw [KubotaRankTwo.coe_d]; exact Units.isUnit y
  have h2 : IsUnit ((KubotaRankTwo.d (KPHilbert.Completion F v) y 1 :
      Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) := by
    rw [KubotaRankTwo.coe_d]; exact isUnit_one
  change localValue F ζ hζ v
    (⟨KubotaRankTwo.d (KPHilbert.Completion F v) y 1, 1⟩ :
      KPLocalCover.CubicGL2Raw F ζ hζ v) =
    positiveComplex (sixthPower (Units.mk0 (localAbs F v y)
      (ne_of_gt (localAbs_pos F v y))))
  rw [localValue, dif_pos ⟨h1, h2⟩]
  have hunit : h1.unit * h2.unit⁻¹ = y := by
    ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec, IsUnit.unit_spec,
      KubotaRankTwo.coe_d]
    simp
  rw [map_one, one_mul]
  congr 1
  congr 1
  congr 1
  rw [hunit]

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct

end

section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus
noncomputable section
set_option autoImplicit false

theorem local_value_modulus (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (h : IsUnit (g.g 0 0) ∧ IsUnit (g.g 1 1)) :
    ‖(KPGlobalCenterRationalCharacterExtension.localValue F ζ hζ v g : ℂ)‖ =
      ((KPGlobalCenterRationalCharacterExtension.sixthPower
        (localAbsUnit F v (h.1.unit * h.2.unit⁻¹)) : ℝ≥0) : ℝ) := by

  have hiota : ‖((KPGlobalTorusFunctionData.iota F ζ hζ g.epsilon : ℂˣ) : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := 6) _ (by decide)
    change (KPLocalCover.coefficientEmbedding F ζ hζ
      (KPLocalCover.threeToSix F g.epsilon) : ℂ) ^ 6 = 1
    have hp : (KPLocalCover.threeToSix F g.epsilon) ^ 6 = 1 :=
      Subtype.ext (KPLocalCover.threeToSix F g.epsilon).property
    have hm := congrArg (fun z : ℂˣ => (z : ℂ))
      (congrArg (KPLocalCover.coefficientEmbedding F ζ hζ) hp)
    simpa using hm

  have hpos : ∀ u : (ℝ≥0)ˣ,
      ‖((KPGlobalCenterRationalCharacterExtension.positiveComplex u : ℂˣ) : ℂ)‖ =
        ((u : ℝ≥0) : ℝ) := by
    intro u
    simp [KPGlobalCenterRationalCharacterExtension.positiveComplex]
  rw [KPGlobalCenterRationalCharacterExtension.localValue, dif_pos h, Units.val_mul, norm_mul,
    hiota, one_mul, hpos]
  rfl

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus

end

section
open scoped Classical BigOperators NNReal
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus
noncomputable section
set_option autoImplicit false

theorem finite_product_modulus_transport {I : Type*}
    (f : I → ℂˣ) (a : I → (ℝ≥0)ˣ) (χ : (ℝ≥0)ˣ →* (ℝ≥0)ˣ)
    (hf : Function.HasFiniteMulSupport f)
    (ha : Function.HasFiniteMulSupport a)
    (h : ∀ i, ‖(f i : ℂ)‖ = ((χ (a i) : ℝ≥0) : ℝ)) :
    ‖((∏ᶠ i, f i : ℂˣ) : ℂ)‖ = ((χ (∏ᶠ i, a i) : ℝ≥0) : ℝ) := by
  classical

  set s : Finset I := hf.toFinset ∪ ha.toFinset with hs
  have hfs : hf.toFinset ⊆ s := by rw [hs]; exact Finset.subset_union_left
  have has : ha.toFinset ⊆ s := by rw [hs]; exact Finset.subset_union_right
  rw [finprod_eq_prod_of_mulSupport_toFinset_subset f hf hfs,
      finprod_eq_prod_of_mulSupport_toFinset_subset a ha has]

  have hcoe : ((∏ i ∈ s, f i : ℂˣ) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
    map_prod (Units.coeHom ℂ) f s
  rw [hcoe, norm_prod]

  have hχ : χ (∏ i ∈ s, a i) = ∏ i ∈ s, χ (a i) := map_prod χ a s
  rw [hχ]
  rw [show ((∏ i ∈ s, χ (a i) : (ℝ≥0)ˣ) : ℝ≥0) = ∏ i ∈ s, (χ (a i) : ℝ≥0) from
        map_prod (Units.coeHom ℝ≥0) (fun i => χ (a i)) s]
  rw [NNReal.coe_prod]
  exact Finset.prod_congr rfl (fun i _ => h i)

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus

end

section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem cube_diagonal_product (y : CubicCharacters.cubes (Ideles F))
    (x : Raw F ζ hζ)
    (hx : ∀ v, x v = KPStandardLocalRootLifts.A F ζ hζ v
      (KPGlobalCubicIdelePairing.ideleEval F v y.val)) :
    (∃ z : Z F ζ hζ, z.val.val =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x)) ∧
    (∀ hc : x ∈ rawCenter F ζ hζ,
      rawProduct F ζ hζ ⟨x, hc⟩ =
        positiveComplex (sixthPower (KPGlobalTorusFunctionData.ideleAbs F y.val))) := by
  constructor
  · obtain ⟨t, ht, hp⟩ :=
      CubeDiagonalProduct.standard_diagonal_torus_ratio F ζ hζ y.val x hx
    have hc : t ∈ Z F ζ hζ := by
      rw [CubeDiagonalProduct.covered_torus_center_eq_cubes F ζ hζ]
      change KPGlobalTorusFunctionData.p F ζ hζ t ∈ CubicCharacters.cubes (Ideles F)
      rw [hp]
      exact y.property
    exact ⟨⟨t, hc⟩, ht⟩
  · intro hc
    letI : NumberField.IsTotallyComplex F := primitive12_totallyComplex F ζ hζ
    let f : KPHilbert.Place F → (ℝ≥0)ˣ := fun v =>
      Units.mk0 (localAbs F v (KPGlobalCubicIdelePairing.ideleEval F v y.val))
        (ne_of_gt (localAbs_pos F v (KPGlobalCubicIdelePairing.ideleEval F v y.val)))
    have hf : Function.HasFiniteMulSupport f :=
      CubeDiagonalProduct.idele_localAbs_hasFiniteMulSupport F y.val
    change (∏ᶠ v, localValue F ζ hζ v (x v)) = _
    calc
      (∏ᶠ v, localValue F ζ hζ v (x v)) =
          ∏ᶠ v, (positiveComplex.comp sixthPower) (f v) := by
        apply finprod_congr
        intro v
        rw [hx v]
        exact CubeDiagonalProduct.localValue_standard_diagonal F ζ hζ v _
      _ = (positiveComplex.comp sixthPower) (∏ᶠ v, f v) :=
        ((positiveComplex.comp sixthPower).map_finprod hf).symm
      _ = positiveComplex (sixthPower (KPGlobalTorusFunctionData.ideleAbs F y.val)) := by
        rw [show (∏ᶠ v, f v) = KPGlobalTorusFunctionData.ideleAbs F y.val from
          CubeDiagonalProduct.idele_localAbs_finprod F y.val]
        rfl

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension

end

section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem raw_product_modulus (x : rawCenter F ζ hζ) (z : Z F ζ hζ)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = z.val.val) :
    ‖(rawProduct F ζ hζ x : ℂ)‖ =
      ((sixthPower (KPGlobalTorusFunctionData.delta F ζ hζ z.val) : ℝ≥0) : ℝ) := by
  have hF : NumberField.InfinitePlace.nrRealPlaces F = 0 :=
    NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
      (by norm_num) hζ
  let u := KPGlobalTorusFunctionData.p F ζ hζ z.val
  obtain ⟨ha, hprod⟩ :=
    KPGlobalCenterRationalCharacterModulus.idele_abs_finite_product F hF u
  have hlocal (v : KPHilbert.Place F) :
      ‖(localValue F ζ hζ v (x.val v) : ℂ)‖ =
        ((sixthPower (KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
          (KPGlobalCubicIdelePairing.ideleEval F v u)) : ℝ≥0) : ℝ) := by
    obtain ⟨h, hr⟩ :=
      KPGlobalCenterRationalCharacterModulus.raw_torus_local_ratio
        F ζ hζ x.val z.val hx v
    rw [KPGlobalCenterRationalCharacterModulus.local_value_modulus
      F ζ hζ v (x.val v) h, hr]
  have hm := KPGlobalCenterRationalCharacterModulus.finite_product_modulus_transport
    (fun v => localValue F ζ hζ v (x.val v))
    (fun v => KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
      (KPGlobalCubicIdelePairing.ideleEval F v u))
    sixthPower ((raw_character_laws F ζ hζ).1 x) ha hlocal
  rw [hprod] at hm
  simpa only [rawProduct, KPGlobalTorusFunctionData.delta,
    MonoidHom.comp_apply, u] using hm

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension

end

section

open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacter
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev E := KPGlobalTorusFunctionData.E F ζ hζ
abbrev Z := KPGlobalTorusFunctionData.Z F ζ hζ
abbrev Ideles := KPGlobalTorusFunctionData.Ideles F
abbrev Raw := KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ

private lemma diag_inverse (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit⁻¹.val = A⁻¹ 0 0 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 0 0) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h10, mul_zero, add_zero, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit_spec
  change A⁻¹ 0 0 * A 0 0 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 0 0 * A 0 0) := by rw [h]
    _ = A⁻¹ 0 0 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma diag_inverse11 (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹.val = A⁻¹ 1 1 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 1 1) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h01, mul_zero, zero_add, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit_spec
  change A⁻¹ 1 1 * A 1 1 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 1 1 * A 1 1) := by rw [h]
    _ = A⁻¹ 1 1 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma preimage_diag (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈
      KPGlobalTorusFunctionData.ordinaryTorus F) : A 1 0 = 0 ∧ A 0 1 = 0 := by
  obtain ⟨B, hB, h10, h01⟩ := hA
  rw [QuotientGroup.mk'_eq_mk'] at hB
  obtain ⟨z, hz, he⟩ := hB
  obtain ⟨u, rfl⟩ := hz
  rw [← he]
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
private lemma ratio_continuous : Continuous (KPGlobalTorusFunctionData.torusRatio F) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  let S := (KPGlobalTorusFunctionData.ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).1.unit
  let w (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).2.unit
  have hu : Continuous u := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (u A).val)
      have he : (fun A : q ⁻¹' S => (u A).val) = fun A => A.val 0 0 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (u A)⁻¹.val) = fun A => A.val⁻¹ 0 0 := by
        funext A; exact diag_inverse F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (u A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have hw : Continuous w := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (w A).val)
      have he : (fun A : q ⁻¹' S => (w A).val) = fun A => A.val 1 1 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (w A)⁻¹.val) = fun A => A.val⁻¹ 1 1 := by
        funext A; exact diag_inverse11 F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (w A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have he : (KPGlobalTorusFunctionData.torusRatio F) ∘ S.restrictPreimage q =
      fun A => u A * (w A)⁻¹ := by
    funext A
    apply Units.ext
    exact KPGlobalTorusFunctionData.ratio_formula F _ A.val rfl
      (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
  rw [he]
  exact hu.mul hw.inv

private theorem p_continuous : Continuous (KPGlobalTorusFunctionData.p F ζ hζ) := by
  apply (ratio_continuous F).comp
  exact ((KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
    continuous_subtype_val).subtype_mk (fun t => t.property)

private theorem ideleAbs_continuous : Continuous (KPGlobalTorusFunctionData.ideleAbs F) := by
  have hfinite : Continuous (FiniteIdeleGroup.absoluteNorm (K := F)) := by
    apply continuous_of_continuousAt_one
    apply (continuousAt_const (y := (1 : ℝ≥0ˣ))).congr_of_eventuallyEq
    have ho : IsOpen (FiniteIdeleGroup.integralSubgroup (K := F) :
        Set (FiniteIdeleGroup F)) := by
      simpa only [Finset.coe_empty, FiniteIdeleGroup.supportedAt_empty] using
        (FiniteIdeleGroup.isOpen_supportedAt (K := F) ∅)
    filter_upwards [ho.mem_nhds (Subgroup.one_mem _)] with a ha
    exact IdeleGroup.finite_absoluteNorm_eq_one_of_integral a ha
  have hidele : Continuous (IdeleGroup.absoluteNorm (K := F)) :=
    (hfinite.comp continuous_snd).mul
      ((InfiniteIdeleGroup.continuous_archimedeanNorm.comp continuous_fst).inv)
  exact (hidele.comp (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm.continuous).inv

def localAbs (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) : ℝ≥0 := by
  cases v with
  | inl w => exact ‖(y : w.Completion)‖₊ ^ 2
  | inr q => exact ‖(y : q.adicCompletion F)‖₊

theorem localAbs_pos (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) :
    0 < localAbs F v y := by
  cases v with
  | inl w => exact pow_pos (by exact_mod_cast norm_pos_iff.mpr (Units.ne_zero y)) 2
  | inr q => exact_mod_cast norm_pos_iff.mpr (Units.ne_zero y)

def positiveComplex : (ℝ≥0)ˣ →* ℂˣ :=
  Units.map (Complex.ofRealHom.toMonoidHom.comp NNReal.toRealHom.toMonoidHom)

def sixthPower : (ℝ≥0)ˣ →* (ℝ≥0)ˣ := Units.map (NNReal.rpowMonoidHom (1 / 6))

def localValue (v : KPHilbert.Place F) (g : KPLocalCover.CubicGL2Raw F ζ hζ v) : ℂˣ :=
  if h : IsUnit (g.g 0 0) ∧ IsUnit (g.g 1 1) then
    KPGlobalTorusFunctionData.iota F ζ hζ g.epsilon *
      positiveComplex (sixthPower (Units.mk0
        (localAbs F v (h.1.unit * h.2.unit⁻¹)) (ne_of_gt (localAbs_pos F v _))))
  else 1

private theorem central_mul_A (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F)
    (y : (KPHilbert.Completion F v)ˣ) :
    KPLocalCover.centralInjection F ζ hζ v ε * KPStandardLocalRootLifts.A F ζ hζ v y =
      (⟨KubotaRankTwo.d (KPHilbert.Completion F v) y 1, ε⟩ :
        KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  have hg : (KPLocalCover.centralInjection F ζ hζ v ε *
      KPStandardLocalRootLifts.A F ζ hζ v y).g =
      KubotaRankTwo.d (KPHilbert.Completion F v) y 1 := by
    simp [KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
  have he : (KPLocalCover.centralInjection F ζ hζ v ε *
      KPStandardLocalRootLifts.A F ζ hζ v y).epsilon = ε := by
    simp [KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
  exact KPLocalCover.CubicGL2Raw.mk.injEq _ _ _ _ |>.mpr ⟨hg, he⟩

private theorem localValue_diag (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F)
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

theorem localValue_complex (w : InfinitePlace F) (ε : rootsOfUnity 3 F)
    (y : (KPHilbert.Completion F (Sum.inl w))ˣ) :
    localValue F ζ hζ (Sum.inl w)
      (KPLocalCover.centralInjection F ζ hζ (Sum.inl w) ε *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) y) =
      KPGlobalTorusFunctionData.iota F ζ hζ ε *
        positiveComplex (sixthPower (Units.mk0 (localAbs F (Sum.inl w) y)
          (ne_of_gt (localAbs_pos F (Sum.inl w) y)))) := by
  rw [central_mul_A F ζ hζ, localValue_diag F ζ hζ]

theorem localValue_finite_cube (q : HeightOneSpectrum (𝓞 F)) (ε : rootsOfUnity 3 F)
    (y : CubicCharacters.cubes (KPHilbert.Completion F (Sum.inr q))ˣ) :
    localValue F ζ hζ (Sum.inr q)
      (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) ε *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) y.val) =
      KPGlobalTorusFunctionData.iota F ζ hζ ε *
        positiveComplex (sixthPower (Units.mk0 (localAbs F (Sum.inr q) y.val)
          (ne_of_gt (localAbs_pos F (Sum.inr q) y.val)))) := by
  rw [central_mul_A F ζ hζ, localValue_diag F ζ hζ]

def rawCenter : Subgroup (Raw F ζ hζ) :=
  ((Z F ζ hζ).map (E F ζ hζ).subtype).comap
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

def rawProduct (x : rawCenter F ζ hζ) : ℂˣ :=
  ∏ᶠ v, localValue F ζ hζ v (x.val v)

private theorem localAbs_one (v : KPHilbert.Place F) :
    localAbs F v (1 : (KPHilbert.Completion F v)ˣ) = 1 := by
  cases v with
  | inl w => simp [localAbs]
  | inr q => simp [localAbs]

private theorem localValue_one (v : KPHilbert.Place F) :
    localValue F ζ hζ v (1 : KPLocalCover.CubicGL2Raw F ζ hζ v) = 1 := by
  have h1 : IsUnit ((1 : KPLocalCover.CubicGL2Raw F ζ hζ v).g 0 0) := by
    rw [KPLocalCover.one_g]; exact isUnit_one
  have h2 : IsUnit ((1 : KPLocalCover.CubicGL2Raw F ζ hζ v).g 1 1) := by
    rw [KPLocalCover.one_g]; exact isUnit_one
  have hu1 : h1.unit = 1 := by
    ext
    rw [IsUnit.unit_spec, KPLocalCover.one_g]
    simp
  have hu2 : h2.unit = 1 := by
    ext
    rw [IsUnit.unit_spec, KPLocalCover.one_g]
    simp
  rw [localValue, dif_pos ⟨h1, h2⟩]
  simp only [hu1, hu2, inv_one, mul_one, localAbs_one F v]
  simp

theorem localValue_finiteSupport (x : rawCenter F ζ hζ) :
    Function.HasFiniteMulSupport (fun v => localValue F ζ hζ v (x.val v)) := by
  exact (KPGlobalCenterRationalCharacterExtension.raw_character_laws F ζ hζ).1 x

theorem rawProduct_one : rawProduct F ζ hζ 1 = 1 := by
  rw [rawProduct]
  have hf : (fun v => localValue F ζ hζ v ((1 : rawCenter F ζ hζ).val v)) =
      fun _ => 1 := by
    funext v
    rw [show (1 : rawCenter F ζ hζ).val v = 1 from rfl, localValue_one F ζ hζ]
  rw [hf]
  exact finprod_one

theorem rawProduct_mul (x y : rawCenter F ζ hζ) :
    rawProduct F ζ hζ (x * y) = rawProduct F ζ hζ x * rawProduct F ζ hζ y := by
  exact (KPGlobalCenterRationalCharacterExtension.raw_character_laws F ζ hζ).2.1 x y

theorem rawProduct_continuous : Continuous (rawProduct F ζ hζ) := by
  exact (KPGlobalCenterRationalCharacterExtension.raw_character_laws F ζ hζ).2.2

private theorem localValue_central (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F) :
    localValue F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v ε) =
      KPGlobalTorusFunctionData.iota F ζ hζ ε := by
  have h := localValue_diag F ζ hζ v ε 1
  have hd : KubotaRankTwo.d (KPHilbert.Completion F v) (1 : (KPHilbert.Completion F v)ˣ) 1 = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  change localValue F ζ hζ v ⟨1, ε⟩ = _
  simpa [hd, localAbs_one] using h

theorem rawProduct_productOne (x : rawCenter F ζ hζ)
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
  simp [he1, he2, localAbs_one, KPScalarSplitCentral.scalarHom,
    KPScalarSplitCentral.scalarLift, KPLocalCover.sectionMap]

theorem rawProduct_splitScalar (u : Ideles F) (x : rawCenter F ζ hζ)
    (hx : x.val = KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u) :
    rawProduct F ζ hζ x = 1 := by
  unfold rawProduct
  have hf : (fun v => localValue F ζ hζ v (x.val v)) = fun _ => 1 := by
    funext v
    rw [hx]
    exact localValue_scalar F ζ hζ v _
  rw [hf]
  exact finprod_one

theorem center_has_raw_lift (z : Z F ζ hζ) :
    ∃ x : rawCenter F ζ hζ,
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = z.val.val := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) z.val.val
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (KPAdelicCoverRestrictedProduct.M F ζ hζ) a
  have he : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) = z.val.val := by
    change QuotientGroup.mk' _ (QuotientGroup.mk' _ x) = z.val.val
    rw [hx, ha]
  refine ⟨⟨x, ?_⟩, he⟩
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) ∈ (Z F ζ hζ).map (E F ζ hζ).subtype
  rw [he]
  exact ⟨z.val, z.property, rfl⟩

theorem rawProduct_independent (x y : rawCenter F ζ hζ)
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
  have hunit : rawProduct F ζ hζ (x * y⁻¹) = 1 := by
    have he : x * y⁻¹ = ((x * y⁻¹) * s⁻¹) * s := by group
    rw [he, rawProduct_mul, rawProduct_productOne F ζ hζ _ hm,
      rawProduct_splitScalar F ζ hζ u s rfl, mul_one]
  have he : x = (x * y⁻¹) * y := by group
  rw [he, rawProduct_mul, hunit, one_mul]

def omegaValue (z : Z F ζ hζ) : ℂˣ :=
  rawProduct F ζ hζ (Classical.choose (center_has_raw_lift F ζ hζ z))

theorem omegaValue_one : omegaValue F ζ hζ 1 = 1 := by
  unfold omegaValue
  rw [rawProduct_independent F ζ hζ _ 1
    (by simpa using Classical.choose_spec (center_has_raw_lift F ζ hζ 1))]
  exact rawProduct_one F ζ hζ

theorem omegaValue_mul (x y : Z F ζ hζ) :
    omegaValue F ζ hζ (x * y) = omegaValue F ζ hζ x * omegaValue F ζ hζ y := by
  let rx := Classical.choose (center_has_raw_lift F ζ hζ x)
  let ry := Classical.choose (center_has_raw_lift F ζ hζ y)
  have hx := Classical.choose_spec (center_has_raw_lift F ζ hζ x)
  have hy := Classical.choose_spec (center_has_raw_lift F ζ hζ y)
  unfold omegaValue
  rw [rawProduct_independent F ζ hζ _ (rx * ry) (by
    simp only [Subgroup.coe_mul, map_mul]
    exact (Classical.choose_spec (center_has_raw_lift F ζ hζ (x * y))).trans
      (congrArg₂ (· * ·) hx hy).symm)]
  exact rawProduct_mul F ζ hζ rx ry

theorem omegaValue_continuous : Continuous (omegaValue F ζ hζ) := by
  letI := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI : ∀ v : KPHilbert.Place F, IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
    intro v
    cases v with
    | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
    | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2
  letI : Fact (∀ v, IsOpen (KPAdelicCoverRestrictedProduct.compact F ζ hζ v :
      Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) :=
    ⟨KPAdelicCoverRestrictedProduct.compact_open F ζ hζ⟩
  letI : IsTopologicalGroup (Raw F ζ hζ) := RestrictedProduct.isTopologicalGroup
    (R := fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
    (B := KPAdelicCoverRestrictedProduct.compact F ζ hζ)
  letI : IsTopologicalGroup (KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.1
  let S := ((Z F ζ hζ).map (E F ζ hζ).subtype : Set (KPGlobalTorusFunctionData.G F ζ hζ))
  let q := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)
  have hq : IsOpenQuotientMap q :=
    (QuotientGroup.isOpenQuotientMap_mk).comp QuotientGroup.isOpenQuotientMap_mk
  let fromS (g : S) : Z F ζ hζ :=
    ⟨⟨g.val, by obtain ⟨z, hz, he⟩ := g.property; exact he ▸ z.property⟩,
      by obtain ⟨z, hz, he⟩ := g.property
         have hzg : (⟨g.val, by obtain ⟨z, hz, he⟩ := g.property; exact he ▸ z.property⟩ : E F ζ hζ) = z :=
           Subtype.ext he.symm
         exact hzg ▸ hz⟩
  let f (g : S) := omegaValue F ζ hζ (fromS g)
  have hf : Continuous f := by
    apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
    have he : f ∘ S.restrictPreimage q = rawProduct F ζ hζ := by
      funext x
      unfold f omegaValue
      apply rawProduct_independent F ζ hζ
      exact Classical.choose_spec (center_has_raw_lift F ζ hζ _)
    rw [he]
    exact rawProduct_continuous F ζ hζ
  let toS (z : Z F ζ hζ) : S := ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
  have ht : Continuous toS := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have he : omegaValue F ζ hζ = f ∘ toS := by
    funext z
    congr 1
  rw [he]
  exact hf.comp ht

def omegaA : Z F ζ hζ →ₜ* ℂˣ :=
  { toFun := omegaValue F ζ hζ
    map_one' := omegaValue_one F ζ hζ
    map_mul' := omegaValue_mul F ζ hζ
    continuous_toFun := omegaValue_continuous F ζ hζ }

theorem omegaA_raw_formula (z : Z F ζ hζ) (x : rawCenter F ζ hζ)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = z.val.val) :
    omegaA F ζ hζ z = rawProduct F ζ hζ x := by
  exact rawProduct_independent F ζ hζ _ x
    ((Classical.choose_spec (center_has_raw_lift F ζ hζ z)).trans hx.symm)

theorem central_root_mem (ε : rootsOfUnity 3 F) :
    ∃ z : Z F ζ hζ,
      z.val.val = KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε := by
  have hker : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
    rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
    exact ⟨ε, rfl⟩
  have hproj : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε) = 1 :=
    MonoidHom.mem_ker.mp hker
  have hE : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈ E F ζ hζ := by
    change KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
      (KPGlobalTorusFunctionData.ordinaryTorus F).comap
        (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)
    rw [Subgroup.mem_comap, hproj]
    exact Subgroup.one_mem _
  refine ⟨⟨⟨KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε, hE⟩,
    Subgroup.mem_center_iff.mpr (fun g => Subtype.ext ?_)⟩, rfl⟩
  exact Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) g.val

def centralRoot (ε : rootsOfUnity 3 F) : Z F ζ hζ :=
  Classical.choose (central_root_mem F ζ hζ ε)

theorem centralRoot_formula (ε : rootsOfUnity 3 F) :
    (centralRoot F ζ hζ ε).val.val =
      KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε :=
  Classical.choose_spec (central_root_mem F ζ hζ ε)

theorem omegaA_genuine (ε : rootsOfUnity 3 F) :
    omegaA F ζ hζ (centralRoot F ζ hζ ε) = KPGlobalTorusFunctionData.iota F ζ hζ ε := by
  let v := KPAdelicCoverRestrictedProduct.distinguishedPlace F
  let r := KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ v
    (KPLocalCover.centralInjection F ζ hζ v ε)
  have hr : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ r) =
        (centralRoot F ζ hζ ε).val.val := (centralRoot_formula F ζ hζ ε).symm
  have hm : r ∈ rawCenter F ζ hζ := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ r) ∈ (Z F ζ hζ).map (E F ζ hζ).subtype
    rw [hr]
    exact ⟨(centralRoot F ζ hζ ε).val, (centralRoot F ζ hζ ε).property, rfl⟩
  rw [omegaA_raw_formula F ζ hζ _ ⟨r, hm⟩ hr]
  unfold rawProduct
  have hf : (fun w => localValue F ζ hζ w (r w)) =
      Pi.mulSingle v (KPGlobalTorusFunctionData.iota F ζ hζ ε) := by
    funext w
    by_cases hw : w = v
    · subst w
      simpa [r, KPAdelicCoverRestrictedProduct.localToRestricted] using
        localValue_central F ζ hζ v ε
    · simp [r, KPAdelicCoverRestrictedProduct.localToRestricted, hw, localValue_one]
  rw [hf]
  rw [finprod_eq_single _ v (by intro w hw; simp [hw])]
  simp

theorem diagonalTuple_restricted (y : Ideles F) :
    ∀ᶠ v in Filter.cofinite,
      KPStandardLocalRootLifts.A F ζ hζ v (KPGlobalCubicIdelePairing.ideleEval F v y) ∈
        KPAdelicCoverRestrictedProduct.compact F ζ hζ v := by
  have hi : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∃ u : KPHilbert.LocalIntegerUnits F q,
        KPHilbert.integerUnitInclusion F q u = KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y := by
    filter_upwards [y.val.2.property, y.inv.2.property] with q hq hqi
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    have mem (a : q.adicCompletion F) (ha : a ∈ q.adicCompletionIntegers F) :
        a ∈ (ValuativeRel.valuation (q.adicCompletion F)).integer := by
      rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
      exact (Valuation.vle_one_iff
        (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))).mpr ha
    let z := KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y
    let u : KPHilbert.LocalIntegerUnits F q :=
      ⟨⟨(z : q.adicCompletion F), mem _ hq⟩,
       ⟨(z⁻¹ : (q.adicCompletion F)ˣ), mem _ hqi⟩,
       by apply Subtype.ext; exact z.val_inv,
       by apply Subtype.ext; exact z.inv_val⟩
    exact ⟨u, rfl⟩
  have hf := Filter.mem_cofinite.mp hi
  have hb := KPAdelicCoverRestrictedProduct.bad_finite F
  filter_upwards [((hf.union hb).image
    (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).compl_mem_cofinite] with v hv
  cases v with
  | inl w => exact Subgroup.mem_top _
  | inr q =>
    have hq : ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      intro h
      exact hv ⟨q, Or.inr h, rfl⟩
    have hu : ∃ u : KPHilbert.LocalIntegerUnits F q,
        KPHilbert.integerUnitInclusion F q u = KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y := by
      by_contra h
      exact hv ⟨q, Or.inl h, rfl⟩
    obtain ⟨u, hu⟩ := hu
    rw [KPAdelicCoverRestrictedProduct.compact, KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hq]
    refine ⟨KPStandardLocalRootLifts.integralA F q u, ?_⟩
    rw [← hu, KPStandardLocalRootLifts.A_eq_compact F ζ hζ q (fun h => hq (Or.inr h)) u]
    rfl

def diagonalTuple (y : Ideles F) : Raw F ζ hζ :=
  ⟨fun v => KPStandardLocalRootLifts.A F ζ hζ v
    (KPGlobalCubicIdelePairing.ideleEval F v y), diagonalTuple_restricted F ζ hζ y⟩

def diagonalLift (y : Ideles F) : KPGlobalTorusFunctionData.G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (diagonalTuple F ζ hζ y))

theorem cubeLift_mem (y : CubicCharacters.cubes (Ideles F)) :
    ∃ z : Z F ζ hζ, z.val.val = diagonalLift F ζ hζ y.val := by
  exact (KPGlobalCenterRationalCharacterExtension.cube_diagonal_product F ζ hζ y
    (diagonalTuple F ζ hζ y.val) (fun _ => rfl)).1

def cubeLift (y : CubicCharacters.cubes (Ideles F)) : Z F ζ hζ :=
  Classical.choose (cubeLift_mem F ζ hζ y)

theorem cubeLift_formula (y : CubicCharacters.cubes (Ideles F)) :
    (cubeLift F ζ hζ y).val.val = diagonalLift F ζ hζ y.val :=
  Classical.choose_spec (cubeLift_mem F ζ hζ y)

theorem omegaA_cube (y : CubicCharacters.cubes (Ideles F)) :
    omegaA F ζ hζ (cubeLift F ζ hζ y) =
      positiveComplex (sixthPower (KPGlobalTorusFunctionData.ideleAbs F y.val)) := by
  let x := diagonalTuple F ζ hζ y.val
  have hx : x ∈ rawCenter F ζ hζ := by
    change diagonalLift F ζ hζ y.val ∈ (Z F ζ hζ).map (E F ζ hζ).subtype
    rw [← cubeLift_formula F ζ hζ y]
    exact ⟨(cubeLift F ζ hζ y).val, (cubeLift F ζ hζ y).property, rfl⟩
  rw [omegaA_raw_formula F ζ hζ _ ⟨x, hx⟩ (cubeLift_formula F ζ hζ y).symm]
  exact (KPGlobalCenterRationalCharacterExtension.cube_diagonal_product F ζ hζ y x
    (fun _ => rfl)).2 hx

theorem omegaA_rational_intersection (a : Fˣ) (z : Z F ζ hζ)
    (hz : z.val = KPGlobalTorusFunctionData.s F ζ hζ a) : omegaA F ζ hζ z = 1 := by
  obtain ⟨x, hx⟩ := center_has_raw_lift F ζ hζ z
  rw [omegaA_raw_formula F ζ hζ z x hx]
  exact KPGlobalCenterRationalCharacterExtension.rational_raw_product F ζ hζ a x
    (hx.trans (congrArg Subtype.val hz))

def R : Subgroup (E F ζ hζ) :=
  (KPGlobalTorusFunctionData.s F ζ hζ).range ⊔ Z F ζ hζ

theorem R_eq_product (g : E F ζ hζ) :
    g ∈ R F ζ hζ ↔ ∃ (a : Fˣ) (z : Z F ζ hζ),
      KPGlobalTorusFunctionData.s F ζ hζ a * z.val = g := by
  rw [R, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, z, hz, h⟩
    exact ⟨a, ⟨z, hz⟩, h⟩
  · rintro ⟨a, z, h⟩
    exact ⟨_, ⟨a, rfl⟩, z.val, z.property, h⟩

theorem R_eq_principal_preimage : R F ζ hζ =
    (KPGlobalPrincipalCubicLagrangian.A F).comap
      ((QuotientGroup.mk' (CubicCharacters.cubes (Ideles F))).comp
        (KPGlobalTorusFunctionData.p F ζ hζ)) := by
  exact (KPGlobalCenterRationalCharacterExtension.rational_subgroup_geometry F ζ hζ).1

theorem R_closed : IsClosed (R F ζ hζ : Set (E F ζ hζ)) := by
  exact (KPGlobalCenterRationalCharacterExtension.rational_subgroup_geometry F ζ hζ).2.1

theorem R_maximal_abelian : KPLocalPolarization.IsMaximalAbelian (R F ζ hζ) := by
  exact (KPGlobalCenterRationalCharacterExtension.rational_subgroup_geometry F ζ hζ).2.2

def rationalCenterFactor (g : R F ζ hζ) : Z F ζ hζ :=
  Classical.choose (Classical.choose_spec ((R_eq_product F ζ hζ g.val).mp g.property))

def lambdaValue (g : R F ζ hζ) : ℂˣ :=
  omegaA F ζ hζ (rationalCenterFactor F ζ hζ g)

theorem lambdaValue_formula (g : R F ζ hζ) (a : Fˣ) (z : Z F ζ hζ)
    (h : KPGlobalTorusFunctionData.s F ζ hζ a * z.val = g.val) :
    lambdaValue F ζ hζ g = omegaA F ζ hζ z := by
  set a₀ : Fˣ := Classical.choose ((R_eq_product F ζ hζ g.val).mp g.property) with ha₀
  set z₀ : Z F ζ hζ := rationalCenterFactor F ζ hζ g with hz₀def
  have hz₀ : KPGlobalTorusFunctionData.s F ζ hζ a₀ * z₀.val = g.val := by
    rw [ha₀, hz₀def]
    exact Classical.choose_spec
      (Classical.choose_spec ((R_eq_product F ζ hζ g.val).mp g.property))
  have heq : KPGlobalTorusFunctionData.s F ζ hζ a * z.val =
      KPGlobalTorusFunctionData.s F ζ hζ a₀ * z₀.val := by rw [h, hz₀]
  have hz : z.val = KPGlobalTorusFunctionData.s F ζ hζ (a⁻¹ * a₀) * z₀.val := by
    have := congrArg (fun w => (KPGlobalTorusFunctionData.s F ζ hζ a)⁻¹ * w) heq
    simpa [map_mul, mul_assoc] using this
  have hzz : (z * z₀⁻¹).val = KPGlobalTorusFunctionData.s F ζ hζ (a⁻¹ * a₀) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hz]
    simp
  have h1 : omegaA F ζ hζ (z * z₀⁻¹) = 1 :=
    omegaA_rational_intersection F ζ hζ (a⁻¹ * a₀) (z * z₀⁻¹) hzz
  have h2 : omegaA F ζ hζ z = omegaA F ζ hζ z₀ := by
    have hsplit : z = (z * z₀⁻¹) * z₀ := by group
    rw [hsplit, map_mul, h1, one_mul]
  show omegaA F ζ hζ (rationalCenterFactor F ζ hζ g) = omegaA F ζ hζ z
  rw [← hz₀def, ← h2]

theorem lambdaValue_one : lambdaValue F ζ hζ 1 = 1 := by
  rw [lambdaValue_formula F ζ hζ 1 1 1 (by simp), map_one]

theorem lambdaValue_mul (g h : R F ζ hζ) :
    lambdaValue F ζ hζ (g * h) = lambdaValue F ζ hζ g * lambdaValue F ζ hζ h := by
  obtain ⟨a₁, z₁, hz₁⟩ := (R_eq_product F ζ hζ g.val).mp g.property
  obtain ⟨a₂, z₂, hz₂⟩ := (R_eq_product F ζ hζ h.val).mp h.property
  have hc : z₁.val * KPGlobalTorusFunctionData.s F ζ hζ a₂ =
      KPGlobalTorusFunctionData.s F ζ hζ a₂ * z₁.val :=
    (Subgroup.mem_center_iff.mp z₁.property _).symm
  have hcomm : (KPGlobalTorusFunctionData.s F ζ hζ a₁ * z₁.val) *
      (KPGlobalTorusFunctionData.s F ζ hζ a₂ * z₂.val) =
      KPGlobalTorusFunctionData.s F ζ hζ (a₁ * a₂) * (z₁ * z₂).val := by
    rw [map_mul, Subgroup.coe_mul]
    calc (KPGlobalTorusFunctionData.s F ζ hζ a₁ * z₁.val) *
          (KPGlobalTorusFunctionData.s F ζ hζ a₂ * z₂.val)
        = KPGlobalTorusFunctionData.s F ζ hζ a₁ * ((z₁.val *
            KPGlobalTorusFunctionData.s F ζ hζ a₂) * z₂.val) := by group
      _ = KPGlobalTorusFunctionData.s F ζ hζ a₁ *
            ((KPGlobalTorusFunctionData.s F ζ hζ a₂ * z₁.val) * z₂.val) := by rw [hc]
      _ = (KPGlobalTorusFunctionData.s F ζ hζ a₁ *
            KPGlobalTorusFunctionData.s F ζ hζ a₂) * (z₁.val * z₂.val) := by group
  have hgh : KPGlobalTorusFunctionData.s F ζ hζ (a₁ * a₂) * (z₁ * z₂).val =
      (g * h).val := by
    change KPGlobalTorusFunctionData.s F ζ hζ (a₁ * a₂) * (z₁.val * z₂.val) = g.val * h.val
    rw [← hz₁, ← hz₂]
    exact hcomm.symm
  rw [lambdaValue_formula F ζ hζ g a₁ z₁ hz₁,
    lambdaValue_formula F ζ hζ h a₂ z₂ hz₂,
    lambdaValue_formula F ζ hζ (g * h) (a₁ * a₂) (z₁ * z₂) hgh, map_mul]

theorem lambdaValue_continuous : Continuous (lambdaValue F ζ hζ) := by
  exact KPGlobalCenterRationalCharacterExtension.rational_extension_continuous F ζ hζ
    (omegaA F ζ hζ) (lambdaValue F ζ hζ) (lambdaValue_formula F ζ hζ)

def lambdaR : R F ζ hζ →ₜ* ℂˣ :=
  { toFun := lambdaValue F ζ hζ
    map_one' := lambdaValue_one F ζ hζ
    map_mul' := lambdaValue_mul F ζ hζ
    continuous_toFun := lambdaValue_continuous F ζ hζ }

theorem lambdaR_formula (g : R F ζ hζ) (a : Fˣ) (z : Z F ζ hζ)
    (h : KPGlobalTorusFunctionData.s F ζ hζ a * z.val = g.val) :
    lambdaR F ζ hζ g = omegaA F ζ hζ z := by
  exact lambdaValue_formula F ζ hζ g a z h

theorem lambdaR_rational (a : Fˣ) (g : R F ζ hζ)
    (hg : g.val = KPGlobalTorusFunctionData.s F ζ hζ a) : lambdaR F ζ hζ g = 1 := by
  rw [lambdaR_formula F ζ hζ g a 1 (by simpa using hg.symm), map_one]

theorem lambdaR_genuine (ε : rootsOfUnity 3 F) (g : R F ζ hζ)
    (hg : g.val = (centralRoot F ζ hζ ε).val) :
    lambdaR F ζ hζ g = KPGlobalTorusFunctionData.iota F ζ hζ ε := by
  rw [lambdaR_formula F ζ hζ g 1 (centralRoot F ζ hζ ε) (by simpa using hg.symm)]
  exact omegaA_genuine F ζ hζ ε

def nu : E F ζ hζ →* (ℝ≥0)ˣ :=
  sixthPower.comp (KPGlobalTorusFunctionData.delta F ζ hζ)

theorem nu_formula (g : E F ζ hζ) :
    ((nu F ζ hζ g : ℝ≥0) : ℝ) =
      (((KPGlobalTorusFunctionData.ideleAbs F (KPGlobalTorusFunctionData.p F ζ hζ g)
        : ℝ≥0) : ℝ)) ^ (1 / 6 : ℝ) := by
  exact NNReal.coe_rpow _ _

theorem nu_positive (g : E F ζ hζ) : 0 < ((nu F ζ hζ g : ℝ≥0) : ℝ) := by
  exact_mod_cast pos_iff_ne_zero.mpr (Units.ne_zero (nu F ζ hζ g))

theorem nu_continuous : Continuous (nu F ζ hζ) := by
  have h6 : Continuous sixthPower := by
    exact (NNReal.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 6)).units_map _
  exact h6.comp ((ideleAbs_continuous F).comp (p_continuous F ζ hζ))

theorem nu_centralRoot (ε : rootsOfUnity 3 F) :
    nu F ζ hζ (centralRoot F ζ hζ ε).val = 1 := by
  have hker : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
    rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
    exact ⟨ε, rfl⟩
  have hp : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (centralRoot F ζ hζ ε).val.val = 1 := by
    rw [centralRoot_formula]
    exact MonoidHom.mem_ker.mp hker
  have hp' : KPGlobalTorusFunctionData.p F ζ hζ (centralRoot F ζ hζ ε).val = 1 := by
    unfold KPGlobalTorusFunctionData.p
    have ht : ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).restrict
        (fun t ht => ht)) (centralRoot F ζ hζ ε).val =
          (1 : KPGlobalTorusFunctionData.ordinaryTorus F) := Subtype.ext hp
    change KPGlobalTorusFunctionData.torusRatio F _ = 1
    rw [ht, map_one]
  change sixthPower (KPGlobalTorusFunctionData.ideleAbs F
    (KPGlobalTorusFunctionData.p F ζ hζ (centralRoot F ζ hζ ε).val)) = 1
  rw [hp', map_one, map_one]

 theorem p_rational (a : Fˣ) : KPGlobalTorusFunctionData.p F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a) = IdeleGroup.unitEmbedding (𝓞 F) F a := by
  let A := KPAdelicCoverRestrictedProduct.rationalBase F (KubotaRankTwo.d F a 1)
  have hp : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a).val = QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A := by
    change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.projection F ζ hζ (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ _)) = _
    rw [KPAdelicCoverRestrictedProduct.projection_rationalSection]
    rfl
  have h10 : A 1 0 = 0 := by simp [A, KPAdelicCoverRestrictedProduct.rationalBase]
  have h01 : A 0 1 = 0 := by simp [A, KPAdelicCoverRestrictedProduct.rationalBase]
  have h := KPGlobalTorusFunctionData.ratio_formula F
    ⟨_, (KPGlobalTorusFunctionData.s F ζ hζ a).property⟩ A hp.symm h10 h01
  apply Units.ext
  change (KPGlobalTorusFunctionData.torusRatio F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a).val,
      (KPGlobalTorusFunctionData.s F ζ hζ a).property⟩ : KPGlobalTorusFunctionData.Adeles F) = _
  rw [h]
  have he1 : (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit = IdeleGroup.unitEmbedding (𝓞 F) F a := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    simp [A, KPAdelicCoverRestrictedProduct.rationalBase, NumberField.IdeleGroup.unitEmbedding]
  have he2 : (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    simp [A, KPAdelicCoverRestrictedProduct.rationalBase]
  simp [he1, he2]
private theorem nu_rational (a : Fˣ) : nu F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a) = 1 := by
  have he : (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm
      (IdeleGroup.unitEmbedding (𝓞 F) F a) = IdeleGroup.principalIdele F a := by
    apply (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact (IdeleGroup.equivAdeleRingUnits_principalIdele F a).symm
  change sixthPower ((IdeleGroup.absoluteNorm
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm
      (KPGlobalTorusFunctionData.p F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a))))⁻¹) = 1
  rw [p_rational, he, IdeleGroup.absoluteNorm_principalIdele, inv_one, map_one]

theorem omegaA_norm (z : Z F ζ hζ) :
    ‖(omegaA F ζ hζ z : ℂ)‖ = ((nu F ζ hζ z.val : ℝ≥0) : ℝ) := by
  obtain ⟨x, hx⟩ := center_has_raw_lift F ζ hζ z
  rw [omegaA_raw_formula F ζ hζ z x hx]
  exact KPGlobalCenterRationalCharacterExtension.raw_product_modulus F ζ hζ x z hx

theorem lambdaR_norm (g : R F ζ hζ) :
    ‖(lambdaR F ζ hζ g : ℂ)‖ = ((nu F ζ hζ g.val : ℝ≥0) : ℝ) := by
  obtain ⟨a, z, hz⟩ := (R_eq_product F ζ hζ g.val).mp g.property
  rw [lambdaR_formula F ζ hζ g a z hz, omegaA_norm F ζ hζ z, ← hz,
    map_mul, nu_rational F ζ hζ a, one_mul]

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacter

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ComplexPolarizationCharacters
section







section

open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ProductPolarizationCharacterDescent
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem scalar_d (v : KPHilbert.Place F) (z y : (KPHilbert.Completion F v)ˣ) :
    KPScalarSplitCentral.scalarMatrix F v z * KubotaRankTwo.d _ y 1 =
      KubotaRankTwo.d _ (z * y) z := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPScalarSplitCentral.scalarMatrix, Matrix.mul_apply, Matrix.scalar]

private theorem scalar_diag_sigma (v : KPHilbert.Place F)
    (z y : (KPHilbert.Completion F v)ˣ)
    (hy : KPGlobalCubicIdelePairing.localClass F v y = 1) :
    KPLocalCover.sigmaTwo F ζ hζ v (KPScalarSplitCentral.scalarMatrix F v z)
      (KubotaRankTwo.d _ y 1) = 1 := by
  have hcube : y ∈ CubicCharacters.cubes (KPHilbert.Completion F v)ˣ :=
    (QuotientGroup.eq_one_iff y).mp hy
  obtain ⟨t, rfl⟩ := hcube
  have hB := (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1
  have hOne := KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1
  have hx : KubotaRankTwo.X (KPHilbert.Completion F v)
      (KPScalarSplitCentral.scalarMatrix F v z) = z := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix, Matrix.scalar]
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, scalar_d,
    hx, KubotaRankTwo.det, hB, hOne, KPScalarSplitCentral.scalarMatrix]

private theorem localValue_scalar_diag (v : KPHilbert.Place F)
    (e : rootsOfUnity 3 F) (z y : (KPHilbert.Completion F v)ˣ)
    (hy : KPGlobalCubicIdelePairing.localClass F v y = 1) :
    KPGlobalCenterRationalCharacter.localValue F ζ hζ v
      (KPScalarSplitCentral.scalarHom F ζ hζ v z *
        (KPLocalCover.centralInjection F ζ hζ v e * KPStandardLocalRootLifts.A F ζ hζ v y)) =
      KPGlobalTorusFunctionData.iota F ζ hζ e *
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.sixthPower (Units.mk0
            (KPGlobalCenterRationalCharacter.localAbs F v y)
            (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F v y)))) := by
  have hg : (KPScalarSplitCentral.scalarHom F ζ hζ v z *
      (KPLocalCover.centralInjection F ζ hζ v e * KPStandardLocalRootLifts.A F ζ hζ v y)).g =
      KubotaRankTwo.d _ (z * y) z := by
    simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
      KPStandardLocalRootLifts.A, scalar_d]
  have he : (KPScalarSplitCentral.scalarHom F ζ hζ v z *
      (KPLocalCover.centralInjection F ζ hζ v e * KPStandardLocalRootLifts.A F ζ hζ v y)).epsilon = e := by
    simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
      KPStandardLocalRootLifts.A, scalar_diag_sigma F ζ hζ v z y hy]
  have h1 : IsUnit ((KubotaRankTwo.d (KPHilbert.Completion F v) (z * y) z :
      Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0) := by
    rw [KubotaRankTwo.coe_d]; exact Units.isUnit (z * y)
  have h2 : IsUnit ((KubotaRankTwo.d (KPHilbert.Completion F v) (z * y) z :
      Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) := by
    rw [KubotaRankTwo.coe_d]; exact Units.isUnit z
  unfold KPGlobalCenterRationalCharacter.localValue
  simp only [hg, he]
  rw [dif_pos ⟨h1, h2⟩]
  have hunit : h1.unit * h2.unit⁻¹ = y := by
    ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec, IsUnit.unit_spec,
      KubotaRankTwo.coe_d]
    change ((z * y : (KPHilbert.Completion F v)ˣ) : KPHilbert.Completion F v) *
      (z : KPHilbert.Completion F v)⁻¹ = (y : KPHilbert.Completion F v)
    simp only [Units.val_mul]
    field_simp
  congr 1
  congr 1
  congr 1
  apply Units.ext
  show KPGlobalCenterRationalCharacter.localAbs F v (h1.unit * h2.unit⁻¹) =
    KPGlobalCenterRationalCharacter.localAbs F v y
  rw [hunit]

theorem raw_value_on_cube_normal_word (v : KPHilbert.Place F)
    (e : rootsOfUnity 3 F) (y : (KPHilbert.Completion F v)ˣ)
    (hy : KPGlobalCubicIdelePairing.localClass F v y = 1)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hg : KPPGLLocalCover.coverQuotient F ζ hζ v g =
      KPPGLLocalCover.centralInjection F ζ hζ v e * KPPGLLocalCover.A F ζ hζ v y) :
    KPGlobalCenterRationalCharacter.localValue F ζ hζ v g =
      KPGlobalTorusFunctionData.iota F ζ hζ e *
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.sixthPower (Units.mk0
            (KPGlobalCenterRationalCharacter.localAbs F v y)
            (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F v y)))) := by
  have hq : KPPGLLocalCover.coverQuotient F ζ hζ v g =
      KPPGLLocalCover.coverQuotient F ζ hζ v
        (KPLocalCover.centralInjection F ζ hζ v e * KPStandardLocalRootLifts.A F ζ hζ v y) := by
    simpa [map_mul, KPPGLLocalCover.centralInjection, KPPGLLocalCover.A] using hg
  have hm : g / (KPLocalCover.centralInjection F ζ hζ v e *
      KPStandardLocalRootLifts.A F ζ hζ v y) ∈ KPPGLLocalCover.splitScalarSubgroup F ζ hζ v :=
    QuotientGroup.eq_iff_div_mem.mp hq
  obtain ⟨z, hz⟩ := hm
  have hrep : g = KPScalarSplitCentral.scalarHom F ζ hζ v z *
      (KPLocalCover.centralInjection F ζ hζ v e * KPStandardLocalRootLifts.A F ζ hζ v y) := by
    rw [hz]
    simp only [div_mul_cancel]
  rw [hrep]
  exact localValue_scalar_diag F ζ hζ v e z y hy

end
end DedekindZetaZeroFree.ProductPolarizationCharacterDescent

end

section

open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarizationCharacterDescent
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (w : InfinitePlace F)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable (S : Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inl w)))
variable (hS : ∀ z : S, ∃ y : (KPHilbert.Completion F (Sum.inl w))ˣ, KPPGLLocalCover.baseQuotient F (Sum.inl w) (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) y 1) = KPPGLLocalCover.projection F ζ hζ (Sum.inl w) z.val)
include hS in
 theorem raw_diag (g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)))) : ∃ a b : (KPHilbert.Completion F (Sum.inl w))ˣ, g.val.g = KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) a b := by
  obtain ⟨y, hy⟩ := hS ⟨_, g.property⟩
  change KPPGLLocalCover.baseQuotient F (Sum.inl w) (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) y 1) = KPPGLLocalCover.baseQuotient F (Sum.inl w) g.val.g at hy
  simp only [KPPGLLocalCover.baseQuotient] at hy
  rw [QuotientGroup.mk'_eq_mk'] at hy
  obtain ⟨z, ⟨b, rfl⟩, hz⟩ := hy
  refine ⟨y * b, b, hz.symm.trans ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [KPScalarSplitCentral.scalarMatrix, Matrix.mul_apply, Matrix.scalar]
include hS in
 theorem raw_nonzero (g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)))) : g.val.g 0 0 ≠ 0 ∧ g.val.g 1 1 ≠ 0 := by
  obtain ⟨a,b,h⟩ := raw_diag F ζ hζ w S hS g
  rw [h, KubotaRankTwo.coe_d]
  exact ⟨a.ne_zero, b.ne_zero⟩
 def ratio (g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)))) : (KPHilbert.Completion F (Sum.inl w))ˣ :=
  Units.mk0 (g.val.g 0 0 / g.val.g 1 1) (div_ne_zero (raw_nonzero F ζ hζ w S hS g).1 (raw_nonzero F ζ hζ w S hS g).2)
 theorem ratio_diag (g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)))) (a b : (KPHilbert.Completion F (Sum.inl w))ˣ) (h : g.val.g = KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) a b) : ratio F ζ hζ w S hS g = a / b := by
  apply Units.ext
  simp [ratio,h]
 def ratioHom : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) →* (KPHilbert.Completion F (Sum.inl w))ˣ where
  toFun := ratio F ζ hζ w S hS
  map_one' := by apply Units.ext; simp [ratio]
  map_mul' x y := by
    obtain ⟨a,b,hx⟩ := raw_diag F ζ hζ w S hS x
    obtain ⟨c,d,hy⟩ := raw_diag F ζ hζ w S hS y
    have hxy : (x*y).val.g = KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) (a*c) (b*d) := by
      change x.val.g * y.val.g = _
      rw [hx,hy]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [ratio_diag F ζ hζ w S hS x a b hx, ratio_diag F ζ hζ w S hS y c d hy, ratio_diag F ζ hζ w S hS (x*y) (a*c) (b*d) hxy]
    exact mul_div_mul_comm a c b d
private theorem ratio_cont : Continuous (ratioHom F ζ hζ w S hS) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  have hc : Continuous (fun g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) => g.val.g) := by
    have ht : Continuous (KPLocalChartTopology.complexCoordinates F ζ hζ w) := continuous_induced_dom
    exact (continuous_fst.comp ht).comp continuous_subtype_val
  have hm : Continuous (fun g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) => (g.val.g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w)))) := Units.continuous_val.comp hc
  have h00 : Continuous (fun g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) => g.val.g 0 0) := (continuous_apply _).comp ((continuous_apply _).comp hm)
  have h11 : Continuous (fun g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) => g.val.g 1 1) := (continuous_apply _).comp ((continuous_apply _).comp hm)
  apply Units.continuous_iff.mpr
  constructor
  · exact h00.div h11 (fun g => (raw_nonzero F ζ hζ w S hS g).2)
  · change Continuous (fun g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) => (g.val.g 0 0 / g.val.g 1 1)⁻¹)
    exact (h00.div h11 (fun g => (raw_nonzero F ζ hζ w S hS g).2)).inv₀ (fun g => div_ne_zero (raw_nonzero F ζ hζ w S hS g).1 (raw_nonzero F ζ hζ w S hS g).2)
 def normHom : (KPHilbert.Completion F (Sum.inl w))ˣ →* (ℝ≥0)ˣ :=
  (powMonoidHom 2).comp (Units.map nnnormHom.toMonoidHom)
private theorem normHom_formula (y : (KPHilbert.Completion F (Sum.inl w))ˣ) :
    normHom F w y = Units.mk0 (KPGlobalCenterRationalCharacter.localAbs F (Sum.inl w) y) (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inl w) y)) := by
  apply Units.ext
  rfl
 def sheetHom : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) →* rootsOfUnity 3 F where
  toFun g := g.epsilon
  map_one' := rfl
  map_mul' g h := by
    change g.epsilon * h.epsilon * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) g.g h.g = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
 def rawChar : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) →* ℂˣ :=
  ((KPGlobalTorusFunctionData.iota F ζ hζ).comp ((sheetHom F ζ hζ w).comp (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))).subtype)) *
  (KPGlobalCenterRationalCharacter.positiveComplex.comp (KPGlobalCenterRationalCharacter.sixthPower.comp ((normHom F w).comp (ratioHom F ζ hζ w S hS))))
private theorem rawChar_cont : Continuous (rawChar F ζ hζ w S hS) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have hc : Continuous (KPLocalChartTopology.complexCoordinates F ζ hζ w) := continuous_induced_dom
  have hs : Continuous (sheetHom F ζ hζ w) := continuous_snd.comp hc
  have hi : Continuous (KPGlobalTorusFunctionData.iota F ζ hζ) := continuous_of_discreteTopology
  have hn : Continuous (normHom F w) := by
    exact (continuous_pow 2).comp (Continuous.units_map _ continuous_nnnorm)
  have h6 : Continuous KPGlobalCenterRationalCharacter.sixthPower :=
    Continuous.units_map _ (NNReal.continuous_rpow_const (by positivity))
  have hp : Continuous KPGlobalCenterRationalCharacter.positiveComplex :=
    Continuous.units_map _ (Complex.continuous_ofReal.comp NNReal.continuous_coe)
  exact (hi.comp (hs.comp continuous_subtype_val)).mul (hp.comp (h6.comp (hn.comp (ratio_cont F ζ hζ w S hS))))
 def toS : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) →* S :=
  (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)).subgroupComap S
private theorem toS_surj : Function.Surjective (toS F ζ hζ w S) := by
  intro z
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inl w)) z.val
  refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
  change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) g ∈ S
  rw [show KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) g = z.val from hg]
  exact z.property
private theorem toS_open : IsOpenQuotientMap (toS F ζ hζ w S) := by
  letI : IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) := (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
  have hc : Continuous (toS F ζ hζ w S) :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have ho : IsOpenMap (toS F ζ hζ w S) :=
    (@QuotientGroup.isOpenMap_coe _ _ _ _ (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inl w))).restrictPreimage (S : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inl w)))
  exact ⟨toS_surj F ζ hζ w S, hc, ho⟩
private theorem toS_ker : (toS F ζ hζ w S).ker ≤ (rawChar F ζ hζ w S hS).ker := by
  intro g hg
  have hg1 : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) g.val = 1 := congrArg Subtype.val hg
  obtain ⟨a,ha⟩ := (QuotientGroup.eq_one_iff g.val).mp hg1
  have hm : g.val.g = KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) a a := by
    rw [← ha]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift, KPScalarSplitCentral.scalarMatrix, KPLocalCover.sectionMap, Matrix.scalar]
  have hr : ratioHom F ζ hζ w S hS g = 1 := by
    change ratio F ζ hζ w S hS g = 1
    rw [ratio_diag F ζ hζ w S hS g a a hm, div_self']
  have he : (sheetHom F ζ hζ w) g.val = 1 := by
    rw [← ha]
    rfl
  change rawChar F ζ hζ w S hS g = 1
  simp [rawChar, hr, he]

theorem complex_diagonal_subgroup_character (w : InfinitePlace F)
    (S : Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inl w)))
    (hS : ∀ z : S, ∃ y : (KPHilbert.Completion F (Sum.inl w))ˣ,
      KPPGLLocalCover.baseQuotient F (Sum.inl w)
        (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) y 1) =
          KPPGLLocalCover.projection F ζ hζ (Sum.inl w) z.val) :
    ∃ ω : S →ₜ* ℂˣ, ∀ (z : S) (e : rootsOfUnity 3 F)
      (y : (KPHilbert.Completion F (Sum.inl w))ˣ),
      z.val = KPPGLLocalCover.centralInjection F ζ hζ (Sum.inl w) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inl w) y →
      ω z = KPGlobalTorusFunctionData.iota F ζ hζ e *
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.sixthPower (Units.mk0
            (KPGlobalCenterRationalCharacter.localAbs F (Sum.inl w) y)
            (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inl w) y)))) := by
  let f := toS F ζ hζ w S
  have hf := toS_surj F ζ hζ w S
  let c := rawChar F ζ hζ w S hS
  have hk : f.ker ≤ c.ker := toS_ker F ζ hζ w S hS
  let ω : S →* ℂˣ := f.liftOfSurjective hf ⟨c, hk⟩
  have hw (g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)))) : ω (f g) = c g := by
    exact MonoidHom.liftOfRightInverse_comp_apply f (Function.surjInv hf) (Function.rightInverse_surjInv hf) ⟨c, hk⟩ g
  have hc : Continuous ω := by
    apply (toS_open F ζ hζ w S).continuous_comp_iff.mp
    have heq : ω ∘ f = c := funext hw
    rw [heq]
    exact rawChar_cont F ζ hζ w S hS
  refine ⟨{ ω with continuous_toFun := hc }, ?_⟩
  intro z e y hz
  let g : (S.comap (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w))) :=
    ⟨KPLocalCover.centralInjection F ζ hζ (Sum.inl w) e * KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) y, by
      change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) (_ * _) ∈ S
      rw [map_mul]
      change KPPGLLocalCover.centralInjection F ζ hζ (Sum.inl w) e * KPPGLLocalCover.A F ζ hζ (Sum.inl w) y ∈ S
      rw [← hz]
      exact z.property⟩
  have hgz : f g = z := by
    apply Subtype.ext
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) (_ * _) = z.val
    rw [map_mul]
    exact hz.symm
  change ω z = _
  rw [← hgz, hw]
  have hm : g.val.g = KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) y 1 := by
    simp [g, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
  have hr : ratioHom F ζ hζ w S hS g = y := by
    change ratio F ζ hζ w S hS g = y
    rw [ratio_diag F ζ hζ w S hS g y 1 hm, div_one]
  have he : sheetHom F ζ hζ w g.val = e := by
    change g.val.epsilon = e
    simp [g, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
  change KPGlobalTorusFunctionData.iota F ζ hζ (sheetHom F ζ hζ w g.val) *
    KPGlobalCenterRationalCharacter.positiveComplex (KPGlobalCenterRationalCharacter.sixthPower (normHom F w (ratioHom F ζ hζ w S hS g))) = _
  rw [he, hr, normHom_formula]

end
end DedekindZetaZeroFree.ProductPolarizationCharacterDescent

end

section

open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarization
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
abbrev D := KPGlobalCubicIdelePairing.D F
abbrev E := KPGlobalCenterRationalCharacter.E F ζ hζ
abbrev LocalD := KPGlobalCubicIdelePairing.LocalD F

attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

def localCoverTopology (v : KPHilbert.Place F) :
    TopologicalSpace (KPPGLLocalCover.CubicPGL2 F ζ hζ v) := inferInstance

attribute [local instance] localCoverTopology

def diagonalHom (v : KPHilbert.Place F) :
    (KPHilbert.Completion F v)ˣ →* KPLocalCover.LocalGL2 F v where
  toFun y := KubotaRankTwo.d (KPHilbert.Completion F v) y 1
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

def localOrdinaryTorus (v : KPHilbert.Place F) :
    Subgroup (KPPGLLocalCover.LocalPGL2 F v) :=
  ((KPPGLLocalCover.baseQuotient F v).comp (diagonalHom F v)).range

def localTorus (v : KPHilbert.Place F) :
    Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ v) :=
  (localOrdinaryTorus F v).comap (KPPGLLocalCover.projection F ζ hζ v)

abbrev LocalE (v : KPHilbert.Place F) := localTorus F ζ hζ v

def localRatioValue (v : KPHilbert.Place F) (g : LocalE F ζ hζ v) :
    (KPHilbert.Completion F v)ˣ := Classical.choose g.property

theorem baseQuotient_diagonalHom_injective (v : KPHilbert.Place F) :
    Function.Injective fun y : (KPHilbert.Completion F v)ˣ =>
      KPPGLLocalCover.baseQuotient F v (diagonalHom F v y) := by
  intro y y' h
  simp only [KPPGLLocalCover.baseQuotient] at h
  rw [QuotientGroup.mk'_eq_mk'] at h
  obtain ⟨z, hzN, hz⟩ := h
  obtain ⟨w, hw⟩ := hzN
  have key : diagonalHom F v y * KPScalarSplitCentral.scalarMatrix F v w = diagonalHom F v y' := by
    rw [hw]; exact hz
  have h11 := congrArg (fun g : KPLocalCover.LocalGL2 F v =>
    (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) key
  have h00 := congrArg (fun g : KPLocalCover.LocalGL2 F v =>
    (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0) key
  rw [Matrix.GeneralLinearGroup.coe_mul,
      show diagonalHom F v y = KubotaRankTwo.d (KPHilbert.Completion F v) y 1 from rfl,
      show diagonalHom F v y' = KubotaRankTwo.d (KPHilbert.Completion F v) y' 1 from rfl,
      KubotaRankTwo.coe_d, Matrix.GeneralLinearGroup.coe_scalar] at h11 h00
  simp [Matrix.scalar, Matrix.mul_apply, Fin.sum_univ_two] at h11 h00
  have hw1 : w = 1 := by
    apply Units.ext
    simpa using h11
  subst hw1
  exact Units.ext (by simpa using h00)

theorem localRatioValue_spec (v : KPHilbert.Place F) (g : LocalE F ζ hζ v) :
    KPPGLLocalCover.baseQuotient F v (diagonalHom F v (localRatioValue F ζ hζ v g)) =
      KPPGLLocalCover.projection F ζ hζ v g :=
  Classical.choose_spec g.property

theorem localRatioValue_eq (v : KPHilbert.Place F) {g : LocalE F ζ hζ v}
    {y : (KPHilbert.Completion F v)ˣ}
    (hy : KPPGLLocalCover.baseQuotient F v (diagonalHom F v y) =
      KPPGLLocalCover.projection F ζ hζ v g) :
    y = localRatioValue F ζ hζ v g :=
  (baseQuotient_diagonalHom_injective F v
    ((localRatioValue_spec F ζ hζ v g).trans hy.symm).symm)

theorem localRatioValue_one (v : KPHilbert.Place F) :
    localRatioValue F ζ hζ v 1 = 1 := by
  symm
  apply localRatioValue_eq F ζ hζ v
  simp

theorem localRatioValue_mul (v : KPHilbert.Place F) (g h : LocalE F ζ hζ v) :
    localRatioValue F ζ hζ v (g * h) =
      localRatioValue F ζ hζ v g * localRatioValue F ζ hζ v h := by
  symm
  apply localRatioValue_eq F ζ hζ v (g := g * h)
  have hgh : KPPGLLocalCover.projection F ζ hζ v (↑(g * h) : KPPGLLocalCover.CubicPGL2 F ζ hζ v) =
      KPPGLLocalCover.projection F ζ hζ v ↑g * KPPGLLocalCover.projection F ζ hζ v ↑h := by
    rw [show (↑(g * h) : KPPGLLocalCover.CubicPGL2 F ζ hζ v) = ↑g * ↑h from rfl, map_mul]
  rw [hgh, ← localRatioValue_spec F ζ hζ v g, ← localRatioValue_spec F ζ hζ v h]
  rw [map_mul, map_mul]

def localRatio (v : KPHilbert.Place F) :
    LocalE F ζ hζ v →* (KPHilbert.Completion F v)ˣ where
  toFun := localRatioValue F ζ hζ v
  map_one' := localRatioValue_one F ζ hζ v
  map_mul' := localRatioValue_mul F ζ hζ v

def localProjection (v : KPHilbert.Place F) : LocalE F ζ hζ v →* LocalD F v :=
  (KPGlobalCubicIdelePairing.localClass F v).comp (localRatio F ζ hζ v)

def localCenter (v : KPHilbert.Place F) : Subgroup (LocalE F ζ hζ v) :=
  (localProjection F ζ hζ v).ker

 theorem normalizedLocalAbs_norm (q : HeightOneSpectrum (𝓞 F))
    (y : (q.adicCompletion F)ˣ) :
    KPLocalPrincipalSeries.localAbs (q.adicCompletion F) y = ‖(y : q.adicCompletion F)‖ := by
  open MeasureTheory ValuativeRel in
  let K := q.adicCompletion F
  let μ : Measure K := Measure.addHaar
  letI : (Valued.v (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  have h := (IntrinsicHaarScaling.map_mul K μ (y : K) y.ne_zero).symm.trans
    (CompletionHaarModule.map_mul F q μ y)
  have ha : IntrinsicHaarScaling.abs K (y : K) = KPLocalPrincipalSeries.localAbs K y := by
    simp only [IntrinsicHaarScaling.abs, if_neg y.ne_zero, IntrinsicHaarScaling.residueCard,
      KPLocalPrincipalSeries.localAbs, KPLocalPrincipalSeries.residueCardinality, Real.rpow_intCast]
  have hp := KPLocalPrincipalSeries.localAbs_pos K y
  rw [ha, ← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr y.ne_zero)] at h
  have hh := congrArg (fun ν : Measure K => ν ((valuation K).integer : Set K)) h
  simp only [Measure.smul_apply, smul_eq_mul] at hh
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have h0 : μ ((valuation K).integer : Set K) ≠ 0 := by
    have he : ((valuation K).integer : Set K) =
        ((Valued.v (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).integer : Set K) := by
      ext x
      change valuation K x ≤ 1 ↔ Valued.v x ≤ 1
      exact (Valuation.vle_one_iff (valuation K)).symm.trans (Valuation.vle_one_iff Valued.v)
    rw [he]
    exact (Valued.isOpen_integer K).measure_ne_zero μ ⟨0, by simp⟩
  have ht : μ ((valuation K).integer : Set K) ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
  have hi := (ENNReal.mul_right_inj h0 ht).mp (by simpa only [mul_comm] using hh)
  have hi' := congrArg ENNReal.toReal hi
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _))] at hi'
  exact inv_injective hi'

theorem fullnorm_bridgefinite (q : HeightOneSpectrum (𝓞 F))
    (y : (q.adicCompletion F)ˣ) :
    KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.sixthPower (Units.mk0
        (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y)
        (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q) y)))) =
      ActualFiniteTorus.normUnit F q y := by
  apply Units.ext
  simp only [ActualFiniteTorus.normUnit, Units.val_mk0, KPLocalPrincipalSeries.normPower]
  rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num,
    KPLocalPrincipalSeriesNormWeights.exp_mul_log_real
      (KPLocalPrincipalSeries.localAbs_pos _ _) _, normalizedLocalAbs_norm F q y]
  simp [KPGlobalCenterRationalCharacter.positiveComplex,
    KPGlobalCenterRationalCharacter.sixthPower, KPGlobalCenterRationalCharacter.localAbs,
    NNReal.coe_rpow]
 lemma finiteH_eq (q : HeightOneSpectrum (𝓞 F)) :
    localTorus F ζ hζ (Sum.inr q) = ActualFiniteTorus.H F ζ hζ q := by
  letI : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
    KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  apply le_antisymm
  · intro g hg
    obtain ⟨y, hy⟩ := hg
    change KPLocalSmoothRepresentation.projection F ζ hζ q g ∈ KPRankOneInduction.diagonalTorus F q
    refine ⟨diagonalHom F (Sum.inr q) y, ?_, ?_, ?_⟩
    · exact congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q) hy
    · simp [diagonalHom, KubotaRankTwo.d]
    · simp [diagonalHom, KubotaRankTwo.d]
  · intro g hg
    let h : ActualFiniteTorus.H F ζ hζ q := ⟨g,hg⟩
    have hn := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 h
    change KPPGLLocalCover.projection F ζ hζ (Sum.inr q) g ∈ localOrdinaryTorus F (Sum.inr q)
    rw [show g = ActualFiniteTorus.normalWord F ζ hζ q _ _ from hn]
    refine ⟨ActualFiniteTorus.coordinate F ζ hζ q h, ?_⟩
    simp only [ActualFiniteTorus.normalWord, map_mul]
    have hp : KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (ActualFiniteTorus.sheet F ζ hζ q h)) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]
      exact ⟨_, rfl⟩
    rw [hp, one_mul]
    rfl

 def finiteEquiv (q : HeightOneSpectrum (𝓞 F)) :
    LocalE F ζ hζ (Sum.inr q) ≃* ActualFiniteTorus.H F ζ hζ q :=
  MulEquiv.subgroupCongr (finiteH_eq F ζ hζ q)
private lemma finite_coordinate (q : HeightOneSpectrum (𝓞 F)) (g : LocalE F ζ hζ (Sum.inr q)) :
    ActualFiniteTorus.coordinate F ζ hζ q (finiteEquiv F ζ hζ q g) = localRatio F ζ hζ (Sum.inr q) g := by
  apply Units.ext
  change (KPRankOneInduction.borelRatio F q _ : ActualFiniteTorus.K F q) = _
  rw [KPRankOneInduction.borelRatio_eq _ _ _ (diagonalHom F (Sum.inr q) (localRatio F ζ hζ (Sum.inr q) g))]
  · simp [diagonalHom, KubotaRankTwo.d]
  · exact congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q) (localRatioValue_spec F ζ hζ (Sum.inr q) g)
  · simp [diagonalHom, KubotaRankTwo.d]
 lemma finite_center_eq (q : HeightOneSpectrum (𝓞 F)) :
    localCenter F ζ hζ (Sum.inr q) = Subgroup.center (LocalE F ζ hζ (Sum.inr q)) := by
  ext x
  have hker := (ActualFiniteTorus.actual_center_cube_normal_form F ζ hζ q).1
  have hcoord := finite_coordinate F ζ hζ q x
  change localProjection F ζ hζ (Sum.inr q) x = 1 ↔ x ∈ Subgroup.center _
  have hp : localProjection F ζ hζ (Sum.inr q) x = ActualFiniteTorus.π F ζ hζ q (finiteEquiv F ζ hζ q x) := by
    change KPGlobalCubicIdelePairing.localClass F (Sum.inr q) (localRatio F ζ hζ (Sum.inr q) x) = QuotientGroup.mk' _ (ActualFiniteTorus.coordinate F ζ hζ q (finiteEquiv F ζ hζ q x))
    rw [hcoord]; rfl
  rw [hp]
  change (finiteEquiv F ζ hζ q x) ∈ (ActualFiniteTorus.π F ζ hζ q).ker ↔ _
  rw [hker, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h y
    exact (finiteEquiv F ζ hζ q).injective (by simpa using h (finiteEquiv F ζ hζ q y))
  · intro h y
    obtain ⟨y,rfl⟩ := (finiteEquiv F ζ hζ q).surjective y
    simpa using congrArg (finiteEquiv F ζ hζ q) (h y)
 def finiteCenterMap (q : HeightOneSpectrum (𝓞 F)) :
    localCenter F ζ hζ (Sum.inr q) →ₜ* ActualFiniteTorus.C F ζ hζ q where
  toFun z := ⟨finiteEquiv F ζ hζ q z.val, by
    have hh : z.val ∈ Subgroup.center (LocalE F ζ hζ (Sum.inr q)) := by rw [← finite_center_eq]; exact z.property
    rw [Subgroup.mem_center_iff] at hh ⊢
    intro y
    obtain ⟨y,rfl⟩ := (finiteEquiv F ζ hζ q).surjective y
    simpa using congrArg (finiteEquiv F ζ hζ q) (hh y)⟩
  map_one' := by ext; rfl
  map_mul' x y := by ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

 def finiteOmega (q : HeightOneSpectrum (𝓞 F)) :
    localCenter F ζ hζ (Sum.inr q) →ₜ* ℂˣ :=
  (ActualFiniteTorus.prescribedCenterCharacter F ζ hζ q).comp (finiteCenterMap F ζ hζ q)

private lemma finiteOmega_normal_formula (q : HeightOneSpectrum (𝓞 F))
    (z : localCenter F ζ hζ (Sum.inr q)) (e : rootsOfUnity 3 F)
    (y : (q.adicCompletion F)ˣ)
    (hz : z.val.val = ActualFiniteTorus.normalWord F ζ hζ q e y) :
    finiteOmega F ζ hζ q z = KPGlobalTorusFunctionData.iota F ζ hζ e *
      KPGlobalCenterRationalCharacter.positiveComplex
        (KPGlobalCenterRationalCharacter.sixthPower (Units.mk0
          (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y)
          (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q) y)))) := by
  have hs := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2
    e y (finiteEquiv F ζ hζ q z.val) hz
  change ActualFiniteTorus.ordinaryIota F ζ hζ
    (ActualFiniteTorus.sheet F ζ hζ q (finiteEquiv F ζ hζ q z.val)) *
    ActualFiniteTorus.normUnit F q
      (ActualFiniteTorus.coordinate F ζ hζ q (finiteEquiv F ζ hζ q z.val)) = _
  rw [hs.1, hs.2, ← fullnorm_bridgefinite]
  rfl

private lemma local_normal_exists (v : KPHilbert.Place F) (g : LocalE F ζ hζ v) :
    ∃ e, g.val = KPPGLLocalCover.centralInjection F ζ hζ v e *
      KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v g) := by
  letI : (KPPGLLocalCover.scalarSubgroup F v).Normal := KPPGLLocalCover.scalarSubgroup_normal F v
  let p := KPPGLLocalCover.projection F ζ hζ v
  have hp : p (KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v g)) = p g.val := localRatioValue_spec F ζ hζ v g
  have hk : g.val * (KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v g))⁻¹ ∈ p.ker := by
    change p (_ * _) = 1
    rw [map_mul, map_inv, hp, mul_inv_cancel]
  rw [show p.ker = (KPPGLLocalCover.centralInjection F ζ hζ v).range from
    (KPPGLLocalCover.range_centralInjection_eq_ker_projection F ζ hζ v).symm] at hk
  obtain ⟨e,he⟩ := hk
  exact ⟨e, by rw [he]; simp⟩
private lemma complex_center_eq (w : InfinitePlace F) :
    localCenter F ζ hζ (Sum.inl w) = Subgroup.center (LocalE F ζ hζ (Sum.inl w)) := by
  have htop : localCenter F ζ hζ (Sum.inl w) = ⊤ := by
    ext x
    change localProjection F ζ hζ (Sum.inl w) x = 1 ↔ True
    haveI := KPGlobalCubicIdelePairing.local_complex_trivial F w
    exact iff_of_true (Subsingleton.elim _ _) trivial
  rw [htop]
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    obtain ⟨e,he⟩ := local_normal_exists F ζ hζ (Sum.inl w) x
    obtain ⟨f,hf⟩ := local_normal_exists F ζ hζ (Sum.inl w) y
    change y.val * x.val = x.val * y.val
    rw [he,hf]
    have zcomm (z : rootsOfUnity 3 F) (a : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inl w)) :
        Commute (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inl w) z) a :=
      (Subgroup.mem_center_iff.mp (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inl w) ⟨z,rfl⟩) a).symm
    have ac (a b : (KPHilbert.Completion F (Sum.inl w))ˣ) :
        Commute (KPPGLLocalCover.A F ζ hζ (Sum.inl w) a) (KPPGLLocalCover.A F ζ hζ (Sum.inl w) b) := by
      change KPPGLLocalCover.A F ζ hζ (Sum.inl w) a * KPPGLLocalCover.A F ζ hζ (Sum.inl w) b = _
      simp only [KPPGLLocalCover.A_mul]
      simp [KPHilbert.B3, KPHilbert.B6, KPHilbert.squareToThree, mul_comm a b]
    have h1 := zcomm f (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inl w) e)
    have h2 := zcomm f (KPPGLLocalCover.A F ζ hζ (Sum.inl w) (localRatio F ζ hζ (Sum.inl w) x))
    have h3 := (zcomm e (KPPGLLocalCover.A F ζ hζ (Sum.inl w) (localRatio F ζ hζ (Sum.inl w) y))).symm
    have h4 := ac (localRatio F ζ hζ (Sum.inl w) y) (localRatio F ζ hζ (Sum.inl w) x)
    exact ((h1.mul_right h2).mul_left (h3.mul_right h4)).eq
  · exact le_top

theorem local_center_character (v : KPHilbert.Place F) :
    localCenter F ζ hζ v = Subgroup.center (LocalE F ζ hζ v) ∧
    ∃ ω : localCenter F ζ hζ v →ₜ* ℂˣ,
      ∀ (z : localCenter F ζ hζ v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v),
        KPPGLLocalCover.coverQuotient F ζ hζ v g = z.val.val →
        ω z = KPGlobalCenterRationalCharacter.localValue F ζ hζ v g := by
  refine ⟨?_, ?_⟩
  · cases v with
    | inl w => exact complex_center_eq F ζ hζ w
    | inr q => exact finite_center_eq F ζ hζ q
  · cases v with
    | inl w =>
      let S : Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inl w)) :=
        (localCenter F ζ hζ (Sum.inl w)).map (localTorus F ζ hζ (Sum.inl w)).subtype
      have hS : ∀ z : S, ∃ y : (KPHilbert.Completion F (Sum.inl w))ˣ,
          KPPGLLocalCover.baseQuotient F (Sum.inl w)
            (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) y 1) =
              KPPGLLocalCover.projection F ζ hζ (Sum.inl w) z.val := by
        intro z
        obtain ⟨a, ha, haz⟩ := z.property
        refine ⟨localRatio F ζ hζ (Sum.inl w) a, ?_⟩
        rw [← haz]
        exact localRatioValue_spec F ζ hζ (Sum.inl w) a
      obtain ⟨ω, hω⟩ :=
        ProductPolarizationCharacterDescent.complex_diagonal_subgroup_character
          F ζ hζ w S hS
      let j : localCenter F ζ hζ (Sum.inl w) →ₜ* S := {
        toFun := fun z => ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
        map_one' := by ext; rfl
        map_mul' := by intros; ext; rfl
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.comp continuous_subtype_val }
      refine ⟨ω.comp j, ?_⟩
      intro z g hg
      obtain ⟨e, he⟩ := local_normal_exists F ζ hζ (Sum.inl w) z.val
      have hc : KPGlobalCubicIdelePairing.localClass F (Sum.inl w)
          (localRatio F ζ hζ (Sum.inl w) z.val) = 1 := z.property
      change ω (j z) = _
      rw [hω (j z) e (localRatio F ζ hζ (Sum.inl w) z.val) he]
      exact (ProductPolarizationCharacterDescent.raw_value_on_cube_normal_word
        F ζ hζ (Sum.inl w) e _ hc g (hg.trans he)).symm
    | inr q =>
      refine ⟨finiteOmega F ζ hζ q, ?_⟩
      intro z g hg
      obtain ⟨e, he⟩ := local_normal_exists F ζ hζ (Sum.inr q) z.val
      have hc : KPGlobalCubicIdelePairing.localClass F (Sum.inr q)
          (localRatio F ζ hζ (Sum.inr q) z.val) = 1 := z.property
      exact (finiteOmega_normal_formula F ζ hζ q z e
        (localRatio F ζ hζ (Sum.inr q) z.val) he).trans
        (ProductPolarizationCharacterDescent.raw_value_on_cube_normal_word
          F ζ hζ (Sum.inr q) e _ hc g (hg.trans he)).symm

theorem exists_local_omega (v : KPHilbert.Place F) :
    ∃ ω : localCenter F ζ hζ v →ₜ* ℂˣ,
      ∀ (z : localCenter F ζ hζ v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v),
        KPPGLLocalCover.coverQuotient F ζ hζ v g = z.val.val →
        ω z = KPGlobalCenterRationalCharacter.localValue F ζ hζ v g :=
  (local_center_character F ζ hζ v).2

def localOmega (v : KPHilbert.Place F) : localCenter F ζ hζ v →ₜ* ℂˣ :=
  Classical.choose (exists_local_omega F ζ hζ v)

theorem localOmega_raw_formula (v : KPHilbert.Place F)
    (z : localCenter F ζ hζ v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hg : KPPGLLocalCover.coverQuotient F ζ hζ v g = z.val.val) :
    localOmega F ζ hζ v z = KPGlobalCenterRationalCharacter.localValue F ζ hζ v g :=
  Classical.choose_spec (exists_local_omega F ζ hζ v) z g hg

def IsMaximalIsotropic {G : Type*} [CommGroup G]
    (b : G → G → rootsOfUnity 3 F) (L : Subgroup G) : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, b x y = 1) ∧
    ∀ N : Subgroup G, L ≤ N → (∀ x ∈ N, ∀ y ∈ N, b x y = 1) → N = L

def localPreimage (v : KPHilbert.Place F) (L : Subgroup (LocalD F v)) :
    Subgroup (LocalE F ζ hζ v) := L.comap (localProjection F ζ hζ v)

end
end DedekindZetaZeroFree.ProductPolarization

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ImageRepresentations
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair.ActualImageAlgebra
universe uG uV uW uU
variable {G : Type uG} [Monoid G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  (A : ρ.IntertwiningMap σ)

abbrev imageRepresentation := A.range.toRepresentation

abbrev imageModule := A.range.toSubmodule

def quotientMap : ρ.IntertwiningMap (imageRepresentation A) where
  toLinearMap := A.toLinearMap.rangeRestrict
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact congrArg (fun l : V →ₗ[ℂ] W => l v) (A.isIntertwining' g)

theorem quotientMap_surjective : Function.Surjective (quotientMap A) := by
  rintro ⟨w, v, rfl⟩
  exact ⟨v, rfl⟩

def NonzeroIrreducible : Prop :=
  Nontrivial (imageModule A) ∧ (imageRepresentation A).IsIrreducible

end DedekindZetaZeroFree.KPRankOneShellRepair.ActualImageAlgebra

namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

abbrev actualCanonicalImage := (actualCanonicalForwardMap F ζ hζ q S P μ hμ).range

abbrev actualCanonicalImageRepresentation := (actualCanonicalImage F ζ hζ q S P μ hμ).toRepresentation

abbrev actualCanonicalImageModule := (actualCanonicalImage F ζ hζ q S P μ hμ).toSubmodule

instance actualCanonicalImage_addCommGroup :
    AddCommGroup (actualCanonicalImageModule F ζ hζ q S P μ hμ) := by
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  exact Submodule.addCommGroup _

theorem actualCanonicalImage_smooth :
    SmoothRepresentation (actualCanonicalImageRepresentation F ζ hζ q S P μ hμ) := by
  intro v
  obtain ⟨J, hJ⟩ := principalSeries_smooth S.borel P .minus 0 v.val
  exact ⟨J, fun j hj => Subtype.ext (hJ j hj)⟩

theorem actualCanonicalImage_ordinary_genuine
    (e : rootsOfUnity 3 F) (v : actualCanonicalImageModule F ζ hζ q S P μ hμ) :
    actualCanonicalImageRepresentation F ζ hζ q S P μ hμ
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) v =
      (ordinaryIota F ζ hζ e : ℂ) • v := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change v.val.val (x * KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) = _
  have hc := KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q)
    (MonoidHom.mem_range.mpr ⟨e, rfl⟩)
  rw [(Subgroup.mem_center_iff.mp hc) x, ← (S.openCell P).central_eq e, v.val.property.1]
  change inducingScalar S.borel 0 (S.borel.torus ((S.openCell P).centralTorus e)) •
    borelAction S.borel P .minus (S.borel.torus ((S.openCell P).centralTorus e))
      (v.val.val x) = _
  have hs : inducingScalar S.borel 0 (S.borel.torus ((S.openCell P).centralTorus e)) = 1 := by
    simp [inducingScalar, deltaHalf, S.borel.retract_torus,
      (S.openCell P).central_coordinate, normPower, localAbs_one]
  rw [hs, one_smul, (S.openCell P).genuine, S.openCell_ordinary]
  rfl

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Cubic.ForwardExceptionalImage
section








noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair

open scoped NumberField Valued MonoidAlgebra
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.RankoneSteps.JacquetWeightSteps

set_option maxHeartbeats 1000000

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

 def jacquetFactorRawInducing :
    KPExceptionalRaw.RawFiniteInducingData F ζ hζ q where
  D := S.D
  groupD := S.groupD
  finiteD := S.finiteD
  cubeClassEquiv := S.cubeClassEquiv
  heisenberg := S.heisenberg
  borel := S.borel
  borel_eq := S.borel_eq
  torus_full := S.torus_full
  coordinate_lift := S.coordinate_lift
  cube_class := S.cube_class
  center_exact := S.center_exact
  cube_actual := S.cube_actual
  central := S.central
  central_actual := S.central_actual
  central_character := S.central_character
  center_parameterization := S.center_parameterization
  prescribed_center := S.prescribed_center
  split_scalars := S.split_scalars
  polarization := S.polarization
  iwasawa := S.iwasawa
  openCell := S.openCell
  openCell_ordinary := S.openCell_ordinary

private theorem jacquet_minus_length_two :
    Module.length (MonoidAlgebra ℂ (actualTorus F ζ hζ q))
      (KPLocalJacquetImage.jacquetRepresentation (V := sectionSpace S.borel P .minus 0)
        S.borel (IMinus S.borel P)).asModule = 2 := by
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  have hs := KPJacquetExceptionalFactorSeparation.exceptional_factors_simple S.borel P
  letI : (KPJacquetExceptionalFactorSeparation.factorPlus S.borel P).IsIrreducible := hs.2.1
  letI : (KPJacquetExceptionalFactorSeparation.factorMinus S.borel P).IsIrreducible := hs.2.2
  obtain ⟨i, p, hi, hp, he⟩ :=
    KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.MinusLengthSteps.independent_minus_jacquet_short_exact
      F ζ hζ q (jacquetFactorRawInducing F ζ hζ q S) P
  exact KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps.length_two_of_short_exact
    (KPLocalJacquetImage.jacquetRepresentation S.borel (IMinus S.borel P))
    (KPJacquetExceptionalFactorSeparation.factorPlus S.borel P)
    (KPJacquetExceptionalFactorSeparation.factorMinus S.borel P) i p hi hp he

private theorem simple_of_length_two {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (h : Module.length R M = 2) (N : Submodule R M)
    [Nontrivial N] (hN : N ≠ ⊤) : IsSimpleModule R N := by
  have hf : IsFiniteLength R M := Module.length_ne_top_iff.mp (by rw [h]; norm_num)
  obtain ⟨hn, ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hf
  letI := hn
  letI := ha
  apply Module.length_eq_one_iff.mp
  have hl := Submodule.length_lt hN
  rw [h] at hl
  have hp := Module.length_pos (R := R) (M := N)
  exact le_antisymm (by simpa using hl) (ENat.one_le_iff_ne_zero.mpr hp.ne')

private theorem range_irreducible {G V W : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap ρ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hc : g.toLinearMap.comp f.toLinearMap = 0)
    (hl : Module.length ℂ[G] σ.asModule = 2) : f.range.toRepresentation.IsIrreducible := by
  have hf' : f.toLinearMap ≠ 0 := fun he => hf (Representation.IntertwiningMap.ext he)
  haveI : Nontrivial f.range.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr (by
    change f.toLinearMap.range ≠ ⊥
    exact fun he => hf' (LinearMap.range_eq_bot.mp he))
  have hp : f.range ≠ ⊤ := by
    intro he
    apply hg
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    have hw : w ∈ f.range := by rw [he]; trivial
    obtain ⟨v, rfl⟩ := hw
    exact LinearMap.congr_fun hc v
  let i : f.range.toRepresentation.IntertwiningMap σ :=
    ⟨f.range.toSubmodule.subtype, fun _ => rfl⟩
  let j := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i
  have hj : Function.Injective j := Subtype.val_injective
  have hN : j.range ≠ ⊤ := by
    intro he
    apply hp
    apply top_unique
    intro v _
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp he v
    exact hx ▸ x.property
  letI : Nontrivial f.range.toRepresentation.asModule :=
    inferInstanceAs (Nontrivial f.range.toSubmodule)
  letI : Nontrivial j.range := (LinearEquiv.ofInjective j hj).symm.toEquiv.nontrivial
  have hs := simple_of_length_two hl j.range hN
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  apply Module.length_eq_one_iff.mp
  rw [(LinearEquiv.ofInjective j hj).length_eq]
  exact Module.length_eq_one_iff.mpr hs

theorem actual_forward_image_jacquet_factor :
    Nonempty ((KPLocalJacquetImage.jacquetRepresentation S.borel
      (actualCanonicalImageRepresentation F ζ hζ q S P μ hμ)).Equiv
        (KPJacquetExceptionalFactorSeparation.factorMinus S.borel P)) := by
  letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  have hA : actualCanonicalForwardMap F ζ hζ q S P μ hμ ≠ 0 :=
    (actual_zero_maps_nonzero F ζ hζ q S P μ hμ).1
  have hB : actualCanonicalReverseMap F ζ hζ q S P μ hμ ≠ 0 :=
    (actual_zero_maps_nonzero F ζ hζ q S P μ hμ).2
  have hBA : (actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ).toLinearMap = 0 :=
    (actual_zero_opposite_compositions F ζ hζ q S P μ hμ).2
  let fJ := KPLocalJacquetImage.jacquetMap
    (V := sectionSpace S.borel P .plus 0) (W := sectionSpace S.borel P .minus 0)
    S.borel (ρ := IPlus S.borel P) (σ := IMinus S.borel P)
    (actualCanonicalForwardMap F ζ hζ q S P μ hμ)
  let gJ := KPLocalJacquetImage.jacquetMap
    (V := sectionSpace S.borel P .minus 0) (W := sectionSpace S.borel P .plus 0)
    S.borel (ρ := IMinus S.borel P) (σ := IPlus S.borel P)
    (actualCanonicalReverseMap F ζ hζ q S P μ hμ)
  have hfJ : fJ ≠ 0 := by
    intro hz
    apply jacquetEvaluation_comp_ne_zero S.borel P .minus
      (IPlus S.borel P) (actualCanonicalForwardMap F ζ hζ q S P μ hμ) hA
    show (principalSeriesJacquetEvaluation S.borel P .minus).comp fJ = 0
    rw [hz]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    simp
  have hgJ : gJ ≠ 0 := by
    intro hz
    apply jacquetEvaluation_comp_ne_zero S.borel P .plus
      (IMinus S.borel P) (actualCanonicalReverseMap F ζ hζ q S P μ hμ) hB
    show (principalSeriesJacquetEvaluation S.borel P .plus).comp gJ = 0
    rw [hz]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    simp
  have hcJ : gJ.toLinearMap.comp fJ.toLinearMap = 0 := by
    apply Representation.Coinvariants.hom_ext
    apply LinearMap.ext
    intro v
    change Representation.Coinvariants.mk
      ((IPlus S.borel P).comp (KPLocalJacquetImage.root S.borel))
      ((actualCanonicalReverseMap F ζ hζ q S P μ hμ)
        ((actualCanonicalForwardMap F ζ hζ q S P μ hμ) v)) = 0
    have he := LinearMap.congr_fun hBA v
    change (actualCanonicalReverseMap F ζ hζ q S P μ hμ)
      ((actualCanonicalForwardMap F ζ hζ q S P μ hμ) v) = 0 at he
    rw [he, map_zero]
  haveI hfJirr : fJ.range.toRepresentation.IsIrreducible :=
    range_irreducible fJ gJ hfJ hgJ hcJ (jacquet_minus_length_two F ζ hζ q S P)
  haveI hfac : (KPJacquetExceptionalFactorSeparation.factorMinus S.borel P).IsIrreducible :=
    (KPJacquetExceptionalFactorSeparation.exceptional_factors_simple S.borel P).2.2
  let e := jacquetRangeEvaluation S.borel P .minus
    (IPlus S.borel P) (actualCanonicalForwardMap F ζ hζ q S P μ hμ)
  have hsurj : Function.Surjective e :=
    jacquetRangeEvaluation_surjective S.borel P .minus
      (IPlus S.borel P) (actualCanonicalForwardMap F ζ hζ q S P μ hμ) hA
  haveI hnt : Nontrivial (KPLocalStoneVonNeumann.InducedModule P) :=
    (KPJacquetExceptionalFactorSeparation.exceptional_factors_simple S.borel P).1
  have hne : e ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : KPLocalStoneVonNeumann.InducedModule P)
    obtain ⟨x, hx⟩ := hsurj v
    rw [hz] at hx
    exact hv (by simpa using hx.symm)
  have hinj : Function.Injective e :=
    (Representation.IsIrreducible.injective_or_eq_zero e).resolve_right hne
  have htarget : Nonempty ((KPLocalJacquetImage.jacquetMap
      (V := sectionSpace S.borel P .plus 0) (W := sectionSpace S.borel P .minus 0)
      S.borel (ρ := IPlus S.borel P) (σ := IMinus S.borel P)
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ)).range.toRepresentation.Equiv
        (KPJacquetExceptionalFactorSeparation.factorMinus S.borel P)) :=
    ⟨e.ofBijective ⟨hinj, hsurj⟩⟩
  obtain ⟨e0⟩ := KPExceptionalRaw.FiniteSource.RankoneSteps.jacquet_image_equiv
    (V := sectionSpace S.borel P .plus 0) (W := sectionSpace S.borel P .minus 0) S.borel
    (ρ := IPlus S.borel P) (σ := IMinus S.borel P)
    (actualCanonicalForwardMap F ζ hζ q S P μ hμ)
    (principalSeries_smooth S.borel P .minus 0)
  exact ⟨e0.trans htarget.some⟩

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.LocalPolarizationsAndCharacterExtensions
section






section

open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ProductPolarization.UnramifiedExtension
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology localCoverTopology

theorem center_character_trivial_on_good_compact
    (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (z : localCenter F ζ hζ (Sum.inr q))
    (hz : z.val.val ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q)) :
    localOmega F ζ hζ (Sum.inr q) z = 1 := by
  classical
  obtain ⟨g, hg, hgz⟩ := hz
  change g ∈ KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q at hg
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hgood] at hg
  obtain ⟨k, rfl⟩ := hg
  rw [localOmega_raw_formula F ζ hζ (Sum.inr q) z _ hgz]
  have hp := (localRatioValue_spec F ζ hζ (Sum.inr q) z.val).trans
    (congrArg (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)) hgz).symm
  rw [KPPGLLocalCover.projection_coverQuotient] at hp
  change KPPGLLocalCover.baseQuotient F (Sum.inr q)
      (diagonalHom F (Sum.inr q) (localRatio F ζ hζ (Sum.inr q) z.val)) =
    KPPGLLocalCover.baseQuotient F (Sum.inr q) (KPTameCompact.inclusion F q k) at hp
  simp only [KPPGLLocalCover.baseQuotient] at hp
  rw [QuotientGroup.mk'_eq_mk'] at hp
  obtain ⟨s, hs, heq⟩ := hp
  obtain ⟨a, rfl⟩ := hs
  have hc := congrArg (fun m : KPLocalCover.LocalGL2 F (Sum.inr q) =>
    (m : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inr q))) 1 0) heq
  have hc0 : KPTameCompact.c F q k = 0 := by
    simpa [diagonalHom, KubotaRankTwo.coe_d, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply,
      KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply] using hc.symm
  have hkap : KPTameCompact.kappa F q ζ hζ k = 1 :=
    KPTameCompact.kappa_zero F q ζ hζ k hc0
  have hnorm := KPTameCompact.det_norm_and_entries F q k
  have hprod : ‖KPTameCompact.a F q k‖ * ‖KPTameCompact.d F q k‖ = 1 := by
    have hd := hnorm.1
    simpa [KPTameCompact.Δ, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply, hc0, norm_mul] using hd
  have ha : ‖KPTameCompact.a F q k‖ = 1 := by
    nlinarith [hnorm.2 0 0, hnorm.2 1 1, norm_nonneg (KPTameCompact.a F q k)]
  have hd : ‖KPTameCompact.d F q k‖ = 1 := by
    nlinarith [hnorm.2 0 0, hnorm.2 1 1, norm_nonneg (KPTameCompact.d F q k)]
  have h1 : IsUnit (KPTameCompact.a F q k) :=
    isUnit_iff_ne_zero.mpr (by intro h; simpa [h] using ha)
  have h2 : IsUnit (KPTameCompact.d F q k) :=
    isUnit_iff_ne_zero.mpr (by intro h; simpa [h] using hd)
  rw [KPGlobalCenterRationalCharacter.localValue, dif_pos ⟨h1, h2⟩]
  have habs : KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      (h1.unit * h2.unit⁻¹) = 1 := by
    apply NNReal.eq
    simp [KPGlobalCenterRationalCharacter.localAbs, IsUnit.unit_spec,
      norm_mul, norm_inv, ha, hd]
  change KPGlobalTorusFunctionData.iota F ζ hζ (KPTameCompact.kappa F q ζ hζ k) *
    KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.sixthPower
        (Units.mk0 (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          (h1.unit * h2.unit⁻¹)) _)) = 1
  have hu : Units.mk0 (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      (h1.unit * h2.unit⁻¹))
      (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q) _)) = 1 :=
    Units.ext habs
  rw [hkap, hu]
  simp

end
end DedekindZetaZeroFree.ProductPolarization.UnramifiedExtension

end

section

namespace DedekindZetaZeroFree.ProductPolarization.UnramifiedExtension
noncomputable section
set_option autoImplicit false

theorem open_character_extension_trivial_on_subgroup
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C A S : Subgroup H) (hCA : C ≤ A) (hSA : S ≤ A)
    (hCopen : IsOpen (C : Set H))
    (hAabelian : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (ω : C →ₜ* ℂˣ)
    (hω : ∀ c : C, c.val ∈ S → ω c = 1) :
    ∃ ωA : A →ₜ* ℂˣ,
      (∀ (a : A) (c : C), a.val = c.val → ωA a = ω c) ∧
      (∀ a : A, a.val ∈ S → ωA a = 1) := by
  classical
  let p : C × S →* H :=
    { toFun := fun x => x.1.val * x.2.val
      map_one' := mul_one _
      map_mul' := by
        intro x y
        change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
          (x.1.val * x.2.val) * (y.1.val * y.2.val)
        have h := (hAabelian y.1.val (hCA y.1.property) x.2.val (hSA x.2.property)).eq
        calc
          _ = x.1.val * (y.1.val * x.2.val) * y.2.val := by simp only [mul_assoc]
          _ = x.1.val * (x.2.val * y.1.val) * y.2.val := by rw [h]
          _ = _ := by simp only [mul_assoc] }
  let g : C × S →* ℂˣ := ω.toMonoidHom.comp (MonoidHom.fst C S)
  have hker : p.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    have hx' : x.1.val * x.2.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hc : x.1.val ∈ S := by
      have heq : x.1.val = x.2.val⁻¹ := eq_inv_of_mul_eq_one_left hx'
      rw [heq]
      exact S.inv_mem x.2.property
    exact hω x.1 hc
  let φ : p.range →* ℂˣ := p.rangeRestrict.liftOfSurjective p.rangeRestrict_surjective ⟨g, hker⟩
  have hφ : ∀ x : C × S, φ (p.rangeRestrict x) = ω x.1 := by
    intro x
    change φ (p.rangeRestrict x) = g x
    exact p.rangeRestrict.liftOfRightInverse_comp_apply
      (Function.surjInv p.rangeRestrict_surjective)
      (Function.rightInverse_surjInv p.rangeRestrict_surjective) ⟨g, hker⟩ x
  have hCB : C ≤ p.range := by
    intro c hc
    exact ⟨(⟨c, hc⟩, 1), mul_one c⟩
  have hSB : S ≤ p.range := by
    intro s hs
    exact ⟨(1, ⟨s, hs⟩), one_mul s⟩
  have hBA : p.range ≤ A := by
    intro b hb
    obtain ⟨x, rfl⟩ := hb
    exact A.mul_mem (hCA x.1.property) (hSA x.2.property)
  let i : C →* p.range := Subgroup.inclusion hCB
  have hext : ∀ c : C, φ (i c) = ω c := by
    intro c
    have heq : i c = p.rangeRestrict (c, 1) := by
      apply Subtype.ext
      exact (mul_one c.val).symm
    rw [heq]
    exact hφ (c, 1)
  have hcont : Continuous φ := by
    apply continuous_of_continuousAt_one φ
    have hiind : Topology.IsInducing i := (Topology.IsEmbedding.inclusion hCB).isInducing
    have hirange : Set.range i = {b : p.range | b.val ∈ C} := by
      ext b
      constructor
      · rintro ⟨c, rfl⟩
        exact c.property
      · intro hb
        exact ⟨⟨b.val, hb⟩, rfl⟩
    have hmem : Set.range i ∈ nhds (i (1 : C)) := by
      rw [hirange]
      exact (hCopen.preimage continuous_subtype_val).mem_nhds C.one_mem
    have hc : Continuous (φ ∘ i) := by
      have heq : φ ∘ i = ω := funext hext
      rw [heq]
      exact ω.continuous
    have hcat := (hiind.continuousAt_iff' hmem).mp (hc.continuousAt (x := (1 : C)))
    simpa only [map_one] using hcat
  have hBopen : IsOpen (p.range : Set H) := Subgroup.isOpen_mono hCB hCopen
  obtain ⟨ωA, hωA⟩ := KPLocalPolarization.continuous_character_extension
    p.range A hBA hBopen hAabelian ⟨φ, hcont⟩
  refine ⟨ωA, ?_, ?_⟩
  · intro a c hac
    rw [hωA a (hac ▸ hCB c.property)]
    change φ _ = ω c
    have heq : (⟨a.val, hac ▸ hCB c.property⟩ : p.range) = i c := by
      exact Subtype.ext hac
    rw [heq]
    exact hext c
  · intro a ha
    rw [hωA a (hSB ha)]
    change φ _ = 1
    have heq : (⟨a.val, hSB ha⟩ : p.range) = p.rangeRestrict (1, ⟨a.val, ha⟩) := by
      apply Subtype.ext
      exact (one_mul a.val).symm
    rw [heq, hφ]
    exact ω.map_one

end
end DedekindZetaZeroFree.ProductPolarization.UnramifiedExtension

end

section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarization
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology localCoverTopology

structure LocalPolarization (v : KPHilbert.Place F) where
  L : Subgroup (LocalD F v)
  maximal : IsMaximalIsotropic F (KPGlobalCubicIdelePairing.localPairing F ζ hζ v) L
  lambda : localPreimage F ζ hζ v L →ₜ* ℂˣ
  extends_center : ∀ (b : localPreimage F ζ hζ v L) (z : localCenter F ζ hζ v),
    b.val = z.val → lambda b = localOmega F ζ hζ v z
  modulus : ∀ b : localPreimage F ζ hζ v L,
    ‖(lambda b : ℂ)‖ = Real.rpow
      (KPGlobalCenterRationalCharacter.localAbs F v (localRatio F ζ hζ v b.val)) (1 / 6 : ℝ)

def IsUnramified (q : HeightOneSpectrum (𝓞 F))
    (P : LocalPolarization F ζ hζ (Sum.inr q)) : Prop :=
  ¬ KPAdelicCoverRestrictedProduct.Bad F q ∧
  P.L = KPGlobalCubicIdelePairing.U F (Sum.inr q) ∧
  ∀ b : localPreimage F ζ hζ (Sum.inr q) P.L,
    b.val.val ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q) →
    P.lambda b = 1

structure CompatibleLocalData where
  localData : ∀ v : KPHilbert.Place F, LocalPolarization F ζ hζ v
  complex_full : ∀ w : InfinitePlace F, (localData (Sum.inl w)).L = ⊤
  unramified_almost_everywhere : ∀ᶠ q in Filter.cofinite,
    IsUnramified F ζ hζ q (localData (Sum.inr q))

private theorem pair_one (v : KPHilbert.Place F) (x : LocalD F v) :
    KPGlobalCubicIdelePairing.localPairing F ζ hζ v x 1 = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
    (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ) x
  change KPHilbert.B3 F ζ hζ v y 1 = 1
  simpa using ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 y 1).2

theorem tame_unit_maximal_isotropic (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q) :
    IsMaximalIsotropic F (KPGlobalCubicIdelePairing.localPairing F ζ hζ (Sum.inr q))
      (KPGlobalCubicIdelePairing.U F (Sum.inr q)) := by
  refine ⟨fun a ha b hb => KPGlobalCubicIdelePairing.tame_unit_isotropic F ζ hζ q hgood a b ha hb, ?_⟩
  intro N hUN hN
  apply le_antisymm _ hUN
  intro a ha
  let U := KPGlobalCubicIdelePairing.U F (Sum.inr q)
  let d : KPGlobalCubicIdelePairing.LocalValuationClasses F (Sum.inr q) := QuotientGroup.mk' U a
  obtain ⟨d₀, hd₀, huniq⟩ := (KPGlobalCubicIdelePairing.tame_unit_valuation_perfect
    F ζ hζ q hgood).2 (1 : U →* rootsOfUnity 3 F)
  have hd : ∀ u : U, KPGlobalCubicIdelePairing.unitValuationPairing F ζ hζ q hgood u d = 1 := by
    intro u
    exact hN u.val (hUN u.property) a ha
  have h1 : ∀ u : U, KPGlobalCubicIdelePairing.unitValuationPairing F ζ hζ q hgood u 1 = 1 := by
    intro u
    exact pair_one F ζ hζ (Sum.inr q) u.val
  have heq : d = 1 := (huniq d hd).trans (huniq 1 h1).symm
  exact (QuotientGroup.eq_one_iff a).mp heq

theorem complex_full_maximal_isotropic (w : InfinitePlace F) :
    IsMaximalIsotropic F (KPGlobalCubicIdelePairing.localPairing F ζ hζ (Sum.inl w))
      (⊤ : Subgroup (LocalD F (Sum.inl w))) := by
  letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    rw [Subsingleton.elim y 1]
    exact pair_one F ζ hζ (Sum.inl w) x
  · intro N hN _
    exact le_antisymm le_top hN

theorem local_maximal_isotropic_exists (v : KPHilbert.Place F) :
    ∃ L : Subgroup (LocalD F v),
      IsMaximalIsotropic F (KPGlobalCubicIdelePairing.localPairing F ζ hζ v) L := by
  classical
  have hfinite : Finite (LocalD F v) := by
    cases v with
    | inl w =>
      letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
      infer_instance
    | inr q =>
      letI : ValuativeRel (q.adicCompletion F) :=
        ClassFieldTheory.finitePlaceCompletionValuativeRel F q
      letI : IsNonarchimedeanLocalField (q.adicCompletion F) :=
        ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
      exact ClassFieldTheory.powerClassGroup_finite (q.adicCompletion F) 3
        (Nat.cast_ne_zero.mpr (by decide))
  letI := hfinite
  let isotropic (L : Subgroup (LocalD F v)) : Prop :=
    ∀ x ∈ L, ∀ y ∈ L, KPGlobalCubicIdelePairing.localPairing F ζ hζ v x y = 1
  have hne : {L : Subgroup (LocalD F v) | isotropic L}.Nonempty := by
    refine ⟨⊥, ?_⟩
    intro x hx y hy
    rw [Subgroup.mem_bot] at hy
    rw [hy]
    exact pair_one F ζ hζ v x
  obtain ⟨L, hL, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {L : Subgroup (LocalD F v) | isotropic L}) hne
  refine ⟨L, hL, ?_⟩
  intro N hLN hN
  exact le_antisymm (hmax hN hLN) hLN

theorem localProjection_cube (v : KPHilbert.Place F) (b : LocalE F ζ hζ v) :
    localProjection F ζ hζ v (b ^ 3) = 1 := by
  change KPGlobalCubicIdelePairing.localClass F v (localRatio F ζ hζ v (b ^ 3)) = 1
  rw [map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨localRatio F ζ hζ v b, rfl⟩

theorem localAbs_cube (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) :
    KPGlobalCenterRationalCharacter.localAbs F v (y ^ 3) =
      KPGlobalCenterRationalCharacter.localAbs F v y ^ 3 := by
  cases v with
  | inl w =>
    simp only [KPGlobalCenterRationalCharacter.localAbs, Units.val_pow_eq_pow_val, nnnorm_pow]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 2]
  | inr q =>
    simp only [KPGlobalCenterRationalCharacter.localAbs, Units.val_pow_eq_pow_val, nnnorm_pow]

theorem modulus_of_extends_center (v : KPHilbert.Place F)
    (L : Subgroup (LocalD F v))
    (lambda : localPreimage F ζ hζ v L →ₜ* ℂˣ)
    (hext : ∀ (b : localPreimage F ζ hζ v L) (z : localCenter F ζ hζ v),
      b.val = z.val → lambda b = localOmega F ζ hζ v z)
    (hcenter : ∀ z : localCenter F ζ hζ v,
      ‖(localOmega F ζ hζ v z : ℂ)‖ = Real.rpow
        (KPGlobalCenterRationalCharacter.localAbs F v (localRatio F ζ hζ v z.val))
        (1 / 6 : ℝ)) :
    ∀ b : localPreimage F ζ hζ v L, ‖(lambda b : ℂ)‖ = Real.rpow
      (KPGlobalCenterRationalCharacter.localAbs F v (localRatio F ζ hζ v b.val))
      (1 / 6 : ℝ) := by
  intro b
  let z : localCenter F ζ hζ v := ⟨b.val ^ 3, localProjection_cube F ζ hζ v b.val⟩
  have hz : lambda (b ^ 3) = localOmega F ζ hζ v z := hext (b ^ 3) z rfl
  have hn := congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) hz
  rw [map_pow, Units.val_pow_eq_pow_val, norm_pow, hcenter] at hn
  change ‖(lambda b : ℂ)‖ ^ 3 =
    ((KPGlobalCenterRationalCharacter.localAbs F v
      (localRatio F ζ hζ v (b.val ^ 3)) : ℝ) ^ (1 / 6 : ℝ)) at hn
  rw [map_pow, localAbs_cube, NNReal.coe_pow, ← Real.rpow_pow_comm (by positivity)] at hn
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (by positivity) _) (by decide : (3 : ℕ) ≠ 0)).mp hn

theorem local_polarization_of_open_abelian_preimage (v : KPHilbert.Place F)
    [IsTopologicalGroup (LocalE F ζ hζ v)]
    (L : Subgroup (LocalD F v))
    (hL : IsMaximalIsotropic F (KPGlobalCubicIdelePairing.localPairing F ζ hζ v) L)
    (hopen : IsOpen (localCenter F ζ hζ v : Set (LocalE F ζ hζ v)))
    (hab : ∀ x ∈ localPreimage F ζ hζ v L, ∀ y ∈ localPreimage F ζ hζ v L,
      Commute x y)
    (hcenter : ∀ z : localCenter F ζ hζ v,
      ‖(localOmega F ζ hζ v z : ℂ)‖ = Real.rpow
        (KPGlobalCenterRationalCharacter.localAbs F v (localRatio F ζ hζ v z.val))
        (1 / 6 : ℝ)) :
    ∃ P : LocalPolarization F ζ hζ v, P.L = L := by
  have hCA : localCenter F ζ hζ v ≤ localPreimage F ζ hζ v L := by
    intro x hx
    change localProjection F ζ hζ v x ∈ L
    change localProjection F ζ hζ v x = 1 at hx
    rw [hx]
    exact L.one_mem
  obtain ⟨lambda, hlambda⟩ := KPLocalPolarization.continuous_character_extension
    (localCenter F ζ hζ v) (localPreimage F ζ hζ v L) hCA hopen hab
    (localOmega F ζ hζ v)
  have hext : ∀ (b : localPreimage F ζ hζ v L) (z : localCenter F ζ hζ v),
      b.val = z.val → lambda b = localOmega F ζ hζ v z := by
    intro b z hz
    have hb : b.val ∈ localCenter F ζ hζ v := hz ▸ z.property
    have heq : (⟨b.val, hb⟩ : localCenter F ζ hζ v) = z := Subtype.ext hz
    simpa only [heq] using hlambda b hb
  exact ⟨{ L := L
           maximal := hL
           lambda := lambda
           extends_center := hext
           modulus := modulus_of_extends_center F ζ hζ v L lambda hext hcenter }, rfl⟩

private theorem normal_word_exists (v : KPHilbert.Place F) (g : LocalE F ζ hζ v) :
    ∃ e, g.val = KPPGLLocalCover.centralInjection F ζ hζ v e *
      KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v g) := by
  letI : (KPPGLLocalCover.scalarSubgroup F v).Normal :=
    KPPGLLocalCover.scalarSubgroup_normal F v
  let p := KPPGLLocalCover.projection F ζ hζ v
  have hp : p (KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v g)) = p g.val :=
    localRatioValue_spec F ζ hζ v g
  have hk : g.val * (KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v g))⁻¹ ∈ p.ker := by
    change p (_ * _) = 1
    rw [map_mul, map_inv, hp, mul_inv_cancel]
  rw [show p.ker = (KPPGLLocalCover.centralInjection F ζ hζ v).range from
    (KPPGLLocalCover.range_centralInjection_eq_ker_projection F ζ hζ v).symm] at hk
  obtain ⟨e, he⟩ := hk
  exact ⟨e, by rw [he]; simp⟩

theorem local_center_modulus (v : KPHilbert.Place F) (z : localCenter F ζ hζ v) :
    ‖(localOmega F ζ hζ v z : ℂ)‖ = Real.rpow
      (KPGlobalCenterRationalCharacter.localAbs F v (localRatio F ζ hζ v z.val))
      (1 / 6 : ℝ) := by
  obtain ⟨e, he⟩ := normal_word_exists F ζ hζ v z.val
  let y := localRatio F ζ hζ v z.val
  let g := KPLocalCover.centralInjection F ζ hζ v e *
    KPStandardLocalRootLifts.A F ζ hζ v y
  have hg : KPPGLLocalCover.coverQuotient F ζ hζ v g = z.val.val := by
    rw [he]
    change KPPGLLocalCover.coverQuotient F ζ hζ v (_ * _) = _
    rw [map_mul]
    rfl
  rw [localOmega_raw_formula F ζ hζ v z g hg]
  have hval : KPGlobalCenterRationalCharacter.localValue F ζ hζ v g =
      KPGlobalTorusFunctionData.iota F ζ hζ e *
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.sixthPower
            (Units.mk0 (KPGlobalCenterRationalCharacter.localAbs F v y)
              (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F v y)))) := by
    cases v with
    | inl w => exact KPGlobalCenterRationalCharacter.localValue_complex F ζ hζ w e y
    | inr q =>
      have hy : y ∈ CubicCharacters.cubes (KPHilbert.Completion F (Sum.inr q))ˣ := by
        exact (QuotientGroup.eq_one_iff y).mp z.property
      exact KPGlobalCenterRationalCharacter.localValue_finite_cube F ζ hζ q e ⟨y, hy⟩
  rw [hval, Units.val_mul, norm_mul]
  have hn : ‖(KPGlobalTorusFunctionData.iota F ζ hζ e : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := 3) _ (by decide)
    change ((KPGlobalTorusFunctionData.iota F ζ hζ e) ^ 3 : ℂˣ).val = 1
    rw [← map_pow, show e ^ 3 = 1 from Subtype.ext e.property, map_one]
    rfl
  rw [hn, one_mul]
  simp [KPGlobalCenterRationalCharacter.positiveComplex,
    KPGlobalCenterRationalCharacter.sixthPower, NNReal.coe_rpow,
    Real.rpow_nonneg (NNReal.coe_nonneg _) (1 / 6 : ℝ), y]
  positivity

theorem complex_local_polarization (w : InfinitePlace F) :
    ∃ P : LocalPolarization F ζ hζ (Sum.inl w), P.L = ⊤ := by
  haveI := KPGlobalCubicIdelePairing.local_complex_trivial F w
  have hAC : localPreimage F ζ hζ (Sum.inl w) ⊤ ≤ localCenter F ζ hζ (Sum.inl w) := by
    intro x hx
    exact Subsingleton.elim _ _
  let i := Subgroup.inclusion hAC
  let lambda : localPreimage F ζ hζ (Sum.inl w) ⊤ →ₜ* ℂˣ :=
    ⟨(localOmega F ζ hζ (Sum.inl w)).toMonoidHom.comp i,
      (localOmega F ζ hζ (Sum.inl w)).continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
  have hext : ∀ (b : localPreimage F ζ hζ (Sum.inl w) ⊤)
      (z : localCenter F ζ hζ (Sum.inl w)),
      b.val = z.val → lambda b = localOmega F ζ hζ (Sum.inl w) z := by
    intro b z hz
    exact congrArg (localOmega F ζ hζ (Sum.inl w)) (Subtype.ext hz)
  exact ⟨{ L := ⊤
           maximal := complex_full_maximal_isotropic F ζ hζ w
           lambda := lambda
           extends_center := hext
           modulus := modulus_of_extends_center F ζ hζ (Sum.inl w) ⊤ lambda hext
             (local_center_modulus F ζ hζ (Sum.inl w)) }, rfl⟩

 theorem finite_torus_eq (q : HeightOneSpectrum (𝓞 F)) :
    localTorus F ζ hζ (Sum.inr q) = ActualFiniteTorus.H F ζ hζ q := by
  letI : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
    KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  apply le_antisymm
  · intro g hg
    obtain ⟨y, hy⟩ := hg
    change KPLocalSmoothRepresentation.projection F ζ hζ q g ∈ KPRankOneInduction.diagonalTorus F q
    refine ⟨diagonalHom F (Sum.inr q) y, ?_, ?_, ?_⟩
    · exact congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q) hy
    · simp [diagonalHom, KubotaRankTwo.d]
    · simp [diagonalHom, KubotaRankTwo.d]
  · intro g hg
    let h : ActualFiniteTorus.H F ζ hζ q := ⟨g, hg⟩
    have hn := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 h
    change KPPGLLocalCover.projection F ζ hζ (Sum.inr q) g ∈ localOrdinaryTorus F (Sum.inr q)
    rw [show g = ActualFiniteTorus.normalWord F ζ hζ q _ _ from hn]
    refine ⟨ActualFiniteTorus.coordinate F ζ hζ q h, ?_⟩
    simp only [ActualFiniteTorus.normalWord, map_mul]
    have hp : KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
        (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (ActualFiniteTorus.sheet F ζ hζ q h)) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]
      exact ⟨_, rfl⟩
    rw [hp, one_mul]
    rfl

 def finite_torus_equiv (q : HeightOneSpectrum (𝓞 F)) :
    LocalE F ζ hζ (Sum.inr q) ≃* ActualFiniteTorus.H F ζ hζ q :=
  MulEquiv.subgroupCongr (finite_torus_eq F ζ hζ q)

private theorem finite_ratio_eq (q : HeightOneSpectrum (𝓞 F))
    (g : LocalE F ζ hζ (Sum.inr q)) :
    ActualFiniteTorus.coordinate F ζ hζ q (finite_torus_equiv F ζ hζ q g) =
      localRatio F ζ hζ (Sum.inr q) g := by
  apply Units.ext
  change (KPRankOneInduction.borelRatio F q _ : ActualFiniteTorus.K F q) = _
  rw [KPRankOneInduction.borelRatio_eq _ _ _
    (diagonalHom F (Sum.inr q) (localRatio F ζ hζ (Sum.inr q) g))]
  · simp [diagonalHom, KubotaRankTwo.d]
  · exact congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q)
      (localRatioValue_spec F ζ hζ (Sum.inr q) g)
  · simp [diagonalHom, KubotaRankTwo.d]

theorem finite_local_center_open (q : HeightOneSpectrum (𝓞 F)) :
    IsOpen (localCenter F ζ hζ (Sum.inr q) : Set (LocalE F ζ hζ (Sum.inr q))) := by
  have hc : Continuous (localRatio F ζ hζ (Sum.inr q)) := by
    have he : Continuous (finite_torus_equiv F ζ hζ q) :=
      continuous_subtype_val.subtype_mk _
    have h := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.1.comp he
    exact h.congr (finite_ratio_eq F ζ hζ q)
  obtain ⟨E, hE⟩ := LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range
    (q.adicCompletion F) 3 (by norm_num)
  letI : FiniteDimensional (q.adicCompletion F)
      (E : IntermediateField (q.adicCompletion F) (SeparableClosure (q.adicCompletion F))) := E.finiteDimensional
  letI : IsGalois (q.adicCompletion F)
      (E : IntermediateField (q.adicCompletion F) (SeparableClosure (q.adicCompletion F))) := E.isGalois
  have hopen : IsOpen (CubicCharacters.cubes (q.adicCompletion F)ˣ : Set (q.adicCompletion F)ˣ) :=
    Subgroup.isOpen_mono hE (LocalClassFieldTheory.localNormSubgroup_isOpen (q.adicCompletion F)
      (E : IntermediateField (q.adicCompletion F) (SeparableClosure (q.adicCompletion F))))
  have heq : (localCenter F ζ hζ (Sum.inr q) : Set (LocalE F ζ hζ (Sum.inr q))) =
      (localRatio F ζ hζ (Sum.inr q)) ⁻¹' (CubicCharacters.cubes (q.adicCompletion F)ˣ : Set _) := by
    ext x
    exact QuotientGroup.eq_one_iff _
  rw [heq]
  exact hopen.preimage hc

theorem local_preimage_abelian (v : KPHilbert.Place F) (L : Subgroup (LocalD F v))
    (hL : IsMaximalIsotropic F (KPGlobalCubicIdelePairing.localPairing F ζ hζ v) L) :
    ∀ x ∈ localPreimage F ζ hζ v L, ∀ y ∈ localPreimage F ζ hζ v L, Commute x y := by
  intro x hx y hy
  obtain ⟨e, he⟩ := normal_word_exists F ζ hζ v x
  obtain ⟨f, hf⟩ := normal_word_exists F ζ hζ v y
  have hxy : KPHilbert.B3 F ζ hζ v (localRatio F ζ hζ v x) (localRatio F ζ hζ v y) = 1 :=
    hL.1 (localProjection F ζ hζ v x) hx (localProjection F ζ hζ v y) hy
  have hyx : KPHilbert.B3 F ζ hζ v (localRatio F ζ hζ v y) (localRatio F ζ hζ v x) = 1 :=
    hL.1 (localProjection F ζ hζ v y) hy (localProjection F ζ hζ v x) hx
  have zcomm (z : rootsOfUnity 3 F) (a : KPPGLLocalCover.CubicPGL2 F ζ hζ v) :
      Commute (KPPGLLocalCover.centralInjection F ζ hζ v z) a :=
    (Subgroup.mem_center_iff.mp
      (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ v ⟨z, rfl⟩) a).symm
  have ac : Commute (KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v x))
      (KPPGLLocalCover.A F ζ hζ v (localRatio F ζ hζ v y)) := by
    change KPPGLLocalCover.A F ζ hζ v _ * KPPGLLocalCover.A F ζ hζ v _ = _
    simp [KPPGLLocalCover.A_mul, hxy, hyx, mul_comm]
  apply show Commute x.val y.val → Commute x y from fun h => Subtype.ext h.eq
  rw [he, hf]
  exact ((zcomm e _).mul_right (zcomm e _)).mul_left
    (((zcomm f _).symm).mul_right ac)

theorem finite_local_polarization (q : HeightOneSpectrum (𝓞 F)) :
    Nonempty (LocalPolarization F ζ hζ (Sum.inr q)) := by
  letI : IsTopologicalGroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :=
    (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.1
  letI : IsTopologicalGroup (LocalE F ζ hζ (Sum.inr q)) := by
    change IsTopologicalGroup (localTorus F ζ hζ (Sum.inr q))
    infer_instance
  obtain ⟨L, hL⟩ := local_maximal_isotropic_exists F ζ hζ (Sum.inr q)
  obtain ⟨P, hP⟩ := @local_polarization_of_open_abelian_preimage F _ _ ζ hζ (Sum.inr q) ‹IsTopologicalGroup (LocalE F ζ hζ (Sum.inr q))› L hL
    (finite_local_center_open F ζ hζ q) (local_preimage_abelian F ζ hζ (Sum.inr q) L hL)
    (local_center_modulus F ζ hζ (Sum.inr q))
  exact ⟨P⟩

theorem good_local_extension (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q) :
    ∃ P : LocalPolarization F ζ hζ (Sum.inr q), IsUnramified F ζ hζ q P := by
  letI : IsTopologicalGroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :=
    (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.1
  letI : IsTopologicalGroup (LocalE F ζ hζ (Sum.inr q)) := by
    change IsTopologicalGroup (localTorus F ζ hζ (Sum.inr q))
    infer_instance
  let L := KPGlobalCubicIdelePairing.U F (Sum.inr q)
  let A := localPreimage F ζ hζ (Sum.inr q) L
  let S : Subgroup (LocalE F ζ hζ (Sum.inr q)) :=
    A ⊓ (KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q)).comap
      (localTorus F ζ hζ (Sum.inr q)).subtype
  have hCA : localCenter F ζ hζ (Sum.inr q) ≤ A := by
    intro x hx
    change localProjection F ζ hζ (Sum.inr q) x ∈ L
    change localProjection F ζ hζ (Sum.inr q) x = 1 at hx
    rw [hx]
    exact L.one_mem
  have hL := tame_unit_maximal_isotropic F ζ hζ q hgood
  obtain ⟨lambda, hext, htrivial⟩ :=
    UnramifiedExtension.open_character_extension_trivial_on_subgroup
      (localCenter F ζ hζ (Sum.inr q)) A S hCA inf_le_left
      (finite_local_center_open F ζ hζ q)
      (local_preimage_abelian F ζ hζ (Sum.inr q) L hL)
      (localOmega F ζ hζ (Sum.inr q))
      (fun z hz => UnramifiedExtension.center_character_trivial_on_good_compact
        F ζ hζ q hgood z hz.2)
  let P : LocalPolarization F ζ hζ (Sum.inr q) :=
    { L := L
      maximal := hL
      lambda := lambda
      extends_center := hext
      modulus := modulus_of_extends_center F ζ hζ (Sum.inr q) L lambda hext
        (local_center_modulus F ζ hζ (Sum.inr q)) }
  refine ⟨P, hgood, rfl, ?_⟩
  intro b hb
  exact htrivial b ⟨b.property, hb⟩

end
end DedekindZetaZeroFree.ProductPolarization

end

section

open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarization
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology localCoverTopology

theorem compatible_local_choices_of_local_extensions
    (hcomplex : ∀ w : InfinitePlace F,
      ∃ P : LocalPolarization F ζ hζ (Sum.inl w), P.L = ⊤)
    (hbad : ∀ q : HeightOneSpectrum (𝓞 F), KPAdelicCoverRestrictedProduct.Bad F q →
      Nonempty (LocalPolarization F ζ hζ (Sum.inr q)))
    (hgood : ∀ q : HeightOneSpectrum (𝓞 F), ¬ KPAdelicCoverRestrictedProduct.Bad F q →
      ∃ P : LocalPolarization F ζ hζ (Sum.inr q), IsUnramified F ζ hζ q P) :
    Nonempty (CompatibleLocalData F ζ hζ) := by
  classical
  let complexData (w : InfinitePlace F) := (hcomplex w).choose
  let finiteData (q : HeightOneSpectrum (𝓞 F)) :
      LocalPolarization F ζ hζ (Sum.inr q) :=
    if h : KPAdelicCoverRestrictedProduct.Bad F q then (hbad q h).some
    else (hgood q h).choose
  refine ⟨{ localData := fun v => match v with
              | Sum.inl w => complexData w
              | Sum.inr q => finiteData q
            complex_full := ?_
            unramified_almost_everywhere := ?_ }⟩
  · intro w
    exact (hcomplex w).choose_spec
  · have hcof : ∀ᶠ q in Filter.cofinite, ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      exact (KPAdelicCoverRestrictedProduct.bad_finite F).compl_mem_cofinite
    filter_upwards [hcof] with q hq
    simpa only [Sum.elim_inr, finiteData, dif_neg hq] using (hgood q hq).choose_spec

theorem compatible_local_choices : Nonempty (CompatibleLocalData F ζ hζ) :=
  compatible_local_choices_of_local_extensions F ζ hζ
    (complex_local_polarization F ζ hζ)
    (fun q _ => finite_local_polarization F ζ hζ q)
    (good_local_extension F ζ hζ)

end
end DedekindZetaZeroFree.ProductPolarization

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ProductPolarizationCoordinates
section






section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarization
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology localCoverTopology

def restrictedM (P : CompatibleLocalData F ζ hζ) :
    Subgroup (KPGlobalCubicIdelePairing.RestrictedClasses F) where
  carrier := {x | ∀ v, x v ∈ (P.localData v).L}
  one_mem' := by intro v; exact (P.localData v).L.one_mem
  mul_mem' := by intro x y hx hy v; exact (P.localData v).L.mul_mem (hx v) (hy v)
  inv_mem' := by intro x hx v; exact (P.localData v).L.inv_mem (hx v)

def M (P : CompatibleLocalData F ζ hζ) : Subgroup (D F) :=
  (restrictedM F ζ hζ P).comap (KPGlobalCubicIdelePairing.classComparison F)

def pD : E F ζ hζ →* D F :=
  (QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCenterRationalCharacter.Ideles F))).comp
    (KPGlobalTorusFunctionData.p F ζ hζ)

def B (P : CompatibleLocalData F ζ hζ) : Subgroup (E F ζ hζ) :=
  (M F ζ hζ P).comap (pD F ζ hζ)

def J (P : CompatibleLocalData F ζ hζ) : Subgroup (D F) :=
  KPGlobalPrincipalCubicLagrangian.A F ⊓ M F ζ hζ P

def rawB (P : CompatibleLocalData F ζ hζ) :
    Subgroup (KPGlobalCenterRationalCharacter.Raw F ζ hζ) :=
  ((B F ζ hζ P).map (E F ζ hζ).subtype).comap
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

 theorem diagonal_formula (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
    KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.torusRatio F t) = t.val := by
  let A := Classical.choose t.property
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = t.val ∧
      A 1 0 = 0 ∧ A 0 1 = 0 := Classical.choose_spec t.property
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).1.unit
  let w := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).2.unit
  have hu : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := IsUnit.unit_spec _
  have hw : (w : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := IsUnit.unit_spec _
  have heq : A = KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hu, hA.2.1, hA.2.2]
    exact hw.symm
  change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹)) = t.val
  rw [← hA.1, heq]
  have hs : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  rw [(QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).map_mul, hs, mul_one]
 def torusPullbackBridge : E F ζ hζ →* KPGlobalCubicIdelePairing.E F ζ hζ where
  toFun e := ⟨(e.val, KPGlobalTorusFunctionData.p F ζ hζ e),
    (diagonal_formula F ⟨_, e.property⟩).symm⟩
  map_one' := by apply Subtype.ext; exact Prod.ext rfl (map_one _)
  map_mul' x y := by apply Subtype.ext; exact Prod.ext rfl (map_mul _ _ _)

private theorem torusPullbackBridge_injective :
    Function.Injective (torusPullbackBridge F ζ hζ) := by
  intro x y h
  exact Subtype.ext (congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1) h)

private theorem commute_iff_beta (x y : E F ζ hζ) :
    Commute x y ↔ KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (pD F ζ hζ x) (pD F ζ hζ y) = 1 := by
  have h := KPGlobalCubicIdelePairing.commutator_annihilators F ζ hζ
    (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y)
  constructor
  · intro hc
    exact h.mp (hc.map (torusPullbackBridge F ζ hζ))
  · intro hb
    apply torusPullbackBridge_injective F ζ hζ
    simpa only [map_mul] using (h.mpr hb).eq

 def baseEval (v : KPHilbert.Place F) :
    KPAdelicCoverRestrictedProduct.AdelicPGL2 F →* KPPGLLocalCover.LocalPGL2 F v :=
  QuotientGroup.lift _ ((KPPGLLocalCover.baseQuotient F v).comp
    (KPAdelicCoverRestrictedProduct.matrixEval F v)) (by
      rintro a ⟨w, rfl⟩
      change KPPGLLocalCover.baseQuotient F v
        (KPAdelicCoverRestrictedProduct.matrixEval F v (Matrix.GeneralLinearGroup.scalar (Fin 2) w)) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨KPGlobalCubicIdelePairing.ideleEval F v w, ?_⟩
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [KPScalarSplitCentral.scalarMatrix, KPAdelicCoverRestrictedProduct.matrixEval,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, KPGlobalCubicIdelePairing.ideleEval])
 theorem eval_diagonal (v : KPHilbert.Place F) (y : KPGlobalCubicIdelePairing.Ideles F) :
    baseEval F v (KPGlobalCubicIdelePairing.diagonalPGL F y) =
      KPPGLLocalCover.baseQuotient F v (diagonalHom F v (KPGlobalCubicIdelePairing.ideleEval F v y)) := by
  change KPPGLLocalCover.baseQuotient F v
    (KPAdelicCoverRestrictedProduct.matrixEval F v (KPGlobalCubicIdelePairing.diagonalHom F y)) = _
  apply congrArg (KPPGLLocalCover.baseQuotient F v)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPAdelicCoverRestrictedProduct.matrixEval, KPGlobalCubicIdelePairing.diagonalHom,
      KPGlobalCubicIdelePairing.diagonalMatrix, diagonalHom, KubotaRankTwo.coe_d,
      KPGlobalCubicIdelePairing.ideleEval]
private theorem raw_local (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    ∃ b : localPreimage F ζ hζ v (P.localData v).L,
      b.val.val = KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) := by
  obtain ⟨b, hb, he⟩ := x.property
  let e : E F ζ hζ := b
  have hproj : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ b.val =
      KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.p F ζ hζ e) :=
    (diagonal_formula F ⟨_, b.property⟩).symm
  have he' : b.val = KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) := he
  have hlocal : KPPGLLocalCover.projection F ζ hζ v
      (KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v)) =
      KPPGLLocalCover.baseQuotient F v (diagonalHom F v
        (KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e))) := by
    have h := congrArg (baseEval F v) hproj
    rw [he'] at h
    rw [eval_diagonal] at h
    change KPPGLLocalCover.baseQuotient F v
      (KPAdelicCoverRestrictedProduct.matrixEval F v
        (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x.val)) = _ at h
    rw [KPAdelicCoverRestrictedProduct.restrictedProjection_eval] at h
    exact h
  let g : LocalE F ζ hζ v := ⟨KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v),
    ⟨KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e), hlocal.symm⟩⟩
  have hratio : localRatio F ζ hζ v g =
      KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e) :=
    (localRatioValue_eq F ζ hζ v hlocal.symm).symm
  refine ⟨⟨g, ?_⟩, rfl⟩
  change KPGlobalCubicIdelePairing.localClass F v (localRatio F ζ hζ v g) ∈ (P.localData v).L
  rw [hratio]
  exact hb v

private theorem diagonal_injective :
    Function.Injective (KPGlobalCubicIdelePairing.diagonalPGL F) := by
  intro y y' h
  change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F y) =
    QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F y') at h
  rw [QuotientGroup.mk'_eq_mk'] at h
  obtain ⟨z, hzN, hz⟩ := h
  obtain ⟨w, hw⟩ := hzN
  have key : KPGlobalCubicIdelePairing.diagonalHom F y *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w =
      KPGlobalCubicIdelePairing.diagonalHom F y' := by
    rw [hw]; exact hz
  have h11 := congrArg (fun g : KPAdelicCoverRestrictedProduct.AdelicGL2 F =>
    (g : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 1 1) key
  have h00 := congrArg (fun g : KPAdelicCoverRestrictedProduct.AdelicGL2 F =>
    (g : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 0 0) key
  simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.mul_apply, Fin.sum_univ_two] at h11 h00
  have hw1 : w = 1 := h11
  subst hw1
  exact Units.ext (by simpa using h00)

private theorem pD_surjective : Function.Surjective (pD F ζ hζ) := by
  intro d
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
    (CubicCharacters.cubes (KPGlobalCenterRationalCharacter.Ideles F)) d
  obtain ⟨g, hg⟩ := KPAdelicCoverRestrictedProduct.pglProjection_surjective F ζ hζ
    (KPGlobalCubicIdelePairing.diagonalPGL F y)
  have ht : g ∈ KPGlobalTorusFunctionData.torus F ζ hζ := by
    refine ⟨KPGlobalCubicIdelePairing.diagonalHom F y, hg.symm, ?_, ?_⟩
    · simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
    · simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
  let e : E F ζ hζ := ⟨g, ht⟩
  have hp : KPGlobalTorusFunctionData.p F ζ hζ e = y := by
    apply diagonal_injective F
    exact (diagonal_formula F ⟨_, e.property⟩).trans hg
  refine ⟨e, ?_⟩
  change QuotientGroup.mk' _ (KPGlobalTorusFunctionData.p F ζ hζ e) = _
  rw [hp]

 def localPairingHom (v : KPHilbert.Place F) :
    LocalD F v →* (LocalD F v →* rootsOfUnity 3 F) where
  toFun x :=
    { toFun := KPGlobalCubicIdelePairing.localPairing F ζ hζ v x
      map_one' := by
        induction x using QuotientGroup.induction_on with
        | H x =>
          change KPGlobalCubicIdelePairing.localPairing F ζ hζ v
            (KPGlobalCubicIdelePairing.localClass F v x) 1 = 1
          rw [← map_one (KPGlobalCubicIdelePairing.localClass F v),
            KPGlobalCubicIdelePairing.localPairing_representatives]
          simpa only [one_pow] using ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 x 1).2
      map_mul' y z := by
        induction x using QuotientGroup.induction_on with
        | H x =>
          induction y using QuotientGroup.induction_on with
          | H y =>
            induction z using QuotientGroup.induction_on with
            | H z => exact (KPHilbert.B3_laws F ζ hζ v).2.1 x y z }
  map_one' := by
    apply MonoidHom.ext
    intro y
    induction y using QuotientGroup.induction_on with
    | H y =>
      change KPGlobalCubicIdelePairing.localPairing F ζ hζ v 1
        (KPGlobalCubicIdelePairing.localClass F v y) = 1
      rw [← map_one (KPGlobalCubicIdelePairing.localClass F v),
        KPGlobalCubicIdelePairing.localPairing_representatives]
      simpa only [one_pow] using ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 1 y).1
  map_mul' x y := by
    apply MonoidHom.ext
    intro z
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        induction z using QuotientGroup.induction_on with
        | H z => exact (KPHilbert.B3_laws F ζ hζ v).1 x y z

private theorem maximal_mem_of_annihilates {G : Type*} [CommGroup G]
    (b : G →* (G →* rootsOfUnity 3 F)) (halt : ∀ x, b x x = 1)
    (L : Subgroup G) (hL : IsMaximalIsotropic F (fun x y => b x y) L)
    (x : G) (hx : ∀ l ∈ L, b x l = 1) : x ∈ L := by
  have hswap (u v : G) : b v u = (b u v)⁻¹ := by
    have h := halt (v * u)
    simp only [map_mul, MonoidHom.mul_apply, halt, one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hxl (l : G) (hl : l ∈ L) (n : ℤ) : b (x ^ n) l = 1 := by
    simp only [map_zpow, MonoidHom.zpow_apply, hx l hl, one_zpow]
  have hlx (l : G) (hl : l ∈ L) (n : ℤ) : b l (x ^ n) = 1 := by
    rw [hswap, hxl l hl n, inv_one]
  have hxx (n p : ℤ) : b (x ^ n) (x ^ p) = 1 := by
    simp only [map_zpow, MonoidHom.zpow_apply, halt, one_zpow]
  have hiso : ∀ u ∈ L ⊔ Subgroup.zpowers x, ∀ v ∈ L ⊔ Subgroup.zpowers x,
      b u v = 1 := by
    intro u hu v hv
    obtain ⟨l, hl, u', hu', rfl⟩ := Subgroup.mem_sup.mp hu
    obtain ⟨m, hm, v', hv', rfl⟩ := Subgroup.mem_sup.mp hv
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu'
    obtain ⟨p, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv'
    simp only [map_mul, MonoidHom.mul_apply, hL.1 l hl m hm,
      hlx l hl p, hxl m hm n, hxx n p, mul_one, one_mul]
  have heq := hL.2 _ le_sup_left hiso
  rw [← heq]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)

private theorem product_maximal_isotropic (P : CompatibleLocalData F ζ hζ) :
    IsMaximalIsotropic F (KPGlobalCubicIdelePairing.beta3 F ζ hζ) (M F ζ hζ P) := by
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    change (∏ᶠ v, KPGlobalCubicIdelePairing.localPairing F ζ hζ v
      (KPGlobalCubicIdelePairing.classComparison F x v)
      (KPGlobalCubicIdelePairing.classComparison F y v)) = 1
    have h : ∀ v, KPGlobalCubicIdelePairing.localPairing F ζ hζ v
        (KPGlobalCubicIdelePairing.classComparison F x v)
        (KPGlobalCubicIdelePairing.classComparison F y v) = 1 := by
      intro v
      exact (P.localData v).maximal.1 _ (hx v) _ (hy v)
    simp only [h, finprod_one]
  · intro N hMN hN
    apply le_antisymm _ hMN
    intro x hx
    change ∀ v, KPGlobalCubicIdelePairing.classComparison F x v ∈ (P.localData v).L
    intro v
    apply maximal_mem_of_annihilates F (localPairingHom F ζ hζ v) ?_
      (P.localData v).L (P.localData v).maximal
    · intro l hl
      let t : KPGlobalCubicIdelePairing.RestrictedClasses F :=
        RestrictedProduct.mulSingle (KPGlobalCubicIdelePairing.U F) v l
      obtain ⟨y, hy⟩ := e.surjective t
      have hy' : KPGlobalCubicIdelePairing.classComparison F y = t := (he y).symm.trans hy
      have hym : y ∈ M F ζ hζ P := by
        change ∀ w, KPGlobalCubicIdelePairing.classComparison F y w ∈ (P.localData w).L
        intro w
        rw [hy']
        by_cases hw : w = v
        · subst w
          simpa only [t, RestrictedProduct.mulSingle_eq_same] using hl
        · simpa only [t, RestrictedProduct.mulSingle_eq_of_ne _ _ hw] using (P.localData w).L.one_mem
      have hxy := hN x hx y (hMN hym)
      change (∏ᶠ w, KPGlobalCubicIdelePairing.localPairing F ζ hζ w
        (KPGlobalCubicIdelePairing.classComparison F x w)
        (KPGlobalCubicIdelePairing.classComparison F y w)) = 1 at hxy
      rw [hy', finprod_eq_single _ v] at hxy
      · change KPGlobalCubicIdelePairing.localPairing F ζ hζ v
          (KPGlobalCubicIdelePairing.classComparison F x v) l = 1
        simpa only [t, RestrictedProduct.mulSingle_eq_same] using hxy
      · intro w hw
        rw [show t w = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
        exact (localPairingHom F ζ hζ w _).map_one
    · intro z
      induction z using QuotientGroup.induction_on with
      | H z => exact ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 z).1

theorem product_polarization (P : CompatibleLocalData F ζ hζ) :
    KPLocalPolarization.IsMaximalAbelian (B F ζ hζ P) ∧
    ∀ (x : rawB F ζ hζ P) (v : KPHilbert.Place F),
      ∃ b : localPreimage F ζ hζ v (P.localData v).L,
        b.val.val = KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) := by
  refine ⟨?_, fun x v => raw_local F ζ hζ P x v⟩
  have hM := product_maximal_isotropic F ζ hζ P
  refine ⟨fun x hx y hy => (commute_iff_beta F ζ hζ x y).mpr
    (hM.1 _ hx _ hy), ?_⟩
  intro N hBN hN
  have hNM : N.map (pD F ζ hζ) = M F ζ hζ P := by
    apply hM.2
    · intro d hd
      obtain ⟨x, rfl⟩ := pD_surjective F ζ hζ d
      exact Subgroup.mem_map.mpr ⟨x, hBN hd, rfl⟩
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hy
      exact (commute_iff_beta F ζ hζ u v).mp (hN u hu v hv)
  apply le_antisymm _ hBN
  intro x hx
  change pD F ζ hζ x ∈ M F ζ hζ P
  rw [← hNM]
  exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

theorem raw_coordinate_mem (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    ∃ b : localPreimage F ζ hζ v (P.localData v).L,
      b.val.val = KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) :=
  raw_local F ζ hζ P x v

end
end DedekindZetaZeroFree.ProductPolarization

end

section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarization
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology localCoverTopology

structure FiniteAdjustment (P : CompatibleLocalData F ζ hζ) where
  S : Finset (HeightOneSpectrum (𝓞 F))
  chi : ∀ v : KPHilbert.Place F, (P.localData v).L →ₜ* ℂˣ
  unitary : ∀ v (x : (P.localData v).L), ‖(chi v x : ℂ)‖ = 1
  complex_unchanged : ∀ w : InfinitePlace F, chi (Sum.inl w) = 1
  outside_unchanged : ∀ q, q ∉ S → chi (Sum.inr q) = 1

def adjustedLocalValue (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (v : KPHilbert.Place F)
    (b : localPreimage F ζ hζ v (P.localData v).L) : ℂˣ :=
  (P.localData v).lambda b * T.chi v ⟨localProjection F ζ hζ v b.val, b.property⟩

def rawCoordinate (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    localPreimage F ζ hζ v (P.localData v).L :=
  Classical.choose (raw_coordinate_mem F ζ hζ P x v)

def rawProduct (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P) : ℂˣ :=
  ∏ᶠ v, adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v)

def rawProjection (P : CompatibleLocalData F ζ hζ) : rawB F ζ hζ P → B F ζ hζ P :=
  fun x =>
    let h := Subgroup.mem_map.mp x.property
    ⟨⟨KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val),
      by obtain ⟨b, hb, he⟩ := h; exact he ▸ b.property⟩,
      by
        obtain ⟨b, hb, he⟩ := h
        convert hb using 1
        exact Subtype.ext he.symm⟩

set_option maxHeartbeats 500000

 instance local_group (v : KPHilbert.Place F) :
    IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
  | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2
 instance adelic_group :
    IsTopologicalGroup (KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.1
 instance compact_open_fact : Fact (∀ v, IsOpen
    (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) :=
  ⟨KPAdelicCoverRestrictedProduct.compact_open F ζ hζ⟩

 def flatten (P : CompatibleLocalData F ζ hζ) :
    ((B F ζ hζ P).map (E F ζ hζ).subtype) ≃ₜ B F ζ hζ P where
  toFun x :=
    ⟨⟨x.val, by obtain ⟨b, hb, he⟩ := x.property; exact he ▸ b.property⟩,
      by
        obtain ⟨b, hb, he⟩ := x.property
        have he' : (⟨x.val, by obtain ⟨b, hb, he⟩ := x.property; exact he ▸ b.property⟩ : E F ζ hζ) = b :=
          Subtype.ext (show b.val = x.val from he).symm
        exact he' ▸ hb⟩
  invFun x := ⟨x.val.val, Subgroup.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

private theorem projection_quotient (P : CompatibleLocalData F ζ hζ) :
    Topology.IsQuotientMap (rawProjection F ζ hζ P) := by
  have hq : IsOpenQuotientMap
      ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ) ∘
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)) :=
    QuotientGroup.isOpenQuotientMap_mk.comp QuotientGroup.isOpenQuotientMap_mk
  exact ((flatten F ζ hζ P).isQuotientMap.comp
    (hq.restrictPreimage ((B F ζ hζ P).map (E F ζ hζ).subtype : Set _)).isQuotientMap)

private theorem coordinate_continuous (P : CompatibleLocalData F ζ hζ)
    (v : KPHilbert.Place F) : Continuous (fun x : rawB F ζ hζ P => rawCoordinate F ζ hζ P x v) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have he : (fun x : rawB F ζ hζ P => (rawCoordinate F ζ hζ P x v).val.val) =
      fun x => KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) := by
    funext x
    exact Classical.choose_spec (raw_coordinate_mem F ζ hζ P x v)
  change Continuous (fun x : rawB F ζ hζ P => (rawCoordinate F ζ hζ P x v).val.val)
  rw [he]
  exact QuotientGroup.continuous_mk.comp ((RestrictedProduct.continuous_eval v).comp continuous_subtype_val)

private theorem matrix_ratio (P : CompatibleLocalData F ζ hζ) (x : rawB F ζ hζ P)
    (v : KPHilbert.Place F) :
    ∃ z : (KPHilbert.Completion F v)ˣ,
      diagonalHom F v (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val) *
        KPScalarSplitCentral.scalarMatrix F v z = KPLocalCover.projection F ζ hζ v (x.val v) := by
  have h := localRatioValue_spec F ζ hζ v (rawCoordinate F ζ hζ P x v).val
  rw [show (rawCoordinate F ζ hζ P x v).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) from
      Classical.choose_spec (raw_coordinate_mem F ζ hζ P x v),
    KPPGLLocalCover.projection_coverQuotient] at h
  rw [KPPGLLocalCover.baseQuotient, QuotientGroup.mk'_eq_mk'] at h
  obtain ⟨s, ⟨z, hz⟩, hs⟩ := h
  exact ⟨z, hz ▸ hs⟩
private theorem ratio_raw_formula (P : CompatibleLocalData F ζ hζ) (x : rawB F ζ hζ P)
    (v : KPHilbert.Place F) :
    (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val : KPHilbert.Completion F v) =
      (x.val v).g 0 0 / (x.val v).g 1 1 := by
  obtain ⟨z, hz⟩ := matrix_ratio F ζ hζ P x v
  have h00 := congrArg (fun g : KPLocalCover.LocalGL2 F v =>
    (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0) hz
  have h11 := congrArg (fun g : KPLocalCover.LocalGL2 F v =>
    (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) hz
  rw [Matrix.GeneralLinearGroup.coe_mul, show diagonalHom F v = diagonalHom F v from rfl,
    show diagonalHom F v (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val) =
      KubotaRankTwo.d (KPHilbert.Completion F v) (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val) 1 from rfl,
    KubotaRankTwo.coe_d, Matrix.GeneralLinearGroup.coe_scalar] at h00 h11
  simp [Matrix.mul_apply, Matrix.scalar, KPLocalCover.projection] at h00 h11
  change (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val : KPHilbert.Completion F v) * z = (x.val v).g 0 0 at h00
  change (z : KPHilbert.Completion F v) = (x.val v).g 1 1 at h11
  rw [← h00, ← h11]
  exact (mul_div_cancel_right₀ _ (Units.ne_zero z)).symm

private theorem ratio_raw_continuous (P : CompatibleLocalData F ζ hζ)
    (v : KPHilbert.Place F) : Continuous
      (fun x : rawB F ζ hζ P => localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val) := by
  letI : ContinuousInv₀ (KPHilbert.Completion F v) := by cases v <;> infer_instance
  have hp : Continuous (KPLocalCover.projection F ζ hζ v) := by
    cases v with
    | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.2.1.continuous
    | inr q => exact (KPLocalChartTopology.finite_projection F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1.continuous
  letI : ContinuousMul (KPHilbert.Completion F v) := by cases v <;> infer_instance
  have hv : Continuous (fun g : KPLocalCover.LocalGL2 F v =>
      (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v))) := Units.continuous_val
  have hc (i j : Fin 2) : Continuous (fun x : rawB F ζ hζ P => (x.val v).g i j) :=
    (continuous_apply_apply i j).comp (hv.comp
      (hp.comp ((RestrictedProduct.continuous_eval v).comp continuous_subtype_val)))
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  have he : (fun x : rawB F ζ hζ P =>
      (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val : KPHilbert.Completion F v)) =
      fun x => (x.val v).g 0 0 / (x.val v).g 1 1 :=
    funext (fun x => ratio_raw_formula F ζ hζ P x v)
  change Continuous (fun x : rawB F ζ hζ P =>
      (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val : KPHilbert.Completion F v))
  rw [he]
  refine (hc 0 0).div (hc 1 1) fun x => ?_
  obtain ⟨z, hz⟩ := matrix_ratio F ζ hζ P x v
  have h11 := congrArg (fun g : KPLocalCover.LocalGL2 F v =>
    (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) hz
  rw [Matrix.GeneralLinearGroup.coe_mul,
    show diagonalHom F v (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val) =
      KubotaRankTwo.d (KPHilbert.Completion F v) (localRatio F ζ hζ v (rawCoordinate F ζ hζ P x v).val) 1 from rfl,
    KubotaRankTwo.coe_d, Matrix.GeneralLinearGroup.coe_scalar] at h11
  simp [Matrix.mul_apply, Matrix.scalar, KPLocalCover.projection] at h11
  change (z : KPHilbert.Completion F v) = (x.val v).g 1 1 at h11
  rw [← h11]
  exact Units.ne_zero z

private theorem adjusted_raw_continuous (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (v : KPHilbert.Place F) : Continuous
      (fun x : rawB F ζ hζ P => adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v)) := by
  apply ((P.localData v).lambda.continuous.comp (coordinate_continuous F ζ hζ P v)).mul
  apply (T.chi v).continuous.comp
  apply Continuous.subtype_mk
  exact QuotientGroup.continuous_mk.comp (ratio_raw_continuous F ζ hζ P v)
private theorem good_value_one (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (q : HeightOneSpectrum (𝓞 F))
    (hq : IsUnramified F ζ hζ q (P.localData (Sum.inr q))) (hS : q ∉ T.S)
    (x : rawB F ζ hζ P) (hx : x.val (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inr q)) :
    adjustedLocalValue F ζ hζ P T (Sum.inr q) (rawCoordinate F ζ hζ P x (Sum.inr q)) = 1 := by
  have hb : (rawCoordinate F ζ hζ P x (Sum.inr q)).val.val ∈
      KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q) := by
    rw [show (rawCoordinate F ζ hζ P x (Sum.inr q)).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x.val (Sum.inr q)) from
      Classical.choose_spec (raw_coordinate_mem F ζ hζ P x (Sum.inr q))]
    exact Subgroup.mem_map.mpr ⟨_, hx, rfl⟩
  simp only [adjustedLocalValue, hq.2.2 _ hb, T.outside_unchanged q hS]
  simp

private theorem adjusted_locallyFinite (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : LocallyFinite (fun v =>
      Function.mulSupport (fun x : rawB F ζ hζ P => adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v))) := by
  have hb : {q | ¬ IsUnramified F ζ hζ q (P.localData (Sum.inr q))}.Finite :=
    Filter.eventually_cofinite.mp P.unramified_almost_everywhere
  let exc : Set (KPHilbert.Place F) := Set.range Sum.inl ∪
    Sum.inr '' ({q | ¬ IsUnramified F ζ hζ q (P.localData (Sum.inr q))} ∪ (T.S : Set _))
  have hexc : exc.Finite := (Set.finite_range Sum.inl).union
    ((hb.union T.S.finite_toSet).image Sum.inr)
  intro x
  let U : Set (rawB F ζ hζ P) := {y | ∀ v,
    x.val v ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ v →
      y.val v ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ v}
  have hU : IsOpen U := (RestrictedProduct.isOpen_forall_imp_mem
    (KPAdelicCoverRestrictedProduct.compact_open F ζ hζ)).preimage continuous_subtype_val
  refine ⟨U, hU.mem_nhds (fun _ h => h), ?_⟩
  apply (hexc.union (Filter.eventually_cofinite.mp x.val.property)).subset
  intro v hv
  by_contra hn
  have hnexc : v ∉ exc := fun h => hn (Or.inl h)
  have hx : x.val v ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ v :=
    not_not.mp (fun h => hn (Or.inr h))
  obtain ⟨y, hyv, hyU⟩ := hv
  change adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P y v) ≠ 1 at hyv
  cases v with
  | inl w => exact hnexc (Or.inl ⟨w, rfl⟩)
  | inr q =>
    have hq : IsUnramified F ζ hζ q (P.localData (Sum.inr q)) :=
      not_not.mp (fun h => hnexc (Or.inr ⟨q, Or.inl h, rfl⟩))
    have hS : q ∉ T.S := fun h => hnexc (Or.inr ⟨q, Or.inr h, rfl⟩)
    exact hyv (good_value_one F ζ hζ P T q hq hS y (hyU _ hx))

theorem product_topology (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) :
    Continuous (rawProduct F ζ hζ P T) ∧
      Topology.IsQuotientMap (rawProjection F ζ hζ P) := by
  exact ⟨continuous_finprod (adjusted_raw_continuous F ζ hζ P T)
      (adjusted_locallyFinite F ζ hζ P T), projection_quotient F ζ hζ P⟩

end
end DedekindZetaZeroFree.ProductPolarization

end

section
open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarization
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology localCoverTopology
private theorem rawCoordinate_val (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    (rawCoordinate F ζ hζ P x v).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) :=
  Classical.choose_spec (raw_coordinate_mem F ζ hζ P x v)
private theorem rawProduct_finiteSupport (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P) :
    Function.HasFiniteMulSupport
      (fun v => adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v)) := by
  have hx : ∀ᶠ q in Filter.cofinite,
      x.val (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inr q) :=
    Filter.eventually_cofinite.mpr
      ((Filter.eventually_cofinite.mp x.val.property).preimage Sum.inr_injective.injOn)
  have hS : ∀ᶠ q in Filter.cofinite, q ∉ T.S := by
    apply Filter.eventually_cofinite.mpr
    simpa using T.S.finite_toSet
  have hg : ∀ᶠ q in Filter.cofinite,
      adjustedLocalValue F ζ hζ P T (Sum.inr q) (rawCoordinate F ζ hζ P x (Sum.inr q)) = 1 := by
    filter_upwards [hx, P.unramified_almost_everywhere, hS] with q hq hu hS
    simp only [adjustedLocalValue, T.outside_unchanged q hS]
    change (P.localData (Sum.inr q)).lambda (rawCoordinate F ζ hζ P x (Sum.inr q)) * 1 = 1
    rw [mul_one]
    apply hu.2.2
    rw [rawCoordinate_val]
    exact Subgroup.mem_map.mpr ⟨x.val (Sum.inr q), hq, rfl⟩
  have hf := Filter.eventually_cofinite.mp hg
  apply Set.Finite.subset ((Set.finite_range (Sum.inl : InfinitePlace F → KPHilbert.Place F)).union
    (hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)))
  intro v hv
  cases v with
  | inl w => exact Or.inl ⟨w, rfl⟩
  | inr q => exact Or.inr ⟨q, hv, rfl⟩
private theorem localMatrix_diagonal (v : KPHilbert.Place F)
    (b : LocalE F ζ hζ v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hg : KPPGLLocalCover.coverQuotient F ζ hζ v g = b.val) :
    g.g 1 0 = 0 ∧ g.g 0 1 = 0 := by
  have h := localRatioValue_spec F ζ hζ v b
  rw [← hg, KPPGLLocalCover.projection_coverQuotient] at h
  change QuotientGroup.mk' (KPPGLLocalCover.scalarSubgroup F v)
    (diagonalHom F v (localRatioValue F ζ hζ v b)) =
      QuotientGroup.mk' (KPPGLLocalCover.scalarSubgroup F v) g.g at h
  rw [QuotientGroup.mk'_eq_mk'] at h
  obtain ⟨z, ⟨u, rfl⟩, hz⟩ := h
  have h10 := congrArg (fun a : KPLocalCover.LocalGL2 F v => (a : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 0) hz
  have h01 := congrArg (fun a : KPLocalCover.LocalGL2 F v => (a : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 1) hz
  constructor
  · simpa [diagonalHom, Matrix.mul_apply, Fin.sum_univ_two, KPScalarSplitCentral.scalarMatrix] using h10.symm
  · simpa [diagonalHom, Matrix.mul_apply, Fin.sum_univ_two, KPScalarSplitCentral.scalarMatrix] using h01.symm
private theorem single_mem_E (v : KPHilbert.Place F)
    (b : LocalE F ζ hζ v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hg : KPPGLLocalCover.coverQuotient F ζ hζ v g = b.val) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v g) ∈ E F ζ hζ := by
  obtain ⟨h10,h01⟩ := localMatrix_diagonal F ζ hζ v b g hg
  have hoff (i j : Fin 2) (hij : i ≠ j) :
      KPAdelicCoverRestrictedProduct.projection F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v g) i j = 0 := by
    have hgij : g.g i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all
    apply Prod.ext
    · funext w
      have he := KPAdelicCoverRestrictedProduct.projection_localInjection F ζ hζ v (Sum.inl w) g
      have hcoeff := congrArg (fun A : KPLocalCover.LocalGL2 F (Sum.inl w) =>
        (A : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w))) i j) he
      change (KPAdelicCoverRestrictedProduct.projection F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v g) i j).1 w =
        (Pi.mulSingle v g (Sum.inl w)).g i j at hcoeff
      change _ = (0 : KPHilbert.Completion F (Sum.inl w))
      rw [hcoeff]
      by_cases hv : v = Sum.inl w
      · subst v; simpa using hgij
      · simp [Pi.mulSingle_eq_of_ne (Ne.symm hv), hij]
    · apply Subtype.ext
      funext q
      have he := KPAdelicCoverRestrictedProduct.projection_localInjection F ζ hζ v (Sum.inr q) g
      have hcoeff := congrArg (fun A : KPLocalCover.LocalGL2 F (Sum.inr q) =>
        (A : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inr q))) i j) he
      change (KPAdelicCoverRestrictedProduct.projection F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v g) i j).2 q =
        (Pi.mulSingle v g (Sum.inr q)).g i j at hcoeff
      change _ = (0 : KPHilbert.Completion F (Sum.inr q))
      refine hcoeff.trans ?_
      by_cases hv : v = Sum.inr q
      · subst v; simpa using hgij
      · simp [Pi.mulSingle_eq_of_ne (Ne.symm hv), hij]
  exact ⟨KPAdelicCoverRestrictedProduct.projection F ζ hζ
    (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v g), rfl,
    hoff 1 0 (by decide), hoff 0 1 (by decide)⟩
open scoped commutatorElement
private theorem raw_commutator_single (x : KPGlobalCenterRationalCharacter.Raw F ζ hζ)
    (v : KPHilbert.Place F) (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
    ⁅x, KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ v g⁆ =
      KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ v ⁅x v, g⁆ := by
  ext w
  change ⁅x w, Pi.mulSingle v g w⁆ = Pi.mulSingle v ⁅x v, g⁆ w
  by_cases hv : v = w
  · subst w; simp
  · simp [Pi.mulSingle_eq_of_ne (Ne.symm hv)]
private theorem raw_local_center (P : CompatibleLocalData F ζ hζ)
    (z : KPGlobalCenterRationalCharacter.Z F ζ hζ)
    (x : rawB F ζ hζ P)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = z.val.val)
    (v : KPHilbert.Place F) :
    (rawCoordinate F ζ hζ P x v).val ∈ localCenter F ζ hζ v := by
  rw [(local_center_character F ζ hζ v).1]
  apply Subgroup.mem_center_iff.mpr
  intro b
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective
    (KPPGLLocalCover.splitScalarSubgroup F ζ hζ v) b.val
  have hg' : KPPGLLocalCover.coverQuotient F ζ hζ v g = b.val := hg
  let t : E F ζ hζ := ⟨KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v g),
    single_mem_E F ζ hζ v b g hg'⟩
  have hc : ⁅KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val), t.val⁆ = 1 := by
    rw [hx]
    exact commutatorElement_eq_one_iff_commute.mpr
      ((show Commute z.val t from (Subgroup.mem_center_iff.mp z.property t).symm).map (E F ζ hζ).subtype)
  obtain ⟨j, hj, _, hjformula⟩ := KPAdelicCoverRestrictedProduct.local_pgl_injection F ζ hζ v
  apply commutatorElement_eq_one_iff_commute.mp
  apply Subtype.ext
  change ⁅b.val, (rawCoordinate F ζ hζ P x v).val.val⁆ = 1
  apply hj
  rw [map_one]
  rw [hg'.symm, rawCoordinate_val, ← map_commutatorElement]
  rw [hjformula]
  have hh := raw_commutator_single F ζ hζ x.val v g
  have hmap := congrArg (fun y => KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ y)) hh
  change ⁅KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val), t.val⁆ =
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v ⁅x.val v, g⁆) at hmap
  have hraw : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ v ⁅x.val v, g⁆) = 1 :=
    hmap.symm.trans hc
  rw [← commutatorElement_inv, map_inv, map_inv, hraw, inv_one]
private theorem B_raw_lift (P : CompatibleLocalData F ζ hζ) (b : B F ζ hζ P) :
    ∃ x : rawB F ζ hζ P, KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val := by
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) b.val.val
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.M F ζ hζ) y
  have h : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) = b.val.val :=
    (congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ) hx).trans hy
  refine ⟨⟨x, ?_⟩, h⟩
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) ∈
      (B F ζ hζ P).map (E F ζ hζ).subtype
  rw [h]
  exact Subgroup.mem_map.mpr ⟨b.val, b.property, rfl⟩
private theorem center_values (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (lam : B F ζ hζ P → ℂˣ)
    (hlam : ∀ (b : B F ζ hζ P) (x : rawB F ζ hζ P),
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val →
      lam b = rawProduct F ζ hζ P T x)
    (b : B F ζ hζ P) (z : KPGlobalCenterRationalCharacter.Z F ζ hζ)
    (hz : b.val = z.val) : lam b = KPGlobalCenterRationalCharacter.omegaA F ζ hζ z := by
  obtain ⟨x,hx⟩ := B_raw_lift F ζ hζ P b
  have hxz := hx.trans (congrArg Subtype.val hz)
  let xc : KPGlobalCenterRationalCharacter.rawCenter F ζ hζ := ⟨x.val, by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) ∈
        (KPGlobalCenterRationalCharacter.Z F ζ hζ).map (E F ζ hζ).subtype
    rw [hxz]
    exact Subgroup.mem_map.mpr ⟨z.val, z.property, rfl⟩⟩
  rw [hlam b x hx, KPGlobalCenterRationalCharacter.omegaA_raw_formula F ζ hζ z xc hxz]
  apply finprod_congr
  intro v
  let c : localCenter F ζ hζ v :=
    ⟨(rawCoordinate F ζ hζ P x v).val, raw_local_center F ζ hζ P z x hxz v⟩
  have hc : localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val = 1 := c.property
  have he : (⟨localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val,
      (rawCoordinate F ζ hζ P x v).property⟩ : (P.localData v).L) = 1 := Subtype.ext hc
  unfold adjustedLocalValue
  rw [he, map_one, mul_one, (P.localData v).extends_center _ c rfl]
  exact localOmega_raw_formula F ζ hζ v c (x.val v) (rawCoordinate_val F ζ hζ P x v).symm
private theorem ordinaryTorus_commute (x y : KPGlobalTorusFunctionData.ordinaryTorus F) :
    Commute x.val y.val := by
  obtain ⟨a,ha,h10,h01⟩ := x.property
  obtain ⟨b,hb,hb10,hb01⟩ := y.property
  rw [← ha, ← hb]
  apply Commute.map
  change a * b = b * a
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h01, hb10, hb01, mul_comm]
private theorem cube_center (b : E F ζ hζ) : b ^ 3 ∈ KPGlobalCenterRationalCharacter.Z F ζ hζ := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hc : ⁅b.val, y.val⁆ ∈ (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr
      (ordinaryTorus_commute F ⟨_,b.property⟩ ⟨_,y.property⟩)
  rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel] at hc
  obtain ⟨ε, hε⟩ := hc
  have hcentral : ⁅b.val,y.val⁆ ∈ Subgroup.center (KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ) :=
    KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,hε⟩
  have hcomm : Commute b.val ⁅b.val,y.val⁆ := Subgroup.mem_center_iff.mp hcentral b.val
  have hpow : ⁅b.val,y.val⁆ ^ 3 = 1 := by
    rw [← hε, ← map_pow]
    have he : ε ^ 3 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 3 ε.val).mp ε.property
    rw [he, map_one]
  have hbc : Commute (b.val ^ 3) y.val := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← hcomm.commutatorElement_pow_left, hpow]
  apply Subtype.ext
  exact hbc.eq.symm
private theorem rawProduct_pow (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P) :
    rawProduct F ζ hζ P T (x ^ 3) = rawProduct F ζ hζ P T x ^ 3 := by
  have hcoord (v : KPHilbert.Place F) : rawCoordinate F ζ hζ P (x ^ 3) v =
      rawCoordinate F ζ hζ P x v ^ 3 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [rawCoordinate_val]
    change KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v ^ 3) =
      (rawCoordinate F ζ hζ P x v).val.val ^ 3
    rw [map_pow, rawCoordinate_val]
  have hadj (v : KPHilbert.Place F) :
      adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v ^ 3) =
      adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v) ^ 3 := by
    unfold adjustedLocalValue
    rw [map_pow, mul_pow]
    congr 1
    have h : (⟨localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v ^ 3).val,
        (rawCoordinate F ζ hζ P x v ^ 3).property⟩ : (P.localData v).L) =
        (⟨localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val,
        (rawCoordinate F ζ hζ P x v).property⟩ : (P.localData v).L) ^ 3 := by
      apply Subtype.ext
      exact map_pow _ _ _
    rw [h, map_pow]
  unfold rawProduct
  simp only [hcoord, hadj]
  exact (finprod_pow (rawProduct_finiteSupport F ζ hζ P T x) 3).symm
private theorem lam_pow (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (lam : B F ζ hζ P → ℂˣ)
    (hlam : ∀ (b : B F ζ hζ P) (x : rawB F ζ hζ P),
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val →
      lam b = rawProduct F ζ hζ P T x)
    (b : B F ζ hζ P) : lam (b ^ 3) = lam b ^ 3 := by
  obtain ⟨x,hx⟩ := B_raw_lift F ζ hζ P b
  have hp : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x ^ 3).val) = (b ^ 3).val.val := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x.val ^ 3)) = b.val.val ^ 3
    rw [map_pow, map_pow, hx]
  rw [hlam (b ^ 3) (x ^ 3) hp, rawProduct_pow, hlam b x hx]

theorem product_character_values (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (lam : B F ζ hζ P → ℂˣ)
    (hlam : ∀ (b : B F ζ hζ P) (x : rawB F ζ hζ P),
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val →
      lam b = rawProduct F ζ hζ P T x) :
    (∀ (b : B F ζ hζ P) (z : KPGlobalCenterRationalCharacter.Z F ζ hζ),
      b.val = z.val → lam b = KPGlobalCenterRationalCharacter.omegaA F ζ hζ z) ∧
    (∀ b : B F ζ hζ P, ‖(lam b : ℂ)‖ =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ b.val : ℝ≥0) : ℝ)) := by
  refine ⟨center_values F ζ hζ P T lam hlam, ?_⟩
  intro b
  let z : KPGlobalCenterRationalCharacter.Z F ζ hζ :=
    ⟨b.val ^ 3, cube_center F ζ hζ b.val⟩
  have hc := center_values F ζ hζ P T lam hlam (b ^ 3) z rfl
  rw [lam_pow F ζ hζ P T lam hlam b] at hc
  have hn := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) hc
  rw [Units.val_pow_eq_pow_val, norm_pow,
    KPGlobalCenterRationalCharacter.omegaA_norm] at hn
  change ‖(lam b : ℂ)‖ ^ 3 =
    ((KPGlobalCenterRationalCharacter.nu F ζ hζ (b.val ^ 3) : ℝ≥0) : ℝ) at hn
  rw [map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow] at hn
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp hn

end
end DedekindZetaZeroFree.ProductPolarization

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ReverseFiniteMinor.JacquetDualColumnIndependence
section







section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorLiteralAlgebra
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair
open KPTameJacquetTestDuality KPTameTransposeKernelUnfolding KPTameTransposeLiteralCoefficients
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem independent_of_diagonal_pairings
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (x₀ x₂ : X) (ell₀ ell₂ : Module.Dual ℂ X) (a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h00 : ell₀ x₀ = a) (h02 : ell₀ x₂ = 0)
    (h22 : ell₂ x₂ = b) : LinearIndependent ℂ ![x₀, x₂] := by
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have H := congrArg ell₂ h
    exact hb (by simpa [h22] using H)
  · intro c h
    have H := congrArg ell₀ h
    exact ha (by simpa [map_smul, h00, h02] using H.symm)

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

 local instance fullPlusAdd : AddCommGroup (sectionSpace S.borel P .plus 0) :=
  inferInstance

 theorem scalar_coordinates_root
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (Λ : whittakerSpace F ζ hζ q S P hP .plus ψ)
    (x : Multiplicative (LocalField F q)) (v : sectionSpace S.borel P .plus 0) :
    Λ.val (scalarCoordinateEquiv F ζ hζ q S P hP .plus
      (IPlus S.borel P (KPLocalJacquetImage.root S.borel x) v)) =
        (ψ x : ℂ) • Λ.val (scalarCoordinateEquiv F ζ hζ q S P hP .plus v) := by
  have hr : KPLocalJacquetImage.root S.borel x =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ q x :=
    (S.openCell P).upper_eq (Multiplicative.toAdd x)
  have he : scalarCoordinateEquiv F ζ hζ q S P hP .plus
      (IPlus S.borel P (KPLocalSmoothRepresentation.upperRoot F ζ hζ q x) v) =
      scalarAction F ζ hζ q S P hP .plus
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ q x)
        (scalarCoordinateEquiv F ζ hζ q S P hP .plus v) := rfl
  rw [hr, he]
  simpa only [smul_eq_mul] using
    Λ.property x (scalarCoordinateEquiv F ζ hζ q S P hP .plus v)

 def actual_scalar_reverse
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    scalarSections F ζ hζ q S P hP .minus →ₗ[ℂ]
      scalarSections F ζ hζ q S P hP .plus :=
  (scalarCoordinateEquiv F ζ hζ q S P hP .plus).toLinearMap.comp
    ((actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm.toLinearMap)

def full_jacquet_dual
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (Λ : whittakerSpace F ζ hζ q S P hP .plus ψ) :
    Module.Dual ℂ (RootCoinvariants (IPlus S.borel P)
      (KPLocalJacquetImage.root S.borel) ψ) :=
  rootCoinvariantsLift (IPlus S.borel P) (KPLocalJacquetImage.root S.borel) ψ
    ⟨Λ.val.comp (scalarCoordinateEquiv F ζ hζ q S P hP .plus).toLinearMap,
      scalar_coordinates_root F ζ hζ q S P hP ψ Λ⟩

end DedekindZetaZeroFree.ActualReverseMinorLiteralAlgebra

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorTwoColumns
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameTransposeLiteralCoefficients KPTameTransposeLiteral
open KPTameValuationCoordinates
open _root_.DedekindZetaZeroFree.ActualReverseMinorStableAssembly renaming eventual_actual_stable_value_eq_two_shells → eventual_actual_stable_value_eq_two_shells
open _root_.DedekindZetaZeroFree.ActualReverseMinorConductorOffSupport renaming eventual_actual_conductor_shell_off_support → eventual_actual_conductor_shell_off_support
open _root_.DedekindZetaZeroFree.ActualReverseMinorStandardConductor renaming eventual_actual_first_two_shells_diag_two → eventual_actual_first_two_shells_diag_two
open _root_.DedekindZetaZeroFree.ActualReverseMinorStandardConductor renaming actual_first_two_shells_diag_two_value_ne_zero → actual_first_two_shells_diag_two_value_ne_zero
open _root_.DedekindZetaZeroFree.ActualReverseMinorStandardConductor renaming standardConductorIntegral → standardConductorIntegral
open _root_.DedekindZetaZeroFree.ActualReverseMinorOffDiagonal renaming actual_lowShell_integral_zero_of_differenceLabel_ne_zero → actual_lowShell_integral_zero_of_differenceLabel_ne_zero
open _root_.DedekindZetaZeroFree.ActualReverseMinorLowShellDiagonal renaming eventual_actual_lowShell_diagonal_value → eventual_actual_lowShell_diagonal_value
open _root_.DedekindZetaZeroFree.ActualReverseMinorLiteralAlgebra renaming full_jacquet_dual → full_jacquet_dual
open _root_.DedekindZetaZeroFree.ActualReverseMinorLiteralAlgebra renaming independent_of_diagonal_pairings → independent_of_diagonal_pairings
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

 local instance plusAdd : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance

local instance minusAdd : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance

private theorem diagonal_eta (π : (LocalField F q)ˣ) (j : Fin 3) :
    diagonalLift F ζ hζ q π ((j.val : ℤ), 0) = eta F ζ hζ q π j := by
  simp [diagonalLift, eta, KPPGLLocalCover.A, KPStandardLocalRootLifts.A]

 def actualScalarReverse :
    scalarSections F ζ hζ q S P hP .minus →ₗ[ℂ] scalarSections F ζ hζ q S P hP .plus :=
  (scalarCoordinateEquiv F ζ hζ q S P hP .plus).toLinearMap.comp
    ((actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap.comp
      (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm.toLinearMap)

private theorem lowShell_nonoscillatory
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hconductor : HasConductorIntegers F q ψ) (π : (LocalField F q)ˣ) (i : Fin 3)
    (f : scalarSections F ζ hζ q S P hP .minus) :
    (∫ x in lowShell F q,
      jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π i)
        (actualScalarReverse F ζ hζ q S P hP μ hμ f) x ∂μ) =
    (∫ x in lowShell F q,
      ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
        ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f)).val
          (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)).val 1 ∂μ) := by
  apply setIntegral_congr_fun (valuation (LocalField F q)).isOpen_integer.measurableSet
  intro x hx
  have hneg : -x ∈ (valuation (LocalField F q)).integer :=
    (valuation (LocalField F q)).integer.neg_mem hx
  have hp := (hconductor 1).mpr ((valuation (LocalField F q)).integer.one_mem) ⟨-x, hneg⟩
  simp only [mul_one] at hp
  simp only [jacquetIntegrand, hp, Units.val_one, mul_one]
  rfl

include hP in
theorem exists_actual_tame_two_columns
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    (hunitary : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hconductor : HasConductorIntegers F q ψ)
    [Fintype (Residue F q)]
    (κ : MulChar (Residue F q) ℂ) (hκ : HasPiFirstOrientation F ζ hζ q π κ)
    (ψbar : AddChar (Residue F q) ℂ) (hbar : HasConductorOneResidue F q π ψ ψbar) :
    ∃ v₀ v₂ : sectionSpace S.borel P .minus 0,
      LinearIndependent ℂ ![
        rootCoinvariantsMk (IPlus S.borel P) (KPLocalJacquetImage.root S.borel) ψ
          (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₀),
        rootCoinvariantsMk (IPlus S.borel P) (KPLocalJacquetImage.root S.borel) ψ
          (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₂)] := by
  classical
  have hdual := tame_jacquet_test_duality F ζ hζ q S P hP htame π hπ ψ hψ
    hunitary hconductor μ hμ
  obtain ⟨Λplus, hplus, _, _⟩ := hdual .plus
  obtain ⟨_, _, _, Mt, ht⟩ := hdual .minus
  obtain ⟨Md, hd⟩ := eventual_actual_lowShell_diagonal_value F ζ hζ q S P hP
    htame hnormalized μ hμ π hπ
  obtain ⟨Mo, ho⟩ := actual_lowShell_integral_zero_of_differenceLabel_ne_zero
    F ζ hζ q S P hP hnormalized μ hμ htame π hπ 0 (2,0) (by decide)
  obtain ⟨Mc, hc⟩ := eventual_actual_conductor_shell_off_support F ζ hζ q S P hP μ hμ π hπ ψ
  obtain ⟨M2, h2⟩ := eventual_actual_first_two_shells_diag_two F ζ hζ q S P hP μ hμ
    htame hnormalized π hπ ψ hψ hconductor κ hκ ψbar hbar
  have hs (i j : Fin 3) := eventual_actual_stable_value_eq_two_shells F ζ hζ q S P hP
    (scalarCoordinateEquiv F ζ hζ q S P hP) (by intros; rfl)
    htame μ hμ π hπ ψ hψ hconductor i ((j.val : ℤ),0)
  obtain ⟨M00, h00⟩ := hs 0 0
  obtain ⟨M02, h02⟩ := hs 0 2
  obtain ⟨M22, h22⟩ := hs 2 2
  let m := 1 + Mt + Md + Mo + Mc + M2 + M00 + M02 + M22
  have hmt : Mt ≤ m := by omega
  obtain ⟨_, _, _, test, htest, _, _⟩ := ht m hmt
  have hf (j : Fin 3) : IsMinusTest F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π ((j.val : ℤ),0)) m (test j) := by
    rw [diagonal_eta]
    exact htest j
  let R := actualScalarReverse F ζ hζ q S P hP μ hμ
  let Q : ℂ := residueCardinality (LocalField F q)
  let v : ℂ := rootMass F ζ hζ q μ m
  have hv0 : v ≠ 0 := by
    have hp := (ht m hmt).2.2.1
    dsimp [v]
    exact_mod_cast hp.ne'
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact_mod_cast (Nat.card_pos (α := Residue F q)).ne'
  have he00 : (Λplus 0).val (R (test 0)) = -v / Q := by
    have hstable := h00 m (by omega) (test 0) (hf 0)
    have hlow := hd m (by omega) 0 (test 0) (hf 0)
    have hcon := hc m (by omega) 0 0 (test 0) (hf 0) (by decide)
    have he := stable_value_unique F ζ hζ q S P hP .plus π ψ μ _ _
      (hplus 0 (R (test 0))) hstable
    change (Λplus 0).val (R (test 0)) =
      (∫ x in lowShell F q, jacquetIntegrand F ζ hζ q S P hP .plus ψ
        (eta F ζ hζ q π 0) (actualScalarReverse F ζ hζ q S P hP μ hμ (test 0)) x ∂μ) + _ at he
    rw [lowShell_nonoscillatory F ζ hζ q S P hP μ hμ ψ hconductor, hlow] at he
    have hcon' : (∫ x in KPTameTransposeKernelUnfoldingRaw.conductorOneShell F q π,
        jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π 0)
          (R (test 0)) x ∂μ) = 0 := hcon
    change (Λplus 0).val (R (test 0)) = -v / Q + _ at he
    erw [hcon', add_zero] at he
    exact he
  have he02 : (Λplus 0).val (R (test 2)) = 0 := by
    have hstable := h02 m (by omega) (test 2) (hf 2)
    have hlow := ho m (by omega) (test 2) (hf 2)
    have hcon := hc m (by omega) 0 2 (test 2) (hf 2) (by decide)
    have he := stable_value_unique F ζ hζ q S P hP .plus π ψ μ _ _
      (hplus 0 (R (test 2))) hstable
    change (Λplus 0).val (R (test 2)) =
      (∫ x in lowShell F q, jacquetIntegrand F ζ hζ q S P hP .plus ψ
        (eta F ζ hζ q π 0) (actualScalarReverse F ζ hζ q S P hP μ hμ (test 2)) x ∂μ) + _ at he
    rw [lowShell_nonoscillatory F ζ hζ q S P hP μ hμ ψ hconductor, hlow] at he
    have hcon' : (∫ x in KPTameTransposeKernelUnfoldingRaw.conductorOneShell F q π,
        jacquetIntegrand F ζ hζ q S P hP .plus ψ (eta F ζ hζ q π 0)
          (R (test 2)) x ∂μ) = 0 := hcon
    change (Λplus 0).val (R (test 2)) = 0 + _ at he
    erw [hcon', add_zero] at he
    exact he
  have he22 : (Λplus 2).val (R (test 2)) = -v * (Q⁻¹ + Q ^ (-2 : ℤ)) := by
    have hstable := h22 m (by omega) (test 2) (hf 2)
    have htwo := h2 m (by omega) (test 2) (by rw [← diagonal_eta]; exact hf 2)
    have he := stable_value_unique F ζ hζ q S P hP .plus π ψ μ _ _
      (hplus 2 (R (test 2))) hstable
    exact he.trans htwo
  refine ⟨(scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm (test 0),
    (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm (test 2), ?_⟩
  apply independent_of_diagonal_pairings _ _
    (full_jacquet_dual F ζ hζ q S P hP ψ (Λplus 0))
    (full_jacquet_dual F ζ hζ q S P hP ψ (Λplus 2)) (-v / Q) (-v * (Q⁻¹ + Q ^ (-2 : ℤ)))
  · exact div_ne_zero (neg_ne_zero.mpr hv0) hQ
  · exact actual_first_two_shells_diag_two_value_ne_zero F ζ hζ q S P μ hμ m (by omega)
  · exact he00
  · exact he02
  · exact he22

end DedekindZetaZeroFree.ActualReverseMinorTwoColumns

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ReverseFiniteMinor.FrequencyNormalization
section







noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorFrequencyNormalization
open scoped NumberField Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPTameJacquetTestDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))

private theorem valuation_integer_eq_finite_ball_zero :
    ((valuation (LocalField F q)).integer : Set (LocalField F q)) = finiteCompletionBall F q 0 := by
  letI : (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
  ext x
  change valuation (LocalField F q) x ≤ 1 ↔ Valued.v x ≤ WithZero.exp (-0)
  have hi := (ValuativeRel.isEquiv (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ)))
    (valuation (LocalField F q))).le_one_iff_le_one (x := x)
  simpa using hi.symm

theorem exists_actual_conductor_frequency :
    ∃ a : (LocalField F q)ˣ,
      HasConductorIntegers F q (KPKirillovProjectorGerms.frequencyCharacter F q a) := by
  letI : (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
  let d : ℤ := (localDifferentExponent F q : ℤ)
  let a : (LocalField F q)ˣ := Units.mk0 (finiteCompletionUniformizer F q ^ (-d))
    (zpow_ne_zero _ (finiteCompletionUniformizer_ne_zero F q))
  have ha : Valued.v (a : LocalField F q) = WithZero.exp d := by
    dsimp [a]
    rw [map_zpow₀, finiteCompletionUniformizer_valuation, ← WithZero.exp_zsmul]
    congr 1
    simp
  refine ⟨a, ?_⟩
  intro y
  have he : (∀ x : 𝒪[LocalField F q],
      KPKirillovProjectorGerms.frequencyCharacter F q a
        (Multiplicative.ofAdd ((x : LocalField F q) * y)) = 1) ↔
      a * y ∈ localFiniteAnnihilator F q (finiteCompletionBall F q 0) := by
    rw [mem_localFiniteAnnihilator]
    constructor
    · intro h x hx
      have hi : x ∈ (valuation (LocalField F q)).integer := by
        change x ∈ ((valuation (LocalField F q)).integer : Set (LocalField F q))
        rwa [valuation_integer_eq_finite_ball_zero F q]
      have hz := congrArg (fun z : ℂˣ => (z : ℂ)) (h ⟨x, hi⟩)
      apply Subtype.ext
      simpa only [KPKirillovProjectorGerms.frequencyCharacter_apply,
        Units.val_one, Circle.coe_one, mul_left_comm, mul_comm, mul_assoc] using hz
    · intro h x
      apply Units.ext
      have hz := h x.val (by change x.val ∈ (finiteCompletionBall F q 0 : Set (LocalField F q)); rw [← valuation_integer_eq_finite_ball_zero F q]; exact x.property)
      simpa only [KPKirillovProjectorGerms.frequencyCharacter_apply,
        Units.val_one, Circle.coe_one, mul_left_comm, mul_comm, mul_assoc] using congrArg (fun z : Circle => (z : ℂ)) hz
  rw [he, localFiniteAnnihilator_finiteCompletionBall, mem_finiteCompletionBall,
    map_mul, ha]
  simp only [neg_zero, zero_sub, neg_neg]
  change WithZero.exp d * Valued.v y ≤ WithZero.exp d ↔
    valuation (LocalField F q) y ≤ 1
  have hi := (ValuativeRel.isEquiv (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ)))
    (valuation (LocalField F q))).le_one_iff_le_one (x := y)
  rw [← hi]
  simpa only [mul_one] using (mul_le_mul_iff_right₀ (b := Valued.v y) (c := (1 : WithZero (Multiplicative ℤ))) (show (0 : WithZero (Multiplicative ℤ)) < WithZero.exp d from WithZero.exp_pos))
end DedekindZetaZeroFree.ActualReverseMinorFrequencyNormalization

end

end
