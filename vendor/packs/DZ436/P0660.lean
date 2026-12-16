-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0575
public import DZ436.P0643
public import DZ436.P0583
public import DZ436.P0519
public import DZ436.P0607
public import DZ436.P0515
public import DZ436.P0488
public import DZ436.P0548
public import DZ436.P0446
public import DZ436.P0635
public import DZ436.P0343
public import DZ436.P0535
public import DZ436.P0644
public import DZ436.P0637
public import DZ436.P0649

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedJacquetTransport
section







noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField KPCplxPrincipalSeriesCharts KPCplxRotatedRapidDecay KPCplxJacquetFunctional
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

theorem selected_arch_bounds_of_jacquet_identity
    (v : R.A.UnitQuotient) (w : InfinitePlace F)
    (κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (he : selectedComplexWeyl R C v w = KPCplxJacquetFunctional.standardWeylJacquet κ f)
    (A : ℝ) (hA : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, j ≤ 2 → ∀ z : w.Completionˣ,
      ‖ThetaExpansion.localWeylArchJet R C v w j z‖ ≤
        D * archPowerMajorant A (‖(z : w.Completion)‖ ^ 2) := by
  obtain ⟨D, hD, hb⟩ := exists_norm_iterate_logarithmicDerivative_standardWeylJacquet_le κ f A hA
  refine ⟨D, hD, ?_⟩
  intro j hj z
  have ht := archJet_norm_le_complex_jet R C v w j z
  rw [he] at ht
  have hn : ‖(Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom z : ℂ)‖ =
      ‖(z : w.Completion)‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) _
  exact ht.trans (by simpa only [hn] using
    (hb j hj (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom z)))

theorem all_selected_arch_bounds_of_jacquet_identity
    (he : ∀ (v : R.A.UnitQuotient) (w : InfinitePlace F),
      ∃ (κ : ℂˣ) (f : PrincipalSeries positiveParameter),
        selectedComplexWeyl R C v w = KPCplxJacquetFunctional.standardWeylJacquet κ f)
    (A : ℝ) (hA : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (v : R.A.UnitQuotient) (w : InfinitePlace F)
      (j : ℕ), j ≤ 2 → ∀ z : w.Completionˣ,
      ‖ThetaExpansion.localWeylArchJet R C v w j z‖ ≤
        D * archPowerMajorant A (‖(z : w.Completion)‖ ^ 2) := by
  have hb : ∀ i : R.A.UnitQuotient × InfinitePlace F,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, j ≤ 2 → ∀ z : i.2.Completionˣ,
        ‖ThetaExpansion.localWeylArchJet R C i.1 i.2 j z‖ ≤
          D * archPowerMajorant A (‖(z : i.2.Completion)‖ ^ 2) := by
    intro i
    obtain ⟨κ, f, hf⟩ := he i.1 i.2
    exact selected_arch_bounds_of_jacquet_identity R C i.1 i.2 κ f hf A hA
  letI : Finite R.A.UnitQuotient := C.sources.finite_companions
  letI : Fintype R.A.UnitQuotient := Fintype.ofFinite _
  choose D hD hbound using hb
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hD i), ?_⟩
  intro v w j hj z
  exact (hbound (v, w) j hj z).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ (v, w)))
      (archPowerMajorant_nonneg A _ (sq_nonneg _)))

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedWeylIdentification
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPLiteralScalarHCCompactOrbit KPAdelicCoverRestrictedProduct
open KPRationalAdelicSplitting (eval_localIdele)
open KPCplxJacquetFunctional (standardWeylJacquet)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem archMatrixInsertion_local_diagonal (w : InfinitePlace F) (y : ℂˣ) :
    archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
      (Function.update (fun _ => 1) w (diagonal y)) =
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
        (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (R.A.complex_place w)).symm.toMonoidHom y)) := by
  unfold KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A
  change scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (amalgamation F R.A.zeta12 R.A.primitive_zeta12
      (KPLiteralChamber.sectionTuple F R.A.zeta12 R.A.primitive_zeta12 _)) = _
  congr 2
  apply RestrictedProduct.ext
  intro p
  change KPLiteralChamber.sectionTuple F R.A.zeta12 R.A.primitive_zeta12
    (Function.update (fun _ => 1) w (diagonal y)) p =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 p
        (Units.map (adeleEval F p) (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
          (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (R.A.complex_place w)).symm.toMonoidHom y)))
  have he := eval_localIdele F (Sum.inl w) p
    (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (R.A.complex_place w)).symm.toMonoidHom y)
  have he' : Units.map (adeleEval F p)
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
        (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (R.A.complex_place w)).symm.toMonoidHom y)) =
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inl w)
        (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (R.A.complex_place w)).symm.toMonoidHom y) p :=
    Units.ext (congrArg Units.val he)
  rw [he']
  cases p with
  | inr q =>
    simp only [Pi.mulSingle_eq_of_ne (Sum.inr_ne_inl), KPStandardLocalRootLifts.A_one]
    rfl
  | inl u =>
    by_cases hu : u = w
    · subst u
      simp only [Function.update_self, Pi.mulSingle_eq_same]
      change KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _ =
        KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _
      congr 1
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [KPCplxCharacterHaar.diagonal, KPStandardLocalRootLifts.A, KubotaRankTwo.d,
          Matrix.GeneralLinearGroup.map]
    · rw [Pi.mulSingle_eq_of_ne (Sum.inl_injective.ne hu), KPStandardLocalRootLifts.A_one]
      change KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl u)
        (Matrix.GeneralLinearGroup.map
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place u)).symm.toRingHom
          (Function.update (fun _ : InfinitePlace F => (1 : ComplexGL2)) w
            (KPCplxCharacterHaar.diagonal y) u)) = 1
      rw [Function.update_of_ne hu, map_one]
      rfl

theorem archMatrixInsertion_local_weyl (w : InfinitePlace F) :
    archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
      (Function.update (fun _ => 1) w weyl) =
    scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
        (KPRationalAdelicSplitting.WCoordinates F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))) := by
  rw [← complexCompactLift_weyl R.A.zeta12 R.A.primitive_zeta12 w,
    ← KPLiteralScalarHCCompactAction.archMatrixInsertion_compact_single]
  apply KPLiteralScalarHCLocalCovariance.archMatrixInsertion_projective_congr
  intro u
  by_cases hu : u = w
  · subst u
    simp only [Function.update_self]
    apply (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr
    refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [complexSU2Embedding, compactWeyl, weyl, Matrix.mul_apply]
  · simp [Function.update_of_ne hu]

theorem selected_weyl_jacquet_identity {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)
    (v : R.A.UnitQuotient) (w : InfinitePlace F) :
    ∃ (κ : ℂˣ) (f : PrincipalSeries positiveParameter),
      selectedComplexWeyl R C v w = standardWeylJacquet κ f := by
  obtain ⟨f,hf⟩ := selected_residue_jacquet_image R C.sources C.realization v w
  let a := fourier R C.sources.dq (C.realization.theta v) 1
  have ha : a ≠ 0 := ThetaExpansion.first_root_forward_period_ne_zero R C v
  let κ : ℂˣ := (Units.mk0 a ha)⁻¹
  refine ⟨κ,f,?_⟩
  funext y
  have hi : archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
      (Function.update (fun _ => 1) w (diagonal y * weyl)) =
      archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
        (Function.update (fun _ => 1) w (diagonal y)) *
      archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
        (Function.update (fun _ => 1) w weyl) := by
    rw [← map_mul]
    congr 1
    funext u
    by_cases hu : u = w <;> simp [hu]
  have h := hf (diagonal y * weyl)
  rw [hi, archMatrixInsertion_local_diagonal R w y, archMatrixInsertion_local_weyl R w] at h
  unfold selectedComplexWeyl ThetaExpansion.normalizedLocalWeylValue standardWeylJacquet
  rw [h]
  simp only [κ, a, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv]
  exact mul_comm _ _

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.WordGeometry
section








noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {N : TraceHaarTransport R} {C : JointDigitDescentSources R N}

theorem FrozenTensor.finite_of_mem {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ X.level.val) : q ∈ R.A.Sf := by
  have h := X.frozen ▸ hq
  rw [C.factorization.bad_exact] at h
  simpa only [Sum.inr_ne_inl,false_and,exists_false,false_or,Sum.inr.injEq,exists_eq_left'] using h

def FrozenTensor.placeEquiv {v : R.A.UnitQuotient} (X : FrozenTensor R C v) :
    (InfinitePlace F ⊕ R.A.Sf) ≃ X.level.val where
  toFun p := match p with
    | Sum.inl w => ⟨Sum.inl w,X.arch_mem w⟩
    | Sum.inr q => ⟨Sum.inr q.val,X.finite_mem q⟩
  invFun p := match h : p.val with
    | Sum.inl w => Sum.inl w
    | Sum.inr q => Sum.inr ⟨q,by
        exact X.finite_of_mem q (h ▸ p.property)⟩
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨p,hp⟩; cases p <;> rfl

def restrictedEval (p : KPHilbert.Place F) : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 →*
    KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p where
  toFun u := u p
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restricted_list_single_eval {I : Type*}
    (e : I → KPHilbert.Place F)
    (a : ∀ i, KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (e i))
    (l : List I) (p : KPHilbert.Place F) :
    ((l.map (fun i => localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (e i) (a i))).prod) p =
    ((l.map (fun i => Pi.mulSingle (e i) (a i))).prod) p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,RestrictedProduct.mul_apply,Pi.mul_apply]
    rw [ih]
    rfl

def finiteTuple
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
  (Finset.univ.toList.map (fun q : R.A.Sf =>
    localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) (a q.val))).prod

def finiteBase
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 :=
  openCellFiniteFactor F R.A.zeta12 R.A.primitive_zeta12 (finiteTuple (R := R) a)

theorem finiteTuple_at (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (q : R.A.Sf) : finiteTuple (R := R) a (Sum.inr q.val) = a q.val := by
  have h := list_single_product (G := fun p => KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (fun q : R.A.Sf => Sum.inr q.val) (fun x y h => Subtype.ext (Sum.inr.inj h))
    (fun q => a q.val) Finset.univ.toList (Finset.nodup_toList _) q
  simp only [Finset.mem_toList,Finset.mem_univ,ite_true] at h
  unfold finiteTuple
  rw [restricted_list_single_eval]
  exact h

theorem finiteTuple_off (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (p : KPHilbert.Place F) (hp : ∀ q : R.A.Sf, p ≠ Sum.inr q.val) :
    finiteTuple (R := R) a p = 1 := by
  have h := list_single_product_off (G := fun p => KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (fun q : R.A.Sf => Sum.inr q.val) (fun q => a q.val) Finset.univ.toList p (fun q _ => hp q)
  unfold finiteTuple
  rw [restricted_list_single_eval]
  exact h

theorem finiteBase_val (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    (finiteBase (R := R) a).val = scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 (finiteTuple (R := R) a)) := by
  change scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (amalgamation F R.A.zeta12 R.A.primitive_zeta12
      (openCellFiniteTuple F R.A.zeta12 R.A.primitive_zeta12 (finiteTuple (R := R) a))) = _
  congr 2
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inr q => rfl
  | inl w => exact (finiteTuple_off a (Sum.inl w) (fun _ => Sum.inl_ne_inr)).symm

theorem FrozenTensor.mixed_word_geometry {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (k : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2)
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    (Finset.univ.toList.map (fun p : X.level.val => scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (localInjection F R.A.zeta12 R.A.primitive_zeta12 p.val (mixedRaw (R := R) k a p.val)))).prod =
    (finiteBase (R := R) a).val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
      (fun w => KPCplxCharacterHaar.complexSU2Embedding (k w)) := by
  let φ := (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12).comp
    (amalgamation F R.A.zeta12 R.A.primitive_zeta12)
  rw [finiteBase_val]
  change (Finset.univ.toList.map (fun p : X.level.val => φ
      (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 p.val (mixedRaw (R := R) k a p.val)))).prod =
    φ (finiteTuple (R := R) a) * φ (KPLiteralChamber.sectionTuple F R.A.zeta12 R.A.primitive_zeta12
      (fun w => KPCplxCharacterHaar.complexSU2Embedding (k w)))
  rw [← map_mul]
  have hm := map_list_prod φ (Finset.univ.toList.map (fun p : X.level.val =>
    localToRestricted F R.A.zeta12 R.A.primitive_zeta12 p.val (mixedRaw (R := R) k a p.val)))
  simp only [List.map_map,Function.comp_def] at hm
  rw [← hm]
  apply congrArg φ
  apply RestrictedProduct.ext
  intro p
  rw [restricted_list_single_eval]
  have hin (i : X.level.val) := list_single_product
    (G := fun p => KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (fun p : X.level.val => p.val) Subtype.val_injective
    (fun p => mixedRaw (R := R) k a p.val) Finset.univ.toList (Finset.nodup_toList _) i
  have hout (hp : p ∉ X.level.val) := list_single_product_off
    (G := fun p => KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (fun p : X.level.val => p.val) (fun p => mixedRaw (R := R) k a p.val) Finset.univ.toList p
    (fun i _ h => hp (h ▸ i.property))
  cases p with
  | inl w =>
    have h := hin ⟨Sum.inl w,X.arch_mem w⟩
    simp only [Finset.mem_toList,Finset.mem_univ,ite_true] at h
    change _ = finiteTuple (R := R) a (Sum.inl w) * _
    rw [finiteTuple_off a (Sum.inl w) (fun _ => Sum.inl_ne_inr),one_mul]
    exact h
  | inr q =>
    change _ = finiteTuple (R := R) a (Sum.inr q) * 1
    rw [mul_one]
    by_cases hq : q ∈ R.A.Sf
    · have h := hin ⟨Sum.inr q,X.finite_mem ⟨q,hq⟩⟩
      simp only [Finset.mem_toList,Finset.mem_univ,ite_true] at h
      rw [finiteTuple_at a ⟨q,hq⟩]
      exact h
    · rw [finiteTuple_off a (Sum.inr q) (fun p h => hq (Sum.inr.inj h ▸ p.property))]
      apply hout
      rw [X.frozen,C.factorization.bad_exact]
      simpa only [Sum.inr_ne_inl,false_and,exists_false,false_or,Sum.inr.injEq,exists_eq_left'] using hq

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ComplexWeylJetBounds
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem complex_weyl_jet_bounds (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 ≤ D ∧ ∀ v (w : InfinitePlace F)
      (j : ℕ), j ≤ 2 → ∀ z : w.Completionˣ,
      ‖localWeylArchJet R C v w j z‖ ≤
        D * archPowerMajorant A (‖(z : w.Completion)‖ ^ 2) := by
  intro A hA
  exact SheetRescaling.all_selected_arch_bounds_of_jacquet_identity R C
    (SheetRescaling.selected_weyl_jacquet_identity R C) A hA
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.GlobalProduct
section







noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {N : TraceHaarTransport R} {C : JointDigitDescentSources R N}

def archCoefficient (v : R.A.UnitQuotient) (w : InfinitePlace F) (g : ComplexGL2) : ℂ :=
  fourier R C.sources.dq (C.realization.theta v)
    (archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12 (Function.update 1 w g)) /
      fourier R C.sources.dq (C.realization.theta v) 1

theorem archCoefficient_image (v : R.A.UnitQuotient) (w : InfinitePlace F) :
    archCoefficient (C := C) v w ∈ KPCplxJacquetFunctional.jacquetEvaluation.range := by
  obtain ⟨f,hf⟩ := selected_residue_jacquet_image R C.sources C.realization v w
  refine ⟨(fourier R C.sources.dq (C.realization.theta v) 1)⁻¹ • f, ?_⟩
  funext g
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,archCoefficient,div_eq_mul_inv]
  change _ * KPCplxJacquetFunctional.jacquetEvaluation f g =
    fourier R C.sources.dq (C.realization.theta v)
      (archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12 (Function.update (fun _ => 1) w g)) * _
  rw [hf]
  exact mul_comm _ _

theorem FrozenTensor.compact_mixed_product {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (k : InfinitePlace F → ComplexSU2)
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    fourier R C.sources.dq (C.realization.theta v)
      ((finiteBase (R := R) a).val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
        (fun w => complexSU2Embedding (k w))) =
      fourier R C.sources.dq (C.realization.theta v) 1 *
        (∏ q : R.A.Sf, fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val (a q.val)) /
          fourier R C.sources.dq (C.realization.theta v) 1) *
        ∏ w : InfinitePlace F, archCoefficient (C := C) v w (complexSU2Embedding (k w)) := by
  have hp := X.mixed_word_exact k a
  rw [X.mixed_word_geometry k a] at hp
  rw [hp]
  have hratio : (∏ p : X.level.val, C.factorization.ell p (mixedAction (C := C) k a p.val (X.component p))) =
      (∏ p : X.level.val, C.factorization.ell p (X.component p)) *
      ∏ p : X.level.val, C.factorization.ell p (mixedAction (C := C) k a p.val (X.component p)) /
        C.factorization.ell p (X.component p) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    field_simp [X.local_forward_ne_zero p]
  rw [hratio,← X.forward_exact]
  have he := Equiv.prod_comp X.placeEquiv (fun p : X.level.val =>
    C.factorization.ell p (mixedAction (C := C) k a p.val (X.component p)) /
      C.factorization.ell p (X.component p))
  rw [← he,Fintype.prod_sum_type]
  have hc : (∏ w : InfinitePlace F,
      C.factorization.ell (Sum.inl w) (mixedAction (C := C) k a (Sum.inl w) (X.component (X.placeEquiv (Sum.inl w)))) /
        C.factorization.ell (Sum.inl w) (X.component (X.placeEquiv (Sum.inl w)))) =
      ∏ w : InfinitePlace F, archCoefficient (C := C) v w (complexSU2Embedding (k w)) := by
    apply Finset.prod_congr rfl
    intro w _
    unfold archCoefficient
    rw [KPLiteralScalarHCCompactAction.archMatrixInsertion_compact_single]
    simpa only [FrozenTensor.compactUpdate,Function.update_self,mixedAction,FrozenTensor.placeEquiv,
      Equiv.coe_fn_mk] using (X.compact_normalized_single w (k w)).symm
  have hfin : (∏ q : R.A.Sf,
      C.factorization.ell (Sum.inr q.val) (mixedAction (C := C) k a (Sum.inr q.val) (X.component (X.placeEquiv (Sum.inr q)))) /
        C.factorization.ell (Sum.inr q.val) (X.component (X.placeEquiv (Sum.inr q)))) =
      ∏ q : R.A.Sf, fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val (a q.val)) /
        fourier R C.sources.dq (C.realization.theta v) 1 := by
    apply Finset.prod_congr rfl
    intro q _
    simpa only [FrozenTensor.finiteUpdate,Function.update_self,mixedAction,FrozenTensor.placeEquiv,
      Equiv.coe_fn_mk] using (X.finite_normalized_single q (a q.val)).symm
  simp only [FrozenTensor.placeEquiv,Equiv.coe_fn_mk] at hc hfin ⊢
  rw [hc,hfin]
  ring

theorem fullMatrix_product (v : R.A.UnitQuotient)
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (g : InfinitePlace F → ComplexGL2) :
    fourier R C.sources.dq (C.realization.theta v)
      ((finiteBase (R := R) a).val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12 g) =
      fourier R C.sources.dq (C.realization.theta v) 1 *
        (∏ q : R.A.Sf, fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val (a q.val)) /
          fourier R C.sources.dq (C.realization.theta v) 1) *
        ∏ w : InfinitePlace F, archCoefficient (C := C) v w (g w) := by
  let P := fun g : InfinitePlace F → ComplexGL2 => fourier R C.sources.dq (C.realization.theta v)
    ((finiteBase (R := R) a).val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12 g)
  let b := fourier R C.sources.dq (C.realization.theta v) 1 *
    ∏ q : R.A.Sf, fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val (a q.val)) /
      fourier R C.sources.dq (C.realization.theta v) 1
  let Q := fun g : InfinitePlace F → ComplexGL2 => b * ∏ w, archCoefficient (C := C) v w (g w)
  have he : P = Q := by
    apply product_eq_of_compact_slices
    · intro w g₀
      obtain ⟨f,hf⟩ := finiteBase_residue_jacquet_image R C.sources C.realization v w
        (finiteBase (R := R) a) g₀
      exact ⟨f,funext (fun g => (hf g).symm)⟩
    · intro w g₀
      obtain ⟨f,hf⟩ := archCoefficient_image (C := C) v w
      let c := b * ∏ u ∈ Finset.univ.erase w, archCoefficient (C := C) v u (g₀ u)
      refine ⟨c • f, ?_⟩
      funext g
      simp only [map_smul,Pi.smul_apply,smul_eq_mul]
      rw [hf]
      dsimp only [Q]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      simp only [Function.update_self]
      have hr : (∏ u ∈ Finset.univ.erase w, archCoefficient (C := C) v u (Function.update g₀ w g u)) =
          ∏ u ∈ Finset.univ.erase w, archCoefficient (C := C) v u (g₀ u) := by
        apply Finset.prod_congr rfl
        intro u hu
        rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
      rw [hr]
      dsimp only [c]
      ring
    · intro k
      exact (frozenTensor R C v).compact_mixed_product k a
  exact congrFun he g

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.WeylGeometry
section







noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

abbrev tupleLift : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 →* Group R :=
  (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12).comp
    (amalgamation F R.A.zeta12 R.A.primitive_zeta12)

def sWeylTuple : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
  ⟨fun w => match w with
    | Sum.inl u => KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl u)
    | Sum.inr p => if p ∈ R.A.Sf then KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) else 1, by
      have h := KPRationalAdelicSplitting.WCoordinates_restricted F R.A.zeta12 R.A.primitive_zeta12
      filter_upwards [h] with w hw
      cases w with
      | inl w => exact hw
      | inr p => dsimp only; split_ifs <;> first | exact hw | exact Subgroup.one_mem _⟩

def exteriorWeylTuple : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
  (sWeylTuple R)⁻¹ * KPRationalAdelicSplitting.WTuple F R.A.zeta12 R.A.primitive_zeta12

theorem exteriorWeylTuple_mem (w : KPHilbert.Place F) :
    exteriorWeylTuple R w ∈ DigitMasks.exteriorFactor R w := by
  cases w with
  | inl w =>
    change (KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))⁻¹ * _ ∈ (⊥ : Subgroup _)
    simp
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · simp [exteriorWeylTuple,sWeylTuple,DigitMasks.exteriorFactor,hp]
    · change (if p ∈ R.A.Sf then KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) else 1)⁻¹ *
        KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) ∈ _
      rw [if_neg hp,inv_one,one_mul]
      simp only [DigitMasks.exteriorFactor,dif_pos hp]
      refine ⟨KPStandardLocalRootLifts.integralW F p, ?_⟩
      change KPLocalCover.CubicGL2Raw.mk _ _ = _
      exact (KPStandardLocalRootLifts.W_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p
        (fun h3 => DigitMasks.exterior_not_bad R p hp (Or.inr h3))).symm

theorem fourier_right_sWeyl {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) :
    fourier R Q.dq (T.theta v) (g * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12) =
      fourier R Q.dq (T.theta v) (g * tupleLift R (sWeylTuple R)) := by
  have hi (q : KPAdditiveQuotient F) := DigitMasks.theta_full_exterior R T v
    (exteriorWeylTuple R) (exteriorWeylTuple_mem R)
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
      (g * tupleLift R (sWeylTuple R)))
  have he : tupleLift R (sWeylTuple R) * tupleLift R (exteriorWeylTuple R) =
      KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 := by
    rw [← map_mul]
    simp only [exteriorWeylTuple,mul_inv_cancel_left]
    rfl
  have hint := SheetRescaling.selected_cleared_fourier_integrable T v 0
    (Metric.mem_ball_self T.radius_pos) (g * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards with q
  have h := hi q
  change T.theta v ((_ * (g * tupleLift R (sWeylTuple R))) * tupleLift R (exteriorWeylTuple R)) = _ at h
  rw [mul_assoc,mul_assoc,he] at h
  rw [h]

def finiteWeylRaw (z : R.A.G) (q : KPFinitePlace F) :
    KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) :=
  KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
    (Units.map (adeleEval F (Sum.inr q)) (localIdele R z)) *
      KPRationalAdelicSplitting.WCoordinates F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)

def archWeylMatrix (z : R.A.G) (w : InfinitePlace F) : ComplexGL2 :=
  diagonal (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).toMonoidHom (z.1 w)) * weyl

theorem diagonal_sWeyl_geometry (z : R.A.G) :
    diagonal R z * tupleLift R (sWeylTuple R) =
      (finiteBase (R := R) (finiteWeylRaw R z)).val *
        archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12 (archWeylMatrix R z) := by
  rw [finiteBase_val]
  change tupleLift R (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R z)) *
    tupleLift R (sWeylTuple R) = tupleLift R (finiteTuple (R := R) (finiteWeylRaw R z)) *
      tupleLift R (KPLiteralChamber.sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (archWeylMatrix R z))
  rw [← map_mul,← map_mul]
  apply congrArg (tupleLift R)
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inl w =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      (Units.map (adeleEval F (Sum.inl w)) (localIdele R z)) *
      KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) =
      finiteTuple (R := R) (finiteWeylRaw R z) (Sum.inl w) * _
    rw [SheetRescaling.localIdele_eval_arch R z w,
      finiteTuple_off (finiteWeylRaw R z) (Sum.inl w) (fun _ => Sum.inl_ne_inr),one_mul]
    change KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _ *
      KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _ =
      KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _
    change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
    simp only [KPLocalChartTopology.complex_sigmaTwo_eq_one,mul_one,KPLocalCover.sectionMap]
    congr 1
    change KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w)) (z.1 w) 1 *
      KPStandardLocalRootLifts.weylSwap (KPHilbert.Completion F (Sum.inl w)) = _
    rw [archWeylMatrix,map_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [archWeylMatrix,KPCplxCharacterHaar.diagonal,weyl,KubotaRankTwo.d,KPStandardLocalRootLifts.weylSwap,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.GeneralLinearGroup.map]
    change (z.1 w : w.Completion) =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)) (z.1 w : w.Completion))
    exact ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm_apply_apply _).symm
  | inr q =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
      (Units.map (adeleEval F (Sum.inr q)) (localIdele R z)) *
      (if q ∈ R.A.Sf then KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) else 1) =
      finiteTuple (R := R) (finiteWeylRaw R z) (Sum.inr q) * 1
    rw [mul_one]
    by_cases hq : q ∈ R.A.Sf
    · rw [if_pos hq,finiteTuple_at (finiteWeylRaw R z) ⟨q,hq⟩]
      rfl
    · have he : Units.map (adeleEval F (Sum.inr q)).toMonoidHom (localIdele R z) = 1 :=
        DigitMasks.localIdele_exterior R z q hq
      rw [if_neg hq]
      have hh := congrArg (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) he
      change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
        (Units.map (adeleEval F (Sum.inr q)).toMonoidHom (localIdele R z)) * 1 = _
      rw [hh,KPStandardLocalRootLifts.A_one,one_mul,
        finiteTuple_off (finiteWeylRaw R z) (Sum.inr q) (fun p h => hq (Sum.inr.inj h ▸ p.property))]

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ProductPowerMajorant
section







namespace DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets
noncomputable section
open MeasureTheory NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

def productPowerMajorant (A : SArithmeticData F) (M B : ℝ) (y : A.G) : ℝ :=
  (∏ v : A.Sf, finitePowerMajorant M ‖(y.2 v : v.val.adicCompletion F)‖) *
    ∏ w : InfinitePlace F, archPowerMajorant B (‖(y.1 w : w.Completion)‖ ^ 2)

theorem productPowerMajorant_nonneg (A : SArithmeticData F) (M B : ℝ) (y : A.G) :
    0 ≤ productPowerMajorant A M B y := by
  apply mul_nonneg
  · exact Finset.prod_nonneg fun v _ => finitePowerMajorant_nonneg M _ (norm_nonneg _)
  · exact Finset.prod_nonneg fun w _ => archPowerMajorant_nonneg B _ (sq_nonneg _)

end
end DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.WeightedNormFiberEnvelope
section









set_option synthInstance.maxHeartbeats 160000

namespace DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets
noncomputable section
open MeasureTheory NumberField
open scoped Classical
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem archPowerMajorant_le_rpow_neg (B s r : ℝ) (hr : 0 < r)
    (hs : -(1 / 4 : ℝ) < s) (hBs : s < B) :
    archPowerMajorant B r ≤ (r ^ (-s)) := by
  rw [archPowerMajorant, min_le_iff]
  by_cases h1 : r ≤ 1
  · exact Or.inl (Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith))
  · exact Or.inr (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h1)) (by linarith))

theorem productPowerMajorant_le_sheet_bound (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (M B s : ℝ) (hM : 0 < M)
    (hs : -(1 / 4 : ℝ) < s) (hBs : s < B)
    (x : ThetaProfileHaarSheets.PositiveAxis) (y : A.G) (hy : A.norm y = (x : ℝ)) :
    productPowerMajorant A M B y ≤
      ((x : ℝ) ^ (-s)) *
        ((∏ w ∈ Finset.univ.erase v₀,
            ((‖(y.1 w : w.Completion)‖ ^ 2) ^ s) *
              archPowerMajorant B (‖(y.1 w : w.Completion)‖ ^ 2)) *
          ∏ v : A.Sf, (‖(y.2 v : v.val.adicCompletion F)‖ ^ s) *
            finitePowerMajorant M ‖(y.2 v : v.val.adicCompletion F)‖) := by
  classical
  have hnorm : (∏ w : InfinitePlace F, ‖(y.1 w : w.Completion)‖ ^ 2) *
      (∏ v : A.Sf, ‖(y.2 v : v.val.adicCompletion F)‖) = (x : ℝ) := hy
  set R : ℝ := (∏ w ∈ Finset.univ.erase v₀, ‖(y.1 w : w.Completion)‖ ^ 2) *
    (∏ v : A.Sf, ‖(y.2 v : v.val.adicCompletion F)‖) with hR
  have hsplit : (∏ w : InfinitePlace F, ‖(y.1 w : w.Completion)‖ ^ 2) =
      ‖(y.1 v₀ : v₀.Completion)‖ ^ 2 *
        ∏ w ∈ Finset.univ.erase v₀, ‖(y.1 w : w.Completion)‖ ^ 2 :=
    (Finset.mul_prod_erase Finset.univ
      (fun w : InfinitePlace F => ‖(y.1 w : w.Completion)‖ ^ 2) (Finset.mem_univ v₀)).symm
  have hRpos : 0 < R := by
    rw [hR]
    exact mul_pos
      (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2)
      (Finset.prod_pos fun v _ => norm_pos_iff.mpr (Units.ne_zero _))
  have hrpos : 0 < ‖(y.1 v₀ : v₀.Completion)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2
  have hxpos : (0 : ℝ) < (x : ℝ) := x.property
  have hkey : ‖(y.1 v₀ : v₀.Completion)‖ ^ 2 * R = (x : ℝ) := by
    rw [hR, ← mul_assoc, ← hsplit]
    exact hnorm
  have hmul : ((x : ℝ) ^ (-s)) =
      ((‖(y.1 v₀ : v₀.Completion)‖ ^ 2) ^ (-s)) * (R ^ (-s)) := by
    rw [← hkey]
    exact Real.mul_rpow hrpos.le hRpos.le
  have hcancel : (R ^ (-s)) * (R ^ s) = 1 := by
    have h := Real.rpow_add hRpos (-s) s
    rw [neg_add_cancel, Real.rpow_zero] at h
    exact h.symm
  have hdist : ((‖(y.1 v₀ : v₀.Completion)‖ ^ 2) ^ (-s)) =
      ((x : ℝ) ^ (-s)) * (R ^ s) := by
    calc ((‖(y.1 v₀ : v₀.Completion)‖ ^ 2) ^ (-s))
        = ((‖(y.1 v₀ : v₀.Completion)‖ ^ 2) ^ (-s)) * 1 := (mul_one _).symm
      _ = ((‖(y.1 v₀ : v₀.Completion)‖ ^ 2) ^ (-s)) *
            ((R ^ (-s)) * (R ^ s)) := by rw [hcancel]
      _ = (((‖(y.1 v₀ : v₀.Completion)‖ ^ 2) ^ (-s)) * (R ^ (-s))) *
            (R ^ s) := by ring
      _ = ((x : ℝ) ^ (-s)) * (R ^ s) := by rw [← hmul]
  have hRs : (R ^ s) =
      (∏ w ∈ Finset.univ.erase v₀, ((‖(y.1 w : w.Completion)‖ ^ 2) ^ s)) *
        ∏ v : A.Sf, (‖(y.2 v : v.val.adicCompletion F)‖ ^ s) := by
    have hP : ((∏ w ∈ Finset.univ.erase v₀, ‖(y.1 w : w.Completion)‖ ^ 2) ^ s) =
        ∏ w ∈ Finset.univ.erase v₀, ((‖(y.1 w : w.Completion)‖ ^ 2) ^ s) :=
      (Real.finsetProd_rpow _ (fun w : InfinitePlace F => ‖(y.1 w : w.Completion)‖ ^ 2)
        (fun w _ => pow_nonneg (norm_nonneg _) 2) s).symm
    have hQ : ((∏ v : A.Sf, ‖(y.2 v : v.val.adicCompletion F)‖) ^ s) =
        ∏ v : A.Sf, (‖(y.2 v : v.val.adicCompletion F)‖ ^ s) :=
      (Real.finsetProd_rpow _ (fun v : A.Sf => ‖(y.2 v : v.val.adicCompletion F)‖)
        (fun v _ => norm_nonneg _) s).symm
    have hm := Real.mul_rpow
      (x := ∏ w ∈ Finset.univ.erase v₀, ‖(y.1 w : w.Completion)‖ ^ 2)
      (y := ∏ v : A.Sf, ‖(y.2 v : v.val.adicCompletion F)‖) (z := s)
      (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 2)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    rw [hR, hm, hP, hQ]
  have hg0 : archPowerMajorant B (‖(y.1 v₀ : v₀.Completion)‖ ^ 2) ≤
      ((x : ℝ) ^ (-s)) *
        ((∏ w ∈ Finset.univ.erase v₀, ((‖(y.1 w : w.Completion)‖ ^ 2) ^ s)) *
          ∏ v : A.Sf, (‖(y.2 v : v.val.adicCompletion F)‖ ^ s)) := by
    rw [← hRs]
    exact (archPowerMajorant_le_rpow_neg B s _ hrpos hs hBs).trans_eq hdist
  have hAf : 0 ≤ ∏ v : A.Sf,
      finitePowerMajorant M ‖(y.2 v : v.val.adicCompletion F)‖ :=
    Finset.prod_nonneg fun v _ => finitePowerMajorant_nonneg M _ (norm_nonneg _)
  have hAg : 0 ≤ ∏ w ∈ Finset.univ.erase v₀,
      archPowerMajorant B (‖(y.1 w : w.Completion)‖ ^ 2) :=
    Finset.prod_nonneg fun w _ =>
      archPowerMajorant_nonneg B _ (pow_nonneg (norm_nonneg _) 2)
  rw [productPowerMajorant, ← Finset.mul_prod_erase Finset.univ
    (fun w : InfinitePlace F => archPowerMajorant B (‖(y.1 w : w.Completion)‖ ^ 2))
    (Finset.mem_univ v₀)]
  calc (∏ v : A.Sf, finitePowerMajorant M ‖(y.2 v : v.val.adicCompletion F)‖) *
        (archPowerMajorant B (‖(y.1 v₀ : v₀.Completion)‖ ^ 2) *
          ∏ w ∈ Finset.univ.erase v₀,
            archPowerMajorant B (‖(y.1 w : w.Completion)‖ ^ 2))
      ≤ (∏ v : A.Sf, finitePowerMajorant M ‖(y.2 v : v.val.adicCompletion F)‖) *
        ((((x : ℝ) ^ (-s)) *
          ((∏ w ∈ Finset.univ.erase v₀, ((‖(y.1 w : w.Completion)‖ ^ 2) ^ s)) *
            ∏ v : A.Sf, (‖(y.2 v : v.val.adicCompletion F)‖ ^ s))) *
          ∏ w ∈ Finset.univ.erase v₀,
            archPowerMajorant B (‖(y.1 w : w.Completion)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg0 hAg) hAf
    _ = ((x : ℝ) ^ (-s)) *
        ((∏ w ∈ Finset.univ.erase v₀,
            ((‖(y.1 w : w.Completion)‖ ^ 2) ^ s) *
              archPowerMajorant B (‖(y.1 w : w.Completion)‖ ^ 2)) *
          ∏ v : A.Sf, (‖(y.2 v : v.val.adicCompletion F)‖ ^ s) *
            finitePowerMajorant M ‖(y.2 v : v.val.adicCompletion F)‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring

theorem sheetHaar_integral_eq (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (x : ThetaProfileHaarSheets.PositiveAxis)
    (F : A.G → ℝ) :
    (∫ y : ThetaProfileHaarSheets.Sheet A x, F y.val
        ∂ThetaProfileHaarSheets.sheetHaar A v₀ μG x) =
      ∫ z : A.G1,
        F (ThetaProfileHaarSheets.normSection A v₀ x * z.val)
          ∂ThetaProfileHaarSheets.kernelHaar A v₀ μG := by
  rw [ThetaProfileHaarSheets.sheetHaar]
  exact MeasureTheory.integral_map_equiv
    (ThetaProfileHaarSheets.sheetTranslation A v₀ x).toMeasurableEquiv
    (fun y : ThetaProfileHaarSheets.Sheet A x => F y.val)

set_option maxHeartbeats 1000000 in


theorem product_power_majorant_sheet_bound (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (μG : Measure A.G) [μG.IsHaarMeasure]
    (M B s : ℝ) (hM : 0 < M) (hs : -(1 / 4 : ℝ) < s) (hBs : s < B) :
    ∃ E : ℝ, 0 < E ∧ ∀ x : ThetaProfileHaarSheets.PositiveAxis,
      Integrable (fun y : ThetaProfileHaarSheets.Sheet A x =>
        productPowerMajorant A M B y.val)
        (ThetaProfileHaarSheets.sheetHaar A v₀ μG x) ∧
      (∫ y : ThetaProfileHaarSheets.Sheet A x,
        productPowerMajorant A M B y.val
          ∂ThetaProfileHaarSheets.sheetHaar A v₀ μG x) ≤
        E * Real.rpow (x : ℝ) (-s) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : ∀ v : A.Sf, TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    fun v => TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  letI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F)ᵐᵒᵖ :=
    fun v => MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    fun v => Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  letI : LocallyCompactSpace A.G1 := (NormSheetsCoordinates.normOne_geometry A).1
  letI : SecondCountableTopology A.G1 := (NormSheetsCoordinates.normOne_geometry A).2
  letI : BorelSpace ℂˣ := ⟨by
    change (borel ℂ).comap Units.val = borel _
    rw [← borel_comap, ← Units.isOpenEmbedding_val.isEmbedding.isInducing.eq_induced]⟩
  letI (v : A.Sf) : MeasurableSpace (v.val.adicCompletion F)ˣ := Units.instMeasurableSpace
  letI (v : A.Sf) : BorelSpace (v.val.adicCompletion F)ˣ := ⟨by
    change (borel (v.val.adicCompletion F)).comap Units.val = borel _
    rw [← borel_comap, ← Units.isOpenEmbedding_val.isEmbedding.isInducing.eq_induced]⟩
  let w : {v : InfinitePlace F // v.IsComplex} := ⟨v₀, A.complex_place v₀⟩
  let νC : NormSheetRemainingCoordinates.RemainingComplex w → Measure ℂˣ :=
    fun _ => Measure.haar
  let νF : (v : A.Sf) → Measure (v.val.adicCompletion F)ˣ := fun _ => Measure.haar
  let ν := NormSheetRemainingCoordinates.remainingProductMeasure A w νC νF
  let dt := ThetaProfileHaarSheets.kernelHaar A v₀ μG
  let P := NormSheetRemainingCoordinates.remainingProjection A w
  let f : NormSheetRemainingCoordinates.RemainingUnits A w → ℝ := fun z =>
    (∏ v, ((‖(z.1 v).val‖ ^ 2) ^ s) * archPowerMajorant B (‖(z.1 v).val‖ ^ 2)) *
      ∏ v : A.Sf, (‖(z.2 v).val‖ ^ s) * finitePowerMajorant M ‖(z.2 v).val‖
  have hf : Integrable f ν :=
    (Integrable.fintype_prod (fun v => weighted_archPowerMajorant_integrable
      (νC v) B s hs hBs)).mul_prod
      (Integrable.fintype_prod_dep (fun v => weighted_finitePowerMajorant_integrable
        v.val (νF v) M s hM hs))
  have hmb : (inferInstance : MeasurableSpace A.G1) = borel A.G1 :=
    BorelSpace.measurable_eq
  have hraw := NormSheetRemainingCoordinates.raw_remaining_projection_haar A w
  rw [← hmb] at hraw
  obtain ⟨hP, _, _, _, c, hc, hmap, _⟩ := hraw dt
    inferInstance νC (fun _ => inferInstance) νF (fun _ => inferInstance)
  have hmap' : Measure.map P dt = c • ν := hmap
  have hfi : Integrable (f ∘ P) dt := by
    apply Integrable.comp_measurable _ hP.measurable
    rw [hmap']
    exact hf.smul_measure_nnreal
  have hnonneg : ∀ z, 0 ≤ f z := by
    intro z
    exact mul_nonneg
      (Finset.prod_nonneg fun v _ => mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (archPowerMajorant_nonneg B _ (sq_nonneg _)))
      (Finset.prod_nonneg fun v _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (finitePowerMajorant_nonneg M _ (norm_nonneg _)))
  let E := (∫ t, f (P t) ∂dt) + 1
  have hE : 0 < E := by
    have : 0 ≤ ∫ t, f (P t) ∂dt := integral_nonneg fun t => hnonneg _
    dsimp [E]
    linarith
  refine ⟨E, hE, ?_⟩
  intro x
  let g : ThetaProfileHaarSheets.Sheet A x → ℝ := fun y => productPowerMajorant A M B y.val
  let T := ThetaProfileHaarSheets.sheetTranslation A v₀ x
  have hbound : ∀ t : A.G1, g (T t) ≤ (x : ℝ) ^ (-s) * f (P t) := by
    intro t
    have hb := productPowerMajorant_le_sheet_bound A v₀ M B s hM hs hBs x
      (T t).val (T t).property
    have hv (v : InfinitePlace F) (hvv : v ≠ v₀) : (T t).val.1 v = t.val.1 v := by
      change (ThetaProfileHaarSheets.normSection A v₀ x).1 v * t.val.1 v = _
      rw [ThetaProfileHaarSheets.normSection_at_other_place A v₀ v hvv, one_mul]
    have hfin (v : A.Sf) : (T t).val.2 v = t.val.2 v := by
      change (ThetaProfileHaarSheets.normSection A v₀ x).2 v * t.val.2 v = _
      rw [ThetaProfileHaarSheets.normSection_at_finite_place, one_mul]
    have hcn (v : NormSheetRemainingCoordinates.RemainingComplex w) :
        ‖((P t).1 v).val‖ = ‖(t.val.1 v.val.val : v.val.val.Completion)‖ := by
      change ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex v.val.property
        (t.val.1 v.val.val : v.val.val.Completion)‖ = _
      exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex v.val.property).isometry.norm_map_of_map_zero
        (map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex v.val.property)) _
    let e : NormSheetRemainingCoordinates.RemainingComplex w ≃
        {v : InfinitePlace F // v ≠ v₀} :=
      { toFun := fun v => ⟨v.val.val, fun h => v.property (Subtype.ext h)⟩
        invFun := fun v => ⟨⟨v.val, A.complex_place v.val⟩,
          fun h => v.property (congrArg Subtype.val h)⟩
        left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := fun v => by rfl }
    have hprod : (∏ v : NormSheetRemainingCoordinates.RemainingComplex w,
        ((‖((P t).1 v).val‖ ^ 2) ^ s) * archPowerMajorant B (‖((P t).1 v).val‖ ^ 2)) =
        ∏ v ∈ Finset.univ.erase v₀, ((‖((T t).val.1 v : v.Completion)‖ ^ 2) ^ s) *
          archPowerMajorant B (‖((T t).val.1 v : v.Completion)‖ ^ 2) := by
      rw [Finset.prod_subtype (p := fun v : InfinitePlace F => v ≠ v₀)
        (Finset.univ.erase v₀)
        (fun v => by simp only [Finset.mem_erase, Finset.mem_univ, and_true])]
      apply Fintype.prod_equiv e
      intro v
      rw [hcn, hv _ (e v).property]
      rfl
    have heq : f (P t) =
        (∏ v ∈ Finset.univ.erase v₀, ((‖((T t).val.1 v : v.Completion)‖ ^ 2) ^ s) *
          archPowerMajorant B (‖((T t).val.1 v : v.Completion)‖ ^ 2)) *
        ∏ v : A.Sf, (‖((T t).val.2 v : v.val.adicCompletion F)‖ ^ s) *
          finitePowerMajorant M ‖((T t).val.2 v : v.val.adicCompletion F)‖ := by
      dsimp only [f]
      rw [hprod]
      congr 1
      apply Finset.prod_congr rfl
      intro v hv
      rw [hfin]
      rfl
    rw [heq]
    exact hb
  have hgmeas : AEStronglyMeasurable g (ThetaProfileHaarSheets.sheetHaar A v₀ μG x) := by
    apply Measurable.aestronglyMeasurable
    dsimp [g, productPowerMajorant]
    apply Measurable.mul
    · apply Finset.measurable_prod
      intro v hv
      unfold finitePowerMajorant
      apply Measurable.ite
      · exact measurableSet_le (by fun_prop) measurable_const
      · exact (show Continuous (fun y : ThetaProfileHaarSheets.Sheet A x =>
          ‖(y.val.2 v : v.val.adicCompletion F)‖ ^ (1 / 4 : ℝ)) from
          ((show Continuous (fun y : ThetaProfileHaarSheets.Sheet A x =>
            ‖(y.val.2 v : v.val.adicCompletion F)‖) by fun_prop).rpow_const
              (fun _ => Or.inr (by norm_num)))).measurable
      · exact measurable_const
    · apply Finset.measurable_prod
      intro v hv
      apply Continuous.measurable
      apply Continuous.min
      · exact (show Continuous (fun y : ThetaProfileHaarSheets.Sheet A x =>
          ‖(y.val.1 v : v.Completion)‖ ^ 2) by fun_prop).rpow_const
          (fun y => Or.inl (ne_of_gt (pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2)))
      · exact (show Continuous (fun y : ThetaProfileHaarSheets.Sheet A x =>
          ‖(y.val.1 v : v.Completion)‖ ^ 2) by fun_prop).rpow_const
          (fun y => Or.inl (ne_of_gt (pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2)))
  have hgT : AEStronglyMeasurable (g ∘ T) dt := by
    exact hgmeas.comp_measurable T.measurable
  have hiT : Integrable (g ∘ T) dt := by
    apply (hfi.const_mul ((x : ℝ) ^ (-s))).mono' hgT
    filter_upwards [] with t
    change ‖productPowerMajorant A M B (T t).val‖ ≤ (x : ℝ) ^ (-s) * f (P t)
    rw [Real.norm_eq_abs, abs_of_nonneg (productPowerMajorant_nonneg A M B _)]
    exact hbound t
  have hi : Integrable g (ThetaProfileHaarSheets.sheetHaar A v₀ μG x) := by
    exact (integrable_map_measure hgmeas T.measurable.aemeasurable).2 hiT
  refine ⟨hi, ?_⟩
  have heq : (∫ y, g y ∂ThetaProfileHaarSheets.sheetHaar A v₀ μG x) =
      ∫ t, g (T t) ∂dt := integral_map T.measurable.aemeasurable hgmeas
  rw [heq]
  calc (∫ t, g (T t) ∂dt)
      ≤ ∫ t, (x : ℝ) ^ (-s) * f (P t) ∂dt :=
        integral_mono hiT (hfi.const_mul _) hbound
    _ = (x : ℝ) ^ (-s) * (∫ t, f (P t) ∂dt) := integral_const_mul _ _
    _ ≤ E * (x : ℝ) ^ (-s) := by
      have : (∫ t, f (P t) ∂dt) ≤ E := by dsimp [E]; linarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_left this (Real.rpow_nonneg x.property.le _)


end
end DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.UniformSectionPowerBounds
section







set_option synthInstance.maxHeartbeats 160000

noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets
open scoped Classical Topology
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem uniform_power_bound_aux (A : SArithmeticData F)
    (w : InfinitePlace F) (μ : Measure A.G) [μ.IsHaarMeasure]
    (s B M : ℝ) (hs : -(1 / 4 : ℝ) < s) (hBs : s < B) (hM : 0 < M) :
    ∀ (dt : Measure A.G1), dt.IsHaarMeasure →
    Measure.map (normSplit A w) (positiveHaar.prod dt) = μ →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x : PositiveAxis,
      Integrable (fun y : A.G1 => productPowerMajorant A M B
        (y.val * A.radialSection x.val x.property)) dt ∧
      (∫ y : A.G1, productPowerMajorant A M B
        (y.val * A.radialSection x.val x.property) ∂ dt) ≤ E * x.val ^ (-s) := by
  intro dt hh hd
  letI := hh
  have hk : kernelHaar A w μ = dt := by
    obtain ⟨ν, hν, huniq⟩ := exists_unique_kernelHaar A w μ
    exact (huniq _ ⟨inferInstance, map_product_kernelHaar A w μ⟩).trans
      (huniq _ ⟨hh, hd⟩).symm
  obtain ⟨E, hE, hbound⟩ := product_power_majorant_sheet_bound A w μ M B s hM hs hBs
  refine ⟨E, hE.le, ?_⟩
  intro x
  let f : A.G → ℝ := productPowerMajorant A M B
  have hi' : Integrable (fun y : A.G1 => f (normSection A w x * y.val)) dt := by
    have hp := (integrable_map_equiv
      (sheetTranslation A w x).toMeasurableEquiv
      (fun y : Sheet A x => f y.val)).mp (hbound x).1
    rw [hk] at hp
    exact hp
  let z : A.G1 := ⟨(normSection A w x)⁻¹ * A.radialSection x.val x.property, by
    change A.norm _ = 1
    rw [NormSheetsCoordinates.norm_mul, NormSheetsCoordinates.norm_inv,
      norm_normSection, A.norm_radialSection]
    exact inv_mul_cancel₀ x.property.ne'⟩
  have hz (y : A.G1) :
      normSection A w x * (z * y).val = y.val * A.radialSection x.val x.property := by
    dsimp [z]
    simp [mul_assoc, mul_comm, mul_left_comm]
  have hiu : Integrable (fun y : A.G1 => f (y.val * A.radialSection x.val x.property)) dt := by
    simpa only [Function.comp_def, hz] using
      (measurePreserving_mul_left dt z).integrable_comp_of_integrable hi'
  refine ⟨hiu, ?_⟩
  have heq : (∫ y : A.G1, f (y.val * A.radialSection x.val x.property) ∂ dt) =
      ∫ y : A.G1, f (normSection A w x * y.val) ∂ dt := by
    simpa only [hz] using integral_mul_left_eq_self
      (μ := dt) (fun y : A.G1 => f (normSection A w x * y.val)) z
  rw [heq]
  have hb := (hbound x).2
  rw [sheetHaar_integral_eq, hk] at hb
  exact hb

theorem uniform_power_bound (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (s B M : ℝ) (hs : -(1 / 4 : ℝ) < s)
    (hBs : s < B) (hM : 0 < M) :
    letI : MeasurableSpace R.A.G1 := borel _;
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x : PositiveAxis,
      Integrable (fun y : R.A.G1 => productPowerMajorant R.A M B
        (y.val * R.A.radialSection x.val x.property)) R.probe.domain.measure ∧
      (∫ y : R.A.G1, productPowerMajorant R.A M B
        (y.val * R.A.radialSection x.val x.property) ∂ R.probe.domain.measure) ≤
        E * x.val ^ (-s) := by
  letI := N.groupHaar_isHaar
  let w : InfinitePlace F := Classical.choice inferInstance
  have h := uniform_power_bound_aux R.A w N.groupHaar s B M hs hBs hM
  letI : MeasurableSpace R.A.G1 := Subtype.instMeasurableSpace
  have hmb : (@Subtype.instMeasurableSpace R.A.G (fun y => y ∈ R.A.G1)
      (inferInstance : MeasurableSpace R.A.G)) = borel R.A.G1 := BorelSpace.measurable_eq
  rw [hmb] at h
  exact h R.probe.domain.measure R.probe.domain.haar (N.disintegration w)

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ArchimedeanRescaling
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField MeasureTheory ThetaProfileHaarSheets
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]

lemma arch_rescale (B r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    archPowerMajorant B (r * c) ≤
      max (c ^ (1 / 4 : ℝ)) (c ^ (-B)) * archPowerMajorant B r := by
  change min (Real.rpow (r * c) (1 / 4)) (Real.rpow (r * c) (-B)) ≤
    max (Real.rpow c (1 / 4)) (Real.rpow c (-B)) *
      min (Real.rpow r (1 / 4)) (Real.rpow r (-B))
  have hq : Real.rpow (r * c) (1 / 4) = Real.rpow r (1 / 4) * Real.rpow c (1 / 4) :=
    Real.mul_rpow hr.le hc.le
  have hb : Real.rpow (r * c) (-B) = Real.rpow r (-B) * Real.rpow c (-B) :=
    Real.mul_rpow hr.le hc.le
  rw [hq, hb]
  have hn : 0 ≤ max (Real.rpow c (1 / 4)) (Real.rpow c (-B)) :=
    (Real.rpow_nonneg hc.le _).trans (le_max_left _ _)
  rw [mul_min_of_nonneg (Real.rpow r (1 / 4)) (Real.rpow r (-B)) hn]
  apply min_le_min
  · exact (mul_le_mul_of_nonneg_left (le_max_left (Real.rpow c (1 / 4)) (Real.rpow c (-B)))
      (Real.rpow_nonneg hr.le _)).trans_eq (mul_comm _ _)
  · exact (mul_le_mul_of_nonneg_left (le_max_right (Real.rpow c (1 / 4)) (Real.rpow c (-B)))
      (Real.rpow_nonneg hr.le _)).trans_eq (mul_comm _ _)

def radial (A : SArithmeticData F) (t : ℝ) : A.G :=
  A.radialSection (Real.exp t) (Real.exp_pos t)

lemma continuous_radial (A : SArithmeticData F) : Continuous (radial A) :=
  A.continuous_radialSection.comp (Real.continuous_exp.subtype_mk Real.exp_pos)

def rescaleCost (A : SArithmeticData F) (B u t : ℝ) : ℝ :=
  ∏ w : InfinitePlace F,
    let c := (‖((radial A t).1 w : w.Completion)‖ ^ 2) /
      (‖((radial A u).1 w : w.Completion)‖ ^ 2)
    max (c ^ (1 / 4 : ℝ)) (c ^ (-B))

lemma continuous_rescaleCost (A : SArithmeticData F) (B u : ℝ) :
    Continuous (rescaleCost A B u) := by
  apply continuous_finsetProd
  intro w hw
  have hc : Continuous (fun t => (‖((radial A t).1 w : w.Completion)‖ ^ 2) /
      (‖((radial A u).1 w : w.Completion)‖ ^ 2)) := by
    exact (show Continuous (fun t : ℝ => ‖((radial A t).1 w : w.Completion)‖ ^ 2) from
      (Units.continuous_val.comp
        ((continuous_apply w).comp (continuous_fst.comp (continuous_radial A)))).norm.pow 2).div_const _
  have hp (t : ℝ) : 0 < (‖((radial A t).1 w : w.Completion)‖ ^ 2) /
      (‖((radial A u).1 w : w.Completion)‖ ^ 2) :=
    div_pos (pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2)
      (pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2)
  exact (hc.rpow_const (fun t => Or.inl (hp t).ne')).max
    (hc.rpow_const (fun t => Or.inl (hp t).ne'))

lemma product_rescale (A : SArithmeticData F) (M B u t : ℝ) (y : A.G) :
    productPowerMajorant A M B (y * radial A t) ≤
      rescaleCost A B u t * productPowerMajorant A M B (y * radial A u) := by
  have hn (w : InfinitePlace F) (t : ℝ) :
      ‖((y * radial A t).1 w : w.Completion)‖ ^ 2 =
        ‖(y.1 w : w.Completion)‖ ^ 2 * ‖((radial A t).1 w : w.Completion)‖ ^ 2 := by
    simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, norm_mul, mul_pow]
  have ha : (∏ w : InfinitePlace F,
      archPowerMajorant B (‖((y * radial A t).1 w : w.Completion)‖ ^ 2)) ≤
      rescaleCost A B u t * ∏ w : InfinitePlace F,
        archPowerMajorant B (‖((y * radial A u).1 w : w.Completion)‖ ^ 2) := by
    rw [rescaleCost, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro w hw
      exact archPowerMajorant_nonneg _ _ (sq_nonneg _)
    · intro w hw
      have hp (t : ℝ) : 0 < ‖((radial A t).1 w : w.Completion)‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2
      have hr : 0 < ‖((y * radial A u).1 w : w.Completion)‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) 2
      have he : ‖((y * radial A t).1 w : w.Completion)‖ ^ 2 =
          (‖((y * radial A u).1 w : w.Completion)‖ ^ 2) *
          ((‖((radial A t).1 w : w.Completion)‖ ^ 2) /
            (‖((radial A u).1 w : w.Completion)‖ ^ 2)) := by
        rw [hn, hn]
        field_simp
      rw [he]
      exact arch_rescale B _ _ hr (div_pos (hp t) (hp u))
  have hf (t : ℝ) (p : A.Sf) : (y * radial A t).2 p = y.2 p := by
    simp [radial, SArithmeticData.radialSection]
  unfold productPowerMajorant
  simp_rw [hf]
  have hfin : 0 ≤ ∏ p : A.Sf, finitePowerMajorant M ‖(y.2 p : p.val.adicCompletion F)‖ :=
    Finset.prod_nonneg fun p _ => finitePowerMajorant_nonneg M _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left ha hfin).trans_eq (by ring)

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ProductSheetIntegralBounds
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem product_sheet_integrals (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R)
    (σ : ℝ) (hσ : -(1 / 4 : ℝ) < σ) (A : ℝ) (hA : max σ 0 < A)
    (M : ℝ) (hM : 0 < M) :
    letI : MeasurableSpace R.A.G1 := borel _;
    (∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ,
      Integrable (fun y : R.A.G1 => productPowerMajorant R.A M A
        (y.val * radial R.A u)) R.probe.domain.measure ∧
      (∫ y : R.A.G1, productPowerMajorant R.A M A
        (y.val * radial R.A u) ∂ R.probe.domain.measure) ≤ K * Real.exp (-σ * u)) ∧
    (∀ u : ℝ, ∃ s ∈ nhds u, ∃ E : R.A.G1 → ℝ,
      Integrable E R.probe.domain.measure ∧ ∀ᵐ y ∂ R.probe.domain.measure,
        ∀ t ∈ s, productPowerMajorant R.A M A (y.val * radial R.A t) ≤ E y) := by
  letI : MeasurableSpace R.A.G1 := borel _
  have hσA : σ < A := (le_max_left σ 0).trans_lt hA
  obtain ⟨K, hK, hb⟩ := uniform_power_bound R N σ A M hσ hσA hM
  have hi (u : ℝ) : Integrable (fun y : R.A.G1 =>
      productPowerMajorant R.A M A (y.val * radial R.A u)) R.probe.domain.measure :=
    (hb ⟨Real.exp u, Real.exp_pos u⟩).1
  refine ⟨⟨K, hK, ?_⟩, ?_⟩
  · intro u
    refine ⟨hi u, ?_⟩
    have he : Real.exp u ^ (-σ) = Real.exp (-σ * u) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
    simpa only [radial, he] using (hb ⟨Real.exp u, Real.exp_pos u⟩).2
  · intro u
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (u - 1) (u + 1))).bddAbove_image
      (continuous_rescaleCost R.A A u).continuousOn
    let D := max C 0
    have hD : 0 ≤ D := le_max_right _ _
    refine ⟨Set.Ioo (u - 1) (u + 1),
      Ioo_mem_nhds (by linarith) (by linarith),
      fun y => D * productPowerMajorant R.A M A (y.val * radial R.A u),
      (hi u).const_mul D, ?_⟩
    filter_upwards [] with y
    intro t ht
    have ht' : t ∈ Set.Icc (u - 1) (u + 1) := ⟨ht.1.le, ht.2.le⟩
    have hc : rescaleCost R.A A u t ≤ D :=
      (hC ⟨t, ht', rfl⟩).trans (le_max_left _ _)
    exact (product_rescale R.A M A u t y.val).trans
      (mul_le_mul_of_nonneg_right hc (productPowerMajorant_nonneg R.A M A _))

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.SheetIntegralPowerBounds
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem sheet_product_power_majorant_integrals (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (_C : JointDigitDescentSources R N)
    (σ : ℝ) (hσ : -(1 / 4 : ℝ) < σ) (A : ℝ) (hA : max σ 0 < A)
    (M : ℝ) (hM : 0 < M) :
    letI : MeasurableSpace R.A.G1 := borel _;
    (∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ,
      Integrable (fun y : R.A.G1 => sheetProductPowerMajorant R M A
        (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u))) R.probe.domain.measure ∧
      (∫ y : R.A.G1, sheetProductPowerMajorant R M A
        (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u))
          ∂ R.probe.domain.measure) ≤ K * Real.exp (-σ * u)) ∧
    (∀ u : ℝ, ∃ s ∈ nhds u, ∃ E : R.A.G1 → ℝ,
      Integrable E R.probe.domain.measure ∧ ∀ᵐ y ∂ R.probe.domain.measure,
        ∀ t ∈ s, sheetProductPowerMajorant R M A
          (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t)) ≤ E y) := by
  exact SheetRescaling.product_sheet_integrals R N σ hσ A hA M hM
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.FrequencySheetIntegrability
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem continuous_pregroupingSheet_integrable (N : TraceHaarTransport R)
    (w : InfinitePlace F) (l : PositiveAxis) (f : Sheet R.A l → ℂ) (hf : Continuous f) :
    letI := N.groupHaar_isHaar;
    Integrable f (pregroupingSheetHaar R.A w N.groupHaar l) := by
  letI := N.groupHaar_isHaar
  letI := kernelHaar_isHaarMeasure R.A w N.groupHaar
  rw [pregroupingSheetHaar_eq_map]
  apply (sheetTranslation R.A w l).measurableEmbedding.integrable_map_iff.mpr
  exact ((hf.comp (sheetTranslation R.A w l).continuous).continuousOn.integrableOn_compact
    (μ := kernelHaar R.A w N.groupHaar) (pregroupingDomain R.A).compact_closure).mono_set
      subset_closure

theorem frequency_sheet_integrable (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (ξ : ThetaReflectionData.Frequency R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    Integrable (fun z : Sheet R.A l => ‖digitWeight R m d *
      frequencyValue R Q T v ξ (signedArgument R m b z.val d)‖)
      (pregroupingSheetHaar R.A P.v₀ N.groupHaar l) := by
  letI := N.groupHaar_isHaar
  have hc : Continuous (fun z : Sheet R.A l => digitWeight R m d *
      frequencyValue R Q T v ξ (signedArgument R m b z.val d)) :=
    continuous_const.mul ((frequencyValue_continuous R T v ξ).comp
      ((DigitMasks.signedArgument_continuous R m b d).comp continuous_subtype_val))
  exact (continuous_pregroupingSheet_integrable R N P.v₀ l _ hc).norm

theorem orbit_sheet_integrable (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    Integrable (fun z : Sheet R.A l => ‖digitWeight R m d *
      orbitFrequencyValue R Q T v i (signedArgument R m b z.val d)‖)
      (pregroupingSheetHaar R.A P.v₀ N.groupHaar l) := by
  letI := N.groupHaar_isHaar
  have hc : Continuous (fun z : Sheet R.A l => digitWeight R m d *
      orbitFrequencyValue R Q T v i (signedArgument R m b z.val d)) :=
    continuous_const.mul ((orbitFrequencyValue_continuous R T v i).comp
      ((DigitMasks.signedArgument_continuous R m b d).comp continuous_subtype_val))
  exact (continuous_pregroupingSheet_integrable R N P.v₀ l _ hc).norm

end DedekindZetaZeroFree.OrbitFrequencies

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.AbsoluteSheetBounds
section







noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem complex_uniform_integrable_iff (w : InfinitePlace F) (x : PositiveAxis)
    (f : R.A.G → ℂ) :
    Integrable (fun z : R.A.G1 => f (normSection R.A w x * z.val)) (GaussianSmoothing.probeHaar R) ↔
      Integrable (fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property))
        (GaussianSmoothing.probeHaar R) := by
  letI := GaussianSmoothing.probeHaar_isHaar R
  let q := GaussianSmoothing.sectionRatio R.A w x
  have h (z : R.A.G1) : normSection R.A w x * z.val =
      (q * z).val * R.A.radialSection x.val x.property := by
    change _ = (normSection R.A w x / R.A.radialSection x.val x.property * z.val) * _
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [h]
  exact (measurePreserving_mul_left (GaussianSmoothing.probeHaar R) q).integrable_comp_emb
    (Homeomorph.mulLeft q).measurableEmbedding
    (g := fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property))

theorem selected_full_sheet_integrable (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (H : SameResidueProfiles R Q T P) (v : R.A.UnitQuotient) (κ : R.A.V)
    (x : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    Integrable (fun y : Sheet R.A x => T.sheetIntegrand P v κ y.val)
      (sheetHaar R.A P.v₀ N.groupHaar x) := by
  letI := N.groupHaar_isHaar
  have hu : Integrable (fun y : R.A.G1 => T.sheetIntegrand P v κ
      (y.val * R.A.radialSection x.val x.property)) (GaussianSmoothing.probeHaar R) := by
    apply (GaussianSmoothing.probeHaar_integrable _).mpr
    simpa only [iteratedDeriv_zero, Real.exp_log x.property] using
      H.absolute_sheet_jets v κ 0 (by omega) x.val x.property
  have ht := (complex_uniform_integrable_iff R P.v₀ x _).mpr hu
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe]
  exact (sheetTranslation R.A P.v₀ x).measurableEmbedding.integrable_map_iff.mpr ht

theorem selected_full_sheet_norm_eq (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (H : SameResidueProfiles R Q T P) (v : R.A.UnitQuotient) (κ : R.A.V)
    (x : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    (∫ y : Sheet R.A x, ‖T.sheetIntegrand P v κ y.val‖
      ∂sheetHaar R.A P.v₀ N.groupHaar x) =
    @integral R.A.G1 ℝ _ _ (borel _) R.probe.domain.measure
      (fun y => ‖T.sheetIntegrand P v κ (y.val * R.A.radialSection x.val x.property)‖) := by
  letI := N.groupHaar_isHaar
  have hi := (selected_full_sheet_integrable R N T P H v κ x).norm
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe,
    (sheetTranslation R.A P.v₀ x).measurableEmbedding.integral_map]
  change (∫ z : R.A.G1, ‖T.sheetIntegrand P v κ (normSection R.A P.v₀ x * z.val)‖
    ∂GaussianSmoothing.probeHaar R) = _
  have ht : Integrable (fun z : R.A.G1 =>
      ‖T.sheetIntegrand P v κ (normSection R.A P.v₀ x * z.val)‖) (GaussianSmoothing.probeHaar R) := by
    rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe] at hi
    exact (sheetTranslation R.A P.v₀ x).measurableEmbedding.integrable_map_iff.mp hi
  rw [GaussianSmoothing.integral_uniform_eq N P.v₀ x (fun y => ‖T.sheetIntegrand P v κ y‖) ht,
    GaussianSmoothing.probeHaar_integral]

theorem selected_full_sheet_norm_bound (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (H : SameResidueProfiles R Q T P) (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v κ (x : PositiveAxis),
      letI := N.groupHaar_isHaar;
      (∫ y : Sheet R.A x, ‖T.sheetIntegrand P v κ y.val‖
        ∂sheetHaar R.A P.v₀ N.groupHaar x) ≤
      K * min (Real.rpow x.val (1 / 8)) (Real.rpow x.val (-B)) := by
  obtain ⟨K, hK, hb⟩ := H.absolute_sheet_bounds B hB 0 (by omega)
  refine ⟨K, hK, ?_⟩
  intro v κ x
  letI := N.groupHaar_isHaar
  rw [selected_full_sheet_norm_eq R N T P H]
  simpa only [iteratedDeriv_zero, Real.exp_log x.property] using hb v κ x.val x.property

end DedekindZetaZeroFree.OrbitFrequencies

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.LocalRegularity
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory KPGlobalResidualConstruction
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

def localUniformCoordinates (w : InfinitePlace F) (t : ℝ) : ArchCoordinates F :=
  Function.update (archBase F) w (SheetRescaling.uniformCoordinates R t w)

lemma localUniformCoordinates_smooth (w : InfinitePlace F) :
    ContDiff ℝ (⊤ : ℕ∞) (localUniformCoordinates R w) := by
  apply contDiff_pi.mpr
  intro v
  by_cases hv : v = w
  · subst v
    simp only [localUniformCoordinates, Function.update_self]
    exact contDiff_pi.mp (SheetRescaling.uniformCoordinates_smooth R) w
  · simp only [localUniformCoordinates, Function.update_of_ne hv]
    exact contDiff_const

lemma localUniformCoordinates_mem (w : InfinitePlace F) (t : ℝ) :
    localUniformCoordinates R w t ∈ archDomain F := by
  intro v
  by_cases hv : v = w
  · subst v
    simp only [localUniformCoordinates, Function.update_self]
    exact SheetRescaling.uniformCoordinates_mem R t w
  · simp [localUniformCoordinates, Function.update_of_ne hv, archBase]

lemma localUniformChart (w : InfinitePlace F) (t : ℝ) :
    archChart F R.A.zeta12 R.A.primitive_zeta12 (localUniformCoordinates R w t) =
      KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
          ((R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) := by
  rw [KPRationalAdelicSplitting.pglA, KPRationalAdelicSplitting.A_local]
  unfold archChart KPAdelicCoverRestrictedProduct.localInjection
  simp only [MonoidHom.comp_apply]
  apply congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
  apply congrArg (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12)
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inr q =>
      change (1 : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) =
        Pi.mulSingle (Sum.inl w)
          (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
            ((R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) (Sum.inr q)
      simp
  | inl v =>
      change (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl v)
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 v)).symm
              (localUniformCoordinates R w t v 0)) *
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl v)
          (if h : localUniformCoordinates R w t v 1 = 0 then 1 else Units.mk0
            ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 v)).symm
                (localUniformCoordinates R w t v 1)) _) *
        KPStandardLocalRootLifts.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl v)
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 v)).symm
              (localUniformCoordinates R w t v 2))) =
        Pi.mulSingle (Sum.inl w)
          (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
            ((R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) (Sum.inl v)
      by_cases hv : v = w
      · subst v
        have hne : (Real.exp (t / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
        simp only [localUniformCoordinates, Function.update_self, SheetRescaling.uniformCoordinates,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          ↓reduceIte, map_zero, KPStandardLocalRootLifts.N_zero,
          KPStandardLocalRootLifts.LowerN_zero, one_mul, mul_one, dif_neg hne]
        simp only [KPAdelicCoverRestrictedProduct.localToRestricted,
          RestrictedProduct.mulSingleMonoidHom, RestrictedProduct.mulSingle,
          Pi.mulSingle_eq_same]
        congr 1
        apply Units.ext
        simp only [Units.val_mk0]
        exact (RingEquiv.eq_symm_apply _).mpr (SheetRescaling.radial_arch_value R t w) |>.symm
      · simp [localUniformCoordinates, Function.update_of_ne hv, archBase,
          KPAdelicCoverRestrictedProduct.localToRestricted,
          RestrictedProduct.mulSingleMonoidHom, RestrictedProduct.mulSingle,
          Pi.mulSingle_eq_of_ne (Sum.inl_injective.ne hv)]

lemma local_diagonal_uniform (w : InfinitePlace F) (z : w.Completionˣ) (t : ℝ) :
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
        (z * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) =
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) *
        archChart F R.A.zeta12 R.A.primitive_zeta12 (localUniformCoordinates R w t) := by
  rw [localUniformChart]
  simp only [KPRationalAdelicSplitting.pglA, KPRationalAdelicSplitting.A_local]
  rw [← map_mul, ← map_mul, KPStandardLocalRootLifts.A_mul]
  simp only [KPHilbert.B3, KPHilbert.B6_infinite, map_one, one_pow, one_mul]

theorem localWeyl_uniform_contDiff (v : R.A.UnitQuotient) (w : InfinitePlace F)
    (z : w.Completionˣ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
        (z * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) := by
  have h := (SheetRescaling.fourier_chart_contDiffOn C.realization v
    (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z))
    (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inl w) (KPRationalAdelicSplitting.WCoordinates F R.A.zeta12
          R.A.primitive_zeta12 (Sum.inl w))))).comp
    ((localUniformCoordinates_smooth R w).contDiffOn (s := Set.univ))
    (fun t _ => localUniformCoordinates_mem R w t)
  rw [contDiffOn_univ] at h
  have he : (fun t : ℝ => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
      (z * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) =
      fun t => fourier R C.sources.dq (C.realization.theta v)
        ((KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
          (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) *
            archChart F R.A.zeta12 R.A.primitive_zeta12 (localUniformCoordinates R w t)) *
          KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
            (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
              (Sum.inl w) (KPRationalAdelicSplitting.WCoordinates F R.A.zeta12
                R.A.primitive_zeta12 (Sum.inl w)))) /
          fourier R C.sources.dq (C.realization.theta v) 1 := by
    funext t
    unfold ThetaExpansion.normalizedLocalWeylValue
    rw [local_diagonal_uniform]
  rw [he]
  exact h.div_const _

theorem arch_product_jet_le_unconditional (v : R.A.UnitQuotient) (z : R.A.G)
    (u : ℝ) (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedDeriv j (fun t : ℝ => ∏ w : InfinitePlace F,
      ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
        (z.1 w * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) u‖ ≤
      4 ^ Fintype.card (InfinitePlace F) *
        ∑ a : InfinitePlace F → Fin 3, ∏ w : InfinitePlace F,
          ‖ThetaExpansion.localWeylArchJet R C v w (a w).val
            ((z * R.A.radialSection (Real.exp u) (Real.exp_pos u)).1 w)‖ := by
  exact arch_product_jet_le R C v z
    (fun w => (localWeyl_uniform_contDiff R C v w (z.1 w)).of_le (by simp)) u j hj

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.TransportReduction
section








noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

theorem same_source_transport_of_weyl_factorization
    (hfactor : ∀ (v : R.A.UnitQuotient) (z : R.A.G),
      fourier R C.sources.dq (C.realization.theta v)
        (diagonal R z * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12) =
      fourier R C.sources.dq (C.realization.theta v) 1 *
        (∏ p : R.A.Sf, ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (z.2 p)) *
        ∏ w : InfinitePlace F,
          ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w) (z.1 w)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v κ (j : ℕ), j ≤ 2 → ∀ u : ℝ, ∀ y : R.A.G1,
      let z := y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)
      ‖iteratedDeriv j (fun t => ThetaExpansion.radialSheetIntegrand R C v κ t y) u‖ ≤
        D * ((∏ p : R.A.Sf,
          ‖ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (z.2 p)‖) *
          ∑ a : InfinitePlace F → Fin 3, ∏ w : InfinitePlace F,
            ‖ThetaExpansion.localWeylArchJet R C v w (a w).val (z.1 w)‖) := by
  let r := Fintype.card (InfinitePlace F)
  let b : ℝ := KThird (4 * Real.pi) ^ r
  let k : ℝ := 4 ^ r
  refine ⟨b * k, mul_nonneg (forward_scalar_pos (F := F)).le (by positivity), ?_⟩
  intro v κ j hj u y
  dsimp only
  have he : (fun t : ℝ => fourier R C.sources.dq (C.realization.theta v)
      (diagonal R (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t)) *
        KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)) =
      fun t => fourier R C.sources.dq (C.realization.theta v) 1 *
        (∏ p : R.A.Sf,
          ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (y.val.2 p)) *
        ∏ w : InfinitePlace F,
          ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
            (y.val.1 w * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w) := by
    funext t
    rw [hfactor]
    simp only [finite_value_radial, Prod.fst_mul, Pi.mul_apply]
  have hp := arch_product_jet_le_unconditional R C v y.val u j hj
  calc
    _ ≤ ‖iteratedDeriv j (fun t => fourier R C.sources.dq (C.realization.theta v)
        (diagonal R (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t)) *
          KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)) u‖ :=
      radialIntegrand_jet_le R C v κ y j u
    _ = b * (∏ p : R.A.Sf,
        ‖ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (y.val.2 p)‖) *
        ‖iteratedDeriv j (fun t => ∏ w : InfinitePlace F,
          ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
            (y.val.1 w * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) u‖ := by
      rw [he, iteratedDeriv_const_mul_field, norm_mul, norm_mul, norm_prod, forward_period_norm]
    _ ≤ b * (∏ p : R.A.Sf,
        ‖ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (y.val.2 p)‖) *
        (k * ∑ a : InfinitePlace F → Fin 3, ∏ w : InfinitePlace F,
          ‖ThetaExpansion.localWeylArchJet R C v w (a w).val
            ((y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)).1 w)‖) := by
      apply mul_le_mul_of_nonneg_left hp
      exact mul_nonneg (forward_scalar_pos (F := F)).le (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ = _ := by
      simp only [finite_value_radial]
      ring

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.WeylFactorization
section







noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

theorem finiteWeyl_factor (v : R.A.UnitQuotient) (z : R.A.G) (q : R.A.Sf) :
    fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val (finiteWeylRaw R z q.val)) /
      fourier R C.sources.dq (C.realization.theta v) 1 =
    ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr q.val) (z.2 q) := by
  unfold ThetaExpansion.normalizedLocalWeylValue KPRationalAdelicSplitting.pglA
  rw [KPRationalAdelicSplitting.A_local,← map_mul,← map_mul]
  congr 1
  congr 1
  congr 1
  unfold finiteWeylRaw
  have h : Units.map (adeleEval F (Sum.inr q.val)).toMonoidHom (localIdele R z) = z.2 q :=
    DigitMasks.localIdele_finite R z q.val q.property
  exact congrArg (fun y => KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) y *
    KPRationalAdelicSplitting.WCoordinates F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)) h

theorem archWeyl_factor (v : R.A.UnitQuotient) (z : R.A.G) (w : InfinitePlace F) :
    archCoefficient (C := C) v w (archWeylMatrix R z w) =
      ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w) (z.1 w) := by
  let y := Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).toMonoidHom (z.1 w)
  have hi : archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
      (Function.update (1 : InfinitePlace F → ComplexGL2) w (KPCplxCharacterHaar.diagonal y * weyl)) =
      archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
        (Function.update 1 w (KPCplxCharacterHaar.diagonal y)) *
      archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12 (Function.update 1 w weyl) := by
    rw [← map_mul]
    congr 1
    funext u
    by_cases hu : u = w <;> simp [hu]
  unfold archCoefficient archWeylMatrix
  rw [hi]
  have hd := SheetRescaling.archMatrixInsertion_local_diagonal R w y
  have hw := SheetRescaling.archMatrixInsertion_local_weyl R w
  change archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
    (Function.update (1 : InfinitePlace F → ComplexGL2) w (KPCplxCharacterHaar.diagonal y)) = _ at hd
  change archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
    (Function.update (1 : InfinitePlace F → ComplexGL2) w weyl) = _ at hw
  rw [hd,hw]
  unfold ThetaExpansion.normalizedLocalWeylValue
  congr 3
  apply congrArg (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12)
  apply congrArg (KPRationalAdelicSplitting.localIdele F (Sum.inl w))
  apply Units.ext
  change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)) (z.1 w : w.Completion)) = _
  exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm_apply_apply _

theorem globalWeyl_product (v : R.A.UnitQuotient) (z : R.A.G) :
    fourier R C.sources.dq (C.realization.theta v)
      (MomentSources.diagonal R z * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12) =
    fourier R C.sources.dq (C.realization.theta v) 1 *
      (∏ p : R.A.Sf, ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (z.2 p)) *
      ∏ w : InfinitePlace F, ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w) (z.1 w) := by
  rw [fourier_right_sWeyl R C.realization v,diagonal_sWeyl_geometry,
    fullMatrix_product v (finiteWeylRaw R z) (archWeylMatrix R z)]
  simp_rw [finiteWeyl_factor R C v z,archWeyl_factor R C v z]

theorem radial_transport :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v κ (j : ℕ), j ≤ 2 → ∀ u : ℝ, ∀ y : R.A.G1,
      let z := y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)
      ‖iteratedDeriv j (fun t => ThetaExpansion.radialSheetIntegrand R C v κ t y) u‖ ≤
        D * ((∏ p : R.A.Sf, ‖ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (z.2 p)‖) *
          ∑ a : InfinitePlace F → Fin 3, ∏ w : InfinitePlace F,
            ‖ThetaExpansion.localWeylArchJet R C v w (a w).val (z.1 w)‖) :=
  same_source_transport_of_weyl_factorization R C (globalWeyl_product R C)

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.TensorProductWeylJetBounds
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def archWeylJetProductEnvelope (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient) (y : R.A.G) : ℝ :=
  ∑ a : InfinitePlace F → Fin 3,
    ∏ w : InfinitePlace F, ‖localWeylArchJet R C v w (a w).val (y.1 w)‖

def finiteWeylProductEnvelope (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient) (y : R.A.G) : ℝ :=
  ∏ p : R.A.Sf, ‖normalizedLocalWeylValue R C v (Sum.inr p.val) (y.2 p)‖

theorem radial_sheet_jets_le_weyl_product_envelope (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v κ (j : ℕ), j ≤ 2 → ∀ u : ℝ, ∀ y : R.A.G1,
      let z := y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u);
      ‖iteratedDeriv j (fun t => radialSheetIntegrand R C v κ t y) u‖ ≤
        D * (finiteWeylProductEnvelope R C v z * archWeylJetProductEnvelope R C v z) := by
  simpa only [finiteWeylProductEnvelope, archWeylJetProductEnvelope] using
    SheetRescaling.WeylTensorTransport.radial_transport R C
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.ThetaAndUpperPeriodDescent
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField
open scoped Classical BigOperators
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem digitRight_inverse_fixed {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) (g : Group R) :
    T.theta v (g * (digitRight R m u y d)⁻¹) = T.theta v g ∧
      upper R Q.dq (T.theta v) (g * (digitRight R m u y d)⁻¹) = upper R Q.dq (T.theta v) g := by
  have hk : ∀ w, (digitRightTuple R m u y d)⁻¹ w ∈ exteriorFactor R w := by
    intro w
    rw [RestrictedProduct.inv_apply]
    exact (exteriorFactor R w).inv_mem (digitRightTuple_mem R m u y d w)
  have he : (digitRight R m u y d)⁻¹ =
      KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
          (digitRightTuple R m u y d)⁻¹) := by simp only [digitRight, map_inv]
  rw [he]
  exact ⟨theta_full_exterior R T v _ hk g, upper_full_exterior R T v _ hk g⟩

theorem signed_term_reindex {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (u : R.A.U) (b : Bool) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    T.theta v (signedArgument R m b (R.A.diagonal (u.val ^ 6) * y) (digitReindex R m u d)) =
      T.theta v (signedArgument R m b y d) ∧
    upper R Q.dq (T.theta v)
      (signedArgument R m b (R.A.diagonal (u.val ^ 6) * y) (digitReindex R m u d)) =
      upper R Q.dq (T.theta v) (signedArgument R m b y d) := by
  cases b
  · rw [signedArgument_reindex_false]
    have hh := digitRight_inverse_fixed R T v m u y d
      (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u.val ^ 6)⁻¹) * signedArgument R m false y d)
    rw [hh.1, hh.2]
    have ht := theta_rational_diagonal R T v ((u.val ^ 6)⁻¹) (signedArgument R m false y d)
    have hu := upper_rational_diagonal R T v ((u.val ^ 6)⁻¹) (signedArgument R m false y d)
    simpa only [map_inv] using And.intro ht hu
  · rw [signedArgument_reindex_true]
    have hh := digitRight_inverse_fixed R T v m u y d
      (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u.val ^ 6)) * signedArgument R m true y d)
    rw [hh.1, hh.2]
    exact ⟨theta_rational_diagonal R T v (u.val ^ 6) _, upper_rational_diagonal R T v (u.val ^ 6) _⟩

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.SUnitReindexing
section







noncomputable section
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.ThetaExpansion.QuotientDescent
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def digitReindex (m : ThetaReflectionData.Row R.A) (u : R.A.U) : Digits R m ≃ Digits R m :=
  ThetaDigitDescent.reindex R.A (ThetaDigitAverage.rowPrimes R.A m.val m.property)
    (fun p hp => ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp hp).1) u

open _root_.DedekindZetaZeroFree.ThetaDigitDescent renaming sexticFourierMask_mul_eq → sexticFourierMask_mul_eq
open _root_.DedekindZetaZeroFree.ThetaDigitDescent renaming chi_sixth_pow_eq_one → chi_sixth_pow_eq_one

theorem digitWeight_reindex (m : ThetaReflectionData.Row R.A) (u : R.A.U) (d : Digits R m) :
    digitWeight R m (digitReindex R m u d) = digitWeight R m d := by
  unfold digitWeight
  apply Finset.prod_congr rfl
  intro p _
  let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
  let z : (ThetaDigitAverage.Residue p.val)ˣ :=
    Units.map (ThetaDigitDescent.residueComparison R.A p.val hp).symm.toRingHom.toMonoidHom
      (Units.map (Ideal.Quotient.mk _).toMonoidHom (R.A.unitEquiv u))
  have hz : ThetaDigitDescent.residueSixthUnit R.A p.val hp u = z ^ 6 := by
    simp only [ThetaDigitDescent.residueSixthUnit, z, map_pow]
  have ho : orderOf (ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩) = 6 :=
    DHCubic.orderOf_normalizedSextic_complex F R.A p.val hp R.σ _
      (DHCubic.existsUnique_normalizedSextic F R.A p.val hp).exists.choose_spec
  have hchi : ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩
      (ThetaDigitDescent.residueSixthUnit R.A p.val hp u) = 1 := by
    rw [hz, Units.val_pow_eq_pow_val]
    exact chi_sixth_pow_eq_one _ ho z.ne_zero
  change sexticFourierMask _ _ _
    ((ThetaDigitDescent.residueSixthUnit R.A p.val hp u : ThetaDigitAverage.Residue p.val) * d p) = _
  exact sexticFourierMask_mul_eq _ _ ho hchi _ _

theorem selected_theta_digit_reindex {N : TraceHaarTransport R} (C : JointMellinGaussianSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (u : R.A.U)
    (b : Bool) (y : R.A.G) (d : Digits R m) :
    C.realization.theta v (signedArgument R m b (R.A.diagonal (u.val ^ 6) * y)
      (digitReindex R m u d)) =
    C.realization.theta v (signedArgument R m b y d) := by
  exact (DedekindZetaZeroFree.DigitMasks.signed_term_reindex R C.realization v m u b y d).1
end DedekindZetaZeroFree.ThetaExpansion.QuotientDescent

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.UpperPeriodDigitReindexing
section






noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.ThetaExpansion.QuotientDescent
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem selected_upper_digit_reindex {N : TraceHaarTransport R} (C : JointMellinGaussianSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (u : R.A.U)
    (b : Bool) (y : R.A.G) (d : Digits R m) :
    (Integrable (fun q => C.realization.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
        signedArgument R m b (R.A.diagonal (u.val ^ 6) * y) (digitReindex R m u d))) C.sources.dq ∧
     Integrable (fun q => C.realization.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
        signedArgument R m b y d)) C.sources.dq) ∧
    upper R C.sources.dq (C.realization.theta v)
      (signedArgument R m b (R.A.diagonal (u.val ^ 6) * y) (digitReindex R m u d)) =
    upper R C.sources.dq (C.realization.theta v) (signedArgument R m b y d) := by
  refine ⟨⟨C.constantTerm.integrable v _, C.constantTerm.integrable v _⟩, ?_⟩
  exact (DedekindZetaZeroFree.DigitMasks.signed_term_reindex R C.realization v m u b y d).2
end DedekindZetaZeroFree.ThetaExpansion.QuotientDescent

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteWeylSupport
section







noncomputable section
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

theorem finite_trace_value (q : KPFinitePlace F) (t : q.adicCompletion F) :
    adelicTraceQuotientCharacter F (QuotientAddGroup.mk
      (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t)) =
      localFiniteCharacter F q t := by
  exact (adelicTraceQuotientCharacter_mk F _).trans
    (adelicTraceCharacter_finite_single F q t)

def finiteTrace (q : KPFinitePlace F) : ContinuousAddChar (q.adicCompletion F) where
  toAddChar :=
    { toFun := fun t => (localFiniteCharacter F q t : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intros; simp [AddChar.map_add_eq_mul] }
  continuous_toFun := continuous_subtype_val.comp (continuous_localFiniteCharacter F q)
  unitary := fun t => Circle.norm_coe _

def finiteEll (q : KPFinitePlace F) : CanonicalSmoothModule
    (actualLocal R C.factorization.finiteData (Sum.inr q)) →L[ℂ] ℂ :=
  let f := (C.factorization.ell (Sum.inr q)).comp
    (canonicalSmoothModuleEquiv (actualLocal R C.factorization.finiteData (Sum.inr q))).toLinearMap
  ⟨f, canonicalSmoothModule_linear_continuous f⟩

theorem finiteEll_whittaker (v : R.A.UnitQuotient)
    (s : RestrictedTensorSimple.Level C.factorization.bad)
    (x : ∀ p : s.val, actualLocal R C.factorization.finiteData p)
    (hx : C.factorization.selected v = RestrictedTensorSimple.stageInclusion _
      C.factorization.references C.factorization.bad s (PiTensorProduct.tprod ℂ x))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val) :
    finiteEll R C q ∈ localWhittakerSpace (Multiplicative (q.adicCompletion F))
      (CanonicalSmoothModule (actualLocal R C.factorization.finiteData (Sum.inr q)))
      ((canonicalSmoothRepresentation
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
          R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
          (C.factorization.finiteData q).inducing.polarization
          (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer)).comp
        (KPLocalJacquetImage.root (C.factorization.finiteData q).inducing.borel))
      (finiteTrace (F := F) q).toAddChar.toMonoidHom := by
  intro t b
  have h := selected_ell_root R C v s x hx q hq t.toAdd b
  rw [finite_trace_value] at h
  have hr := ((C.factorization.finiteData q).inducing.openCell
    (C.factorization.finiteData q).inducing.polarization).upper_eq t.toAdd
  change C.factorization.ell (Sum.inr q)
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
      R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
      (C.factorization.finiteData q).inducing.polarization
      (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
      ((C.factorization.finiteData q).inducing.borel.upperRoot t) b) = _
  change ((C.factorization.finiteData q).inducing.borel.upperRoot t :
    KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) = _ at hr
  rw [hr]
  exact h

theorem localWeyl_small_norm (v : R.A.UnitQuotient) (p : R.A.Sf) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : (p.val.adicCompletion F)ˣ,
      ‖(z : p.val.adicCompletion F)‖ ≤ 1 →
      ‖ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) z‖ ≤
        D * Real.rpow ‖(z : p.val.adicCompletion F)‖ (1 / 4 : ℝ) := by
  obtain ⟨s, x, hs, hx⟩ := C.factorization.selected_frozen_stage v
  have hp : Sum.inr p.val ∈ s.val := by
    rw [hs]
    exact (C.factorization.bad_exact _).mpr (Or.inr ⟨p.val, rfl, p.property⟩)
  let ρ := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
    R.A.primitive_zeta12 p.val (C.factorization.finiteData p.val).inducing
    (C.factorization.finiteData p.val).inducing.polarization
    (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer
  let φ : CanonicalSmoothModule (actualLocal R C.factorization.finiteData (Sum.inr p.val)) :=
    ρ (KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) (x ⟨Sum.inr p.val, hp⟩)
  obtain ⟨B, hB, hb⟩ := KPInterface.ActualFiniteOutputSteps.actual_small_norm_decay_canonical
    R.A.zeta12 R.A.primitive_zeta12 p.val (C.factorization.finiteData p.val).inducing
    (C.factorization.finiteData p.val).inducing.polarization
    (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer
    (finiteTrace p.val) (finiteEll R C p.val) (finiteEll_whittaker R C v s x hx p.val hp)
    φ (1 / 4) (by norm_num) (by norm_num)
  have hd : 0 < ‖C.factorization.ell (Sum.inr p.val) (x ⟨Sum.inr p.val, hp⟩)‖ :=
    norm_pos_iff.mpr (selected_tensor_nonzero R C v s x hx ⟨Sum.inr p.val, hp⟩)
  refine ⟨B / ‖C.factorization.ell (Sum.inr p.val) (x ⟨Sum.inr p.val, hp⟩)‖,
    div_pos hB hd, ?_⟩
  intro z hz
  rw [localWeylValue_eq R C v s x hx p.val hp, norm_div]
  have h := hb z (norm_pos_iff.mpr z.ne_zero) hz
  have he : (finiteEll R C p.val)
      (canonicalSmoothRepresentation ρ (KPPGLLocalCover.A F R.A.zeta12
        R.A.primitive_zeta12 (Sum.inr p.val) z) φ) =
      C.factorization.ell (Sum.inr p.val)
        (ρ (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z *
          KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
          (x ⟨Sum.inr p.val, hp⟩)) := by
    simp only [finiteEll, ContinuousLinearMap.coe_mk', LinearMap.comp_apply,
      canonicalSmoothModuleEquiv, LinearEquiv.refl_apply,
      canonicalSmoothRepresentation, φ, map_mul, Module.End.mul_apply]
    rfl
  change ‖(finiteEll R C p.val) (canonicalSmoothRepresentation ρ
    (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z) φ)‖ ≤ _ at h
  rw [he] at h
  exact (div_le_div_of_nonneg_right h hd.le).trans_eq (by ring)

abbrev finiteAction (q : KPFinitePlace F) :=
  KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
    R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
    (C.factorization.finiteData q).inducing.polarization
    (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer

def finiteRoot (q : KPFinitePlace F) : AddChar (q.adicCompletion F)
    (KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) where
  toFun := KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
  map_zero_eq_one' := by simp [KPPGLLocalCover.N, KPStandardLocalRootLifts.N_zero]
  map_add_eq_mul' := KPPGLLocalCover.N_add F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)

theorem finite_trace_nontrivial (q : KPFinitePlace F) : localFiniteCharacter F q ≠ 1 := by
  intro h
  apply one_ne_zero (α := q.adicCompletion F)
  apply (localFiniteCharacter_nondegenerate F q 1).mp
  intro z
  simp [h]

theorem finite_conjugacy (q : KPFinitePlace F) (z : (q.adicCompletion F)ˣ)
    (t : q.adicCompletion F) :
    KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) z * finiteRoot R q t =
      finiteRoot R q ((z : q.adicCompletion F) * t) *
        KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) z := by
  have h := (KPCorrectedBruhatLifts.quotient_upper_diagonal F R.A.zeta12
    R.A.primitive_zeta12 (Sum.inr q) ((z : q.adicCompletion F) * t) z).symm
  rw [mul_div_cancel_left₀ t z.ne_zero] at h
  exact h

theorem localWeyl_locallyConstant (v : R.A.UnitQuotient) (p : R.A.Sf) :
    IsLocallyConstant (fun z => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) z) := by
  obtain ⟨s, x, hs, hx⟩ := C.factorization.selected_frozen_stage v
  have hp : Sum.inr p.val ∈ s.val := by
    rw [hs]
    exact (C.factorization.bad_exact _).mpr (Or.inr ⟨p.val, rfl, p.property⟩)
  have hsmooth := smoothRepresentation_orbit_isLocallyConstant (finiteAction R C p.val)
    (KPRankOneShellRepair.actualCanonicalImage_smooth F R.A.zeta12
      R.A.primitive_zeta12 p.val (C.factorization.finiteData p.val).inducing
      (C.factorization.finiteData p.val).inducing.polarization
      (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer)
  have ha := (KPPGLLocalCover.finite_lifts_continuous F R.A.zeta12 R.A.primitive_zeta12 p.val
    (KPAdelicCoverRestrictedProduct.depth F R.A.zeta12 R.A.primitive_zeta12 p.val)
    (KPAdelicCoverRestrictedProduct.depth_admissible F R.A.zeta12 R.A.primitive_zeta12 p.val)).2.2
  have hl := KPFiniteLocal.whittakerValue_locallyConstant (finiteAction R C p.val) hsmooth
    (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) ha
    (C.factorization.ell (Sum.inr p.val))
    (finiteAction R C p.val (KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
      (x ⟨Sum.inr p.val, hp⟩))
  have he : (fun z => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) z) =
      (fun z => KPFiniteLocal.whittakerValue (finiteAction R C p.val)
        (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
        (C.factorization.ell (Sum.inr p.val))
        (finiteAction R C p.val (KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
          (x ⟨Sum.inr p.val, hp⟩)) z /
        C.factorization.ell (Sum.inr p.val) (x ⟨Sum.inr p.val, hp⟩)) := by
    funext z
    rw [localWeylValue_eq R C v s x hx p.val hp]
    simp only [KPFiniteLocal.whittakerValue, map_mul, Module.End.mul_apply]
  rw [he]
  exact hl.comp (fun b => b / C.factorization.ell (Sum.inr p.val) (x ⟨Sum.inr p.val, hp⟩))

theorem localWeyl_support (v : R.A.UnitQuotient) (p : R.A.Sf) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : (p.val.adicCompletion F)ˣ,
      M < ‖(z : p.val.adicCompletion F)‖ →
        ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) z = 0 := by
  obtain ⟨s, x, hs, hx⟩ := C.factorization.selected_frozen_stage v
  have hp : Sum.inr p.val ∈ s.val := by
    rw [hs]
    exact (C.factorization.bad_exact _).mpr (Or.inr ⟨p.val, rfl, p.property⟩)
  have hsmooth := smoothRepresentation_orbit_isLocallyConstant (finiteAction R C p.val)
    (KPRankOneShellRepair.actualCanonicalImage_smooth F R.A.zeta12
      R.A.primitive_zeta12 p.val (C.factorization.finiteData p.val).inducing
      (C.factorization.finiteData p.val).inducing.polarization
      (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer)
  have hn := (KPPGLLocalCover.finite_lifts_continuous F R.A.zeta12 R.A.primitive_zeta12 p.val
    (KPAdelicCoverRestrictedProduct.depth F R.A.zeta12 R.A.primitive_zeta12 p.val)
    (KPAdelicCoverRestrictedProduct.depth_admissible F R.A.zeta12 R.A.primitive_zeta12 p.val)).1
  have hWh : ∀ t b, C.factorization.ell (Sum.inr p.val)
      (finiteAction R C p.val (finiteRoot R p.val t) b) =
      (localFiniteCharacter F p.val t : ℂ) * C.factorization.ell (Sum.inr p.val) b := by
    intro t b
    have h := selected_ell_root R C v s x hx p.val hp t b
    rw [finite_trace_value] at h
    exact h
  obtain ⟨M, hM, hm⟩ := KPFiniteLocal.generic_fixed_vector_support p.val
    (finiteAction R C p.val) hsmooth (finiteRoot R p.val) hn
    (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (finite_conjugacy R p.val) (localFiniteCharacter F p.val) (finite_trace_nontrivial p.val)
    (C.factorization.ell (Sum.inr p.val)) hWh
    (finiteAction R C p.val (KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
      (x ⟨Sum.inr p.val, hp⟩))
  refine ⟨M, hM, fun z hz => ?_⟩
  rw [localWeylValue_eq R C v s x hx p.val hp]
  have h := hm z hz
  simp only [KPFiniteLocal.whittakerValue, ← Module.End.mul_apply, ← map_mul] at h
  rw [h, zero_div]

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteWeylUniformBounds
section






noncomputable section
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem norm_annulus_isCompact {K : Type*} [NormedField K] [ProperSpace K]
    (l u : ℝ) (hl : 0 < l) :
    IsCompact {y : Kˣ | l ≤ ‖(y : K)‖ ∧ ‖(y : K)‖ ≤ u} := by
  have hc2 : IsCompact (MulOpposite.opHomeomorph.symm ⁻¹' Metric.closedBall (0 : K) l⁻¹) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr (isCompact_closedBall (0 : K) l⁻¹)
  have hc := (isCompact_closedBall (0 : K) u).prod hc2
  have hpre := Units.isClosedEmbedding_embedProduct.isCompact_preimage hc
  have heq : (Units.embedProduct K) ⁻¹'
      (Metric.closedBall (0 : K) u ×ˢ
        (MulOpposite.opHomeomorph.symm ⁻¹' Metric.closedBall (0 : K) l⁻¹)) =
      {y : Kˣ | l ≤ ‖(y : K)‖ ∧ ‖(y : K)‖ ≤ u} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall, dist_zero_right,
      Units.embedProduct, MulOpposite.unop_op]
    change (‖(y : K)‖ ≤ u ∧ ‖(↑y⁻¹ : K)‖ ≤ l⁻¹) ↔ (l ≤ ‖(y : K)‖ ∧ ‖(y : K)‖ ≤ u)
    rw [show ‖(↑y⁻¹ : K)‖ = ‖(y : K)‖⁻¹ by simp]
    have hy : 0 < ‖(y : K)‖ := norm_pos_iff.mpr y.ne_zero
    rw [inv_le_inv₀ hy hl]
    exact and_comm
  rwa [heq] at hpre

theorem finite_weyl_bounds (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) :
    ∃ M D : ℝ, 0 < M ∧ 0 ≤ D ∧ ∀ v (p : R.A.Sf) (z : (p.val.adicCompletion F)ˣ),
      ‖ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) z‖ ≤
        D * finitePowerMajorant M ‖(z : p.val.adicCompletion F)‖ := by
  haveI : Finite R.A.UnitQuotient := C.sources.finite_companions
  letI : Fintype R.A.UnitQuotient := Fintype.ofFinite _
  let I := R.A.UnitQuotient × R.A.Sf
  have hsupport (i : I) := localWeyl_support R C i.1 i.2
  have hsmall (i : I) := localWeyl_small_norm R C i.1 i.2
  choose m hm hcut using hsupport
  choose d hd hdec using hsmall
  let M : ℝ := 1 + ∑ i : I, m i
  have hsum : 0 ≤ ∑ i : I, m i := Finset.sum_nonneg fun i _ => (hm i).le
  have hM : 0 < M := by dsimp [M]; linarith
  have hmM (i : I) : m i ≤ M := by
    have h := Finset.single_le_sum (fun j _ => (hm j).le) (Finset.mem_univ i)
    dsimp [M]; linarith
  have hann (i : I) : ∃ b : ℝ, ∀ z : (i.2.val.adicCompletion F)ˣ,
      1 ≤ ‖(z : i.2.val.adicCompletion F)‖ → ‖(z : i.2.val.adicCompletion F)‖ ≤ M →
      ‖ThetaExpansion.normalizedLocalWeylValue R C i.1 (Sum.inr i.2.val) z‖ ≤ b := by
    have hc := norm_annulus_isCompact (K := i.2.val.adicCompletion F) 1 M zero_lt_one
    obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn
      (localWeyl_locallyConstant R C i.1 i.2).continuous.continuousOn
    exact ⟨b, fun z h1 h2 => hb z ⟨h1, h2⟩⟩
  choose b hb using hann
  let D : ℝ := ∑ i : I, (d i + max (b i) 0)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => add_nonneg (hd i).le (le_max_right _ _)
  have hdD (i : I) : d i ≤ D := by
    have hh := Finset.single_le_sum
      (fun j _ => add_nonneg (hd j).le (le_max_right (b j) 0)) (Finset.mem_univ i)
    exact (le_add_of_nonneg_right (le_max_right (b i) 0)).trans hh
  have hbD (i : I) : b i ≤ D := by
    have hh := Finset.single_le_sum
      (fun j _ => add_nonneg (hd j).le (le_max_right (b j) 0)) (Finset.mem_univ i)
    exact (le_max_left _ _).trans ((le_add_of_nonneg_left (hd i).le).trans hh)
  refine ⟨M, D, hM, hD, ?_⟩
  intro v p z
  have hzpos : 0 < ‖(z : p.val.adicCompletion F)‖ := norm_pos_iff.mpr z.ne_zero
  by_cases hzM : ‖(z : p.val.adicCompletion F)‖ ≤ M
  · rw [finitePowerMajorant, if_pos hzM]
    by_cases hz1 : ‖(z : p.val.adicCompletion F)‖ ≤ 1
    · exact (hdec (v, p) z hz1).trans
        (mul_le_mul_of_nonneg_right (hdD (v, p)) (Real.rpow_nonneg hzpos.le _))
    · have h := hb (v, p) z (not_le.mp hz1).le hzM
      have hr : 1 ≤ Real.rpow ‖(z : p.val.adicCompletion F)‖ (1 / 4 : ℝ) :=
        Real.one_le_rpow (not_le.mp hz1).le (by norm_num)
      exact (h.trans (hbD (v, p))).trans (by simpa using mul_le_mul_of_nonneg_left hr hD)
  · rw [finitePowerMajorant, if_neg hzM,
      hcut (v, p) z ((hmM (v, p)).trans_lt (not_le.mp hzM)), norm_zero, mul_zero]

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteWeylCoefficientBounds
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem finite_weyl_value_bounds (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) :
    ∃ M D : ℝ, 0 < M ∧ 0 ≤ D ∧ ∀ v (p : R.A.Sf) (z : (p.val.adicCompletion F)ˣ),
      ‖normalizedLocalWeylValue R C v (Sum.inr p.val) z‖ ≤
        D * finitePowerMajorant M ‖(z : p.val.adicCompletion F)‖ := by
  exact SheetRescaling.finite_weyl_bounds R C
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.WeylJetProductMajorants
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem radial_sheet_jet_product_majorant (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) :
    ∀ A : ℝ, 0 < A → ∃ M D : ℝ, 0 < M ∧ 0 ≤ D ∧
      ∀ v κ (j : ℕ), j ≤ 2 → ∀ u : ℝ, ∀ y : R.A.G1,
        ‖iteratedDeriv j (fun t => radialSheetIntegrand R C v κ t y) u‖ ≤
          D * sheetProductPowerMajorant R M A
            (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)) := by
  intro A hA
  obtain ⟨M, Df, hM, hDf, hf⟩ := finite_weyl_value_bounds R C
  obtain ⟨Da, hDa, ha⟩ := complex_weyl_jet_bounds R C A hA
  obtain ⟨Dt, hDt, ht⟩ := radial_sheet_jets_le_weyl_product_envelope R C
  let Cf := Df ^ Fintype.card R.A.Sf
  let Ca := (Fintype.card (InfinitePlace F → Fin 3) : ℝ) *
    Da ^ Fintype.card (InfinitePlace F)
  have hCf : 0 ≤ Cf := pow_nonneg hDf _
  have hCa : 0 ≤ Ca := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDa _)
  have hfb (v : R.A.UnitQuotient) (z : R.A.G) :
      finiteWeylProductEnvelope R C v z ≤
        Cf * ∏ p : R.A.Sf, finitePowerMajorant M ‖(z.2 p : p.val.adicCompletion F)‖ := by
    calc
      _ ≤ ∏ p : R.A.Sf, Df * finitePowerMajorant M ‖(z.2 p : p.val.adicCompletion F)‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hf v p (z.2 p))
      _ = _ := by simp [Cf, Finset.prod_mul_distrib]
  have hab (v : R.A.UnitQuotient) (z : R.A.G) :
      archWeylJetProductEnvelope R C v z ≤
        Ca * ∏ w : InfinitePlace F, archPowerMajorant A (‖(z.1 w : w.Completion)‖ ^ 2) := by
    calc
      _ ≤ ∑ a : InfinitePlace F → Fin 3,
          ∏ w : InfinitePlace F, Da * archPowerMajorant A (‖(z.1 w : w.Completion)‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro a _
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun w _ => ha v w (a w).val (by omega) (z.1 w))
      _ = _ := by simp [Ca, Finset.prod_mul_distrib]; ring
  refine ⟨M, Dt * (Cf * Ca), hM, mul_nonneg hDt (mul_nonneg hCf hCa), ?_⟩
  intro v κ j hj u y
  let z := y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)
  have hprod := mul_le_mul (hfb v z) (hab v z)
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg hCf (Finset.prod_nonneg fun p _ =>
      finitePowerMajorant_nonneg M _ (norm_nonneg _)))
  calc
    _ ≤ Dt * (finiteWeylProductEnvelope R C v z * archWeylJetProductEnvelope R C v z) :=
      ht v κ j hj u y
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod hDt
    _ = _ := by dsimp [sheetProductPowerMajorant, z]; ring
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.CompactQuotientWeights
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources ThetaProfileHaarSheets ThetaSheetExactUnfolding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def compactWeight {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then 1 else 0) *
    (P.branch v y)⁻¹

theorem compactWeight_measurable {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) : Measurable (compactWeight R P v) := by
  exact thetaWeight_measurable R P v

theorem compactWeight_norm_le {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : ‖compactWeight R P v y‖ ≤ 1 := by
  unfold compactWeight
  rw [norm_mul, norm_inv, branch_norm R P, inv_one, mul_one]
  split_ifs <;> simp

theorem sheet_out_eq_of_descent (A : SArithmeticData F) (l : PositiveAxis)
    (f : A.G → ℂ)
    (hdesc : ∀ (γ : A.Gamma) y, f (γ.val * y) = f y)
    (y : Sheet A l) : f (Quotient.out (sheetProjection A l y)).val = f y.val := by
  have he : sheetProjection A l (Quotient.out (sheetProjection A l y)) =
      sheetProjection A l y := Quotient.out_eq _
  have hr : MulAction.orbitRel A.Gamma1 (Sheet A l)
      (Quotient.out (sheetProjection A l y)) y := Quotient.exact he
  obtain ⟨γ, hγ⟩ := hr
  have hg : γ.val.val ∈ A.Gamma := γ.property
  have hv := congrArg Subtype.val hγ
  change γ.val.val * y.val = (Quotient.out (sheetProjection A l y)).val at hv
  rw [← hv]
  exact hdesc ⟨γ.val.val, hg⟩ y.val

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.WeightedUpperQuotientIntegrability
section







noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
open DedekindZetaZeroFree.ThetaProfileHaarSheets DedekindZetaZeroFree.ThetaSheetExactUnfolding
namespace DedekindZetaZeroFree.ThetaExpansion.QuotientDescent
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_upper_quotient_integrable
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (C : JointMellinGaussianSources R N)
    (hdesc : ∀ v m b (γ : R.A.Gamma) y,
      weightedUpper R C.sources C.realization C.packet v m b (γ.val * y) =
        weightedUpper R C.sources C.realization C.packet v m b y) :
    ∀ v m b l, letI := C.transport.groupHaar_isHaar;
      Integrable (quotientUpper R C.sources C.realization C.packet v m b l)
        (sheetQuotientHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
  intro v m b l
  letI := C.transport.groupHaar_isHaar
  apply DedekindZetaZeroFree.DigitMasks.quotient_integrable_of_continuous_bdd_weight
    R.A C.packet.v₀ C.transport.groupHaar l
    (upperDigits R C.sources C.realization v m b)
    (DedekindZetaZeroFree.DigitMasks.compactWeight R C.packet v)
    (quotientUpper R C.sources C.realization C.packet v m b l)
    (DedekindZetaZeroFree.DigitMasks.upperDigits_continuous R C.realization v m b)
    (DedekindZetaZeroFree.DigitMasks.compactWeight_measurable R C.packet v)
    (DedekindZetaZeroFree.DigitMasks.compactWeight_norm_le R C.packet v)
  intro y
  change weightedUpper R C.sources C.realization C.packet v m b
    (Quotient.out (sheetProjection R.A l y)).val = _
  rw [DedekindZetaZeroFree.DigitMasks.sheet_out_eq_of_descent R.A l
    (weightedUpper R C.sources C.realization C.packet v m b) (hdesc v m b)]
  rfl
end DedekindZetaZeroFree.ThetaExpansion.QuotientDescent

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.GaussianSmoothing
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.GaussianSmoothing
open MomentSources ThetaProfileHaarSheets
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

 instance instContinuousMulGaussianSmoothingPositiveAxis : ContinuousMul PositiveAxis :=
  ⟨(continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _⟩
 instance instMeasurableMulGaussianSmoothingPositiveAxis : MeasurableMul PositiveAxis :=
  ⟨fun _ => (continuous_const.mul continuous_id).measurable,
    fun _ => (continuous_id.mul continuous_const).measurable⟩
 instance instLocallyCompactSpaceGaussianSmoothingPositiveAxis : LocallyCompactSpace PositiveAxis := isOpen_Ioi.locallyCompactSpace

private lemma reciprocal_cancel (C A : ℝ) (r : ℕ) (hC : 0 < C) (hA : 0 < A)
    (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
    thetaProfileReciprocalMellinFactor C A r s *
      ((C : ℂ) * (A : ℂ)^s * (Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6))^r) = 1 := by
  have h1 : Complex.Gamma (s+5/6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2 : Complex.Gamma (s+7/6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hc : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have ha : (A : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr hA.ne'))
  simp only [thetaProfileReciprocalMellinFactor, reciprocalGamma,
    Complex.cpow_neg, ← mul_inv, inv_pow]
  have hg := pow_ne_zero r (mul_ne_zero h1 h2)
  calc
    _ = ((C : ℂ)⁻¹ * C) * (((A : ℂ)^s)⁻¹ * (A : ℂ)^s) *
      (((Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6))^r)⁻¹ *
        (Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6))^r) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hc, inv_mul_cancel₀ ha, inv_mul_cancel₀ hg]; ring

private lemma axis_cpow (x : PositiveAxis) (s : ℂ) :
    (x.val : ℂ)^s = Complex.exp ((Real.log x.val : ℂ)*s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr x.property.ne'),
    ← Complex.ofReal_log x.property.le]

private lemma gaussian_contour (u : ℝ) :
    (1/(2*Real.pi) : ℝ) •
      (∫ t : ℝ, Complex.exp (-(t : ℂ)^2) * Complex.exp (-(t : ℂ)*Complex.I*u)) =
        (Real.exp (-u^2/4)/(2*Real.sqrt Real.pi) : ℝ) := by
  have h := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) (-Complex.I*u) 0
  have he : (fun t : ℝ => Complex.exp (-(t : ℂ)^2) * Complex.exp (-(t : ℂ)*Complex.I*u)) =
      fun t : ℝ => Complex.exp ((-1 : ℂ)*t^2 + (-Complex.I*u)*t + 0) := by
    funext t
    rw [← Complex.exp_add]; congr 1; ring
  rw [he, h]
  have hs : ((Real.pi : ℂ)/ -(-1 : ℂ))^(1/2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    simp only [neg_neg, div_one]
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le (1/2 : ℝ), Real.sqrt_eq_rpow]
  have hx : (0 : ℂ) - (-Complex.I*u)^2/(4*(-1)) = (-u^2/4 : ℝ) := by
    push_cast; simp only [mul_pow, neg_pow_two, Complex.I_sq]; ring
  rw [hs, hx, ← Complex.ofReal_exp, Complex.real_smul]
  push_cast
  have hn : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hp : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt Real.pi_pos.le).symm
  rw [hp]; field_simp

theorem C0_pos (N : TraceHaarTransport R) (P : Packet R Q) : 0 < P.C₀ := by
  rw [C0_exact N P]
  exact polarC0_pos N P

theorem positiveSheet_pos (N : TraceHaarTransport R) (P : Packet R Q) (x : PositiveAxis) :
    0 < P.positiveSheet x := by
  rw [positiveSheet_eq N P]
  exact sheet_pos N P x

theorem positiveSheet_nonneg (N : TraceHaarTransport R) (P : Packet R Q) (x : PositiveAxis) :
    0 ≤ P.positiveSheet x := by
  rw [positiveSheet_eq N P]
  exact integral_nonneg (fun z => radial_nonneg P _)

theorem positiveSheet_continuous (N : TraceHaarTransport R) (P : Packet R Q) :
    Continuous P.positiveSheet := by
  rw [positiveSheet_eq N P]
  exact continuous_sheet N P

theorem positiveSheet_integrable (N : TraceHaarTransport R) (P : Packet R Q) :
    Integrable P.positiveSheet positiveHaar := by
  have hi := Complex.reCLM.integrable_comp ((sheet_mellin N P 0 (by norm_num)).1)
  simpa using hi

theorem gaussian_smoothing (N : TraceHaarTransport R) (P : Packet R Q) (x : PositiveAxis) :
    Integrable (fun t : PositiveAxis => P.kernel t.val *
      (P.positiveSheet ⟨x.val*t.val, mul_pos x.property t.property⟩ : ℂ)) positiveHaar ∧
    (∫ t : PositiveAxis, P.kernel t.val *
      (P.positiveSheet ⟨x.val*t.val, mul_pos x.property t.property⟩ : ℂ) ∂positiveHaar) =
      (thetaReflectionGaussian x.val : ℂ) := by
  have hC := C0_pos N P
  have hA := P.A₀_pos
  have hr : 1 ≤ Fintype.card (InfinitePlace F) := Fintype.card_pos_iff.mpr ⟨P.v₀⟩
  have hVcont := positiveSheet_continuous N P
  have hVpos := positiveSheet_nonneg N P
  have hVint := positiveSheet_integrable N P
  have hVmellin (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
      (∫ t : PositiveAxis, (P.positiveSheet t : ℂ)*(t.val : ℂ)^s ∂positiveHaar) =
        (P.C₀ : ℂ)*(P.A₀ : ℂ)^s *
          (Complex.Gamma (s+5/6)*Complex.Gamma (s+7/6))^Fintype.card (InfinitePlace F) := by
    rw [C0_exact N P]
    exact (sheet_mellin N P s hs).2
  have hkernel : Continuous (fun t : PositiveAxis => P.kernel t.val) :=
    (thetaProfileGaussianKernel_continuousOn _ _ _ hC hA hr).comp_continuous
      continuous_subtype_val (fun t => t.property)
  have habs : Integrable (fun t : PositiveAxis => ‖P.kernel t.val‖ * P.positiveSheet (x*t)) positiveHaar := by
    obtain ⟨B, hB, hb⟩ := thetaProfileGaussianKernel_rpow_bound P.C₀ P.A₀
      (Fintype.card (InfinitePlace F)) hC hA hr 0
    have hc : Continuous (fun t : PositiveAxis => ‖P.kernel t.val‖ * P.positiveSheet (x*t)) :=
      hkernel.norm.mul (hVcont.comp (continuous_const.mul continuous_id))
    exact ((hVint.comp_mul_left x).const_mul B).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hVpos _))]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Packet.kernel] using hb t.val t.property) (hVpos _)))
  refine ⟨?_, ?_⟩
  · apply (integrable_norm_iff ?_).mp
    · convert habs using 1
      funext t
      change ‖P.kernel t.val * (P.positiveSheet (x*t) : ℂ)‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hVpos _)]
    · exact (hkernel.mul (Complex.continuous_ofReal.comp
        (hVcont.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · let V := P.positiveSheet
    let C := P.C₀
    let A := P.A₀
    let r := Fintype.card (InfinitePlace F)
    let g := fun t : ℝ => Complex.exp (((t : ℂ)*Complex.I)^2) *
      thetaProfileReciprocalMellinFactor C A r ((t : ℂ)*Complex.I)
    have hg : Integrable g := by
      have hi := thetaProfileGaussianContour_integrable C A r hC hA hr 0 1 zero_lt_one
      change Integrable (fun t : ℝ => Complex.exp (((0 : ℂ)+t*Complex.I)^2) *
        thetaProfileReciprocalMellinFactor C A r ((0 : ℂ)+t*Complex.I) *
          (1 : ℂ)^((0 : ℂ)+t*Complex.I)) at hi
      simpa [g] using hi
    have hgc : Continuous g := by
      exact (Complex.continuous_exp.comp (by fun_prop)).mul
        ((thetaProfileReciprocalMellinFactor_differentiable C A r hC hA hr).continuous.comp (by fun_prop))
    let f : PositiveAxis → ℝ → ℂ := fun t u => g u * (t.val : ℂ)^((u : ℂ)*Complex.I) * (V (x*t) : ℂ)
    have hfcont : Continuous (Function.uncurry f) := by
      dsimp [f]
      apply Continuous.mul
      · apply Continuous.mul
        · exact hgc.comp continuous_snd
        · apply Continuous.cpow
          · exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
          · fun_prop
          · intro p; exact Or.inl p.1.property
      · exact Complex.continuous_ofReal.comp (hVcont.comp (continuous_const.mul continuous_fst))
    have hprod : Integrable (Function.uncurry f) (positiveHaar.prod volume) := by
      apply ((hVint.comp_mul_left x).mul_prod hg.norm).mono' hfcont.aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro p
      dsimp [Function.uncurry, f]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos p.1.property]
      simp [Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg (hVpos _), V, mul_comm]
    have hinner (t : PositiveAxis) : P.kernel t.val * (V (x*t) : ℂ) =
        (1/(2*Real.pi) : ℝ) • ∫ u : ℝ, f t u := by
      unfold Packet.kernel thetaProfileGaussianKernel thetaProfileGaussianContour
      simp only [thetaProfileGaussianContourIntegrand, Complex.ofReal_zero, zero_add]
      rw [smul_mul_assoc, ← integral_mul_const]
    have hshift (u : ℝ) : (∫ t : PositiveAxis, f t u ∂positiveHaar) =
        Complex.exp (-(u : ℂ)^2) * Complex.exp (-(u : ℂ)*Complex.I*Real.log x.val) := by
      let s : ℂ := (u : ℂ)*Complex.I
      have hs : s.re = 0 := by simp [s, Complex.mul_re]
      have hxn : (x.val : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr x.property.ne'))
      have hchange : (∫ t : PositiveAxis, (t.val : ℂ)^s * (V (x*t) : ℂ) ∂positiveHaar) =
          (x.val : ℂ)^(-s) * ∫ t : PositiveAxis, (V t : ℂ)*(t.val : ℂ)^s ∂positiveHaar := by
        rw [← integral_mul_left_eq_self (fun t : PositiveAxis => (V t : ℂ)*(t.val : ℂ)^s) x,
          ← integral_const_mul]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change _ = (x.val : ℂ)^(-s) * ((V (x*t) : ℂ)*((x.val*t.val : ℝ) : ℂ)^s)
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg x.property.le t.property.le,
          Complex.cpow_neg]
        calc
          _ = (((x.val : ℂ)^s)⁻¹ * (x.val : ℂ)^s) * ((t.val : ℂ)^s * (V (x*t) : ℂ)) := by
            rw [inv_mul_cancel₀ hxn, one_mul]
          _ = _ := by ring
      change (∫ t : PositiveAxis, g u * (t.val : ℂ)^s * (V (x*t) : ℂ) ∂positiveHaar) = _
      simp_rw [mul_assoc]
      rw [integral_const_mul, hchange, hVmellin s (by rw [hs]; norm_num)]
      have hcanc := reciprocal_cancel C A r hC hA s (by rw [hs]; norm_num)
      change (Complex.exp (s^2)*thetaProfileReciprocalMellinFactor C A r s) *
        ((x.val : ℂ)^(-s)*((C : ℂ)*(A : ℂ)^s *
          (Complex.Gamma (s+5/6)*Complex.Gamma (s+7/6))^r)) = _
      rw [show (Complex.exp (s^2)*thetaProfileReciprocalMellinFactor C A r s) *
          ((x.val : ℂ)^(-s)*((C : ℂ)*(A : ℂ)^s *
            (Complex.Gamma (s+5/6)*Complex.Gamma (s+7/6))^r)) =
          Complex.exp (s^2)*(x.val : ℂ)^(-s) *
            (thetaProfileReciprocalMellinFactor C A r s * ((C : ℂ)*(A : ℂ)^s *
              (Complex.Gamma (s+5/6)*Complex.Gamma (s+7/6))^r)) by ring,
        hcanc, mul_one, axis_cpow]
      congr 1
      · congr 1; simp [s, mul_pow, Complex.I_sq]
      · congr 1; dsimp [s]; ring
    change (∫ t : PositiveAxis, P.kernel t.val * (V (x*t) : ℂ) ∂positiveHaar) = _
    simp_rw [hinner]
    rw [integral_smul, integral_integral_swap hprod]
    simp_rw [hshift]
    rw [gaussian_contour, thetaReflectionGaussian_of_pos _ x.property]

theorem mellinGaussian (N : TraceHaarTransport R) (P : Packet R Q) : MellinGaussian R N Q P := by
  refine ⟨C0_exact N P, positive_sheet_integrable N P, C0_pos N P,
    fun s hs => (sheet_mellin N P s hs).1, ?_,
    fun x => (gaussian_smoothing N P x).1, fun x => (gaussian_smoothing N P x).2⟩
  intro s hs
  rw [C0_exact N P]
  exact (sheet_mellin N P s hs).2
end DedekindZetaZeroFree.GaussianSmoothing

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.OrbitSheetMassBounds
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def gammaEquiv : ThetaReflectionData.rationalGamma R.A ≃* R.A.Gamma1 :=
  MulEquiv.ofBijective
    ({ toFun := fun γ => ⟨⟨R.A.diagonal γ.val, R.A.Gamma_le_G1
          (Subgroup.mem_map.mpr ⟨γ.val, γ.property, rfl⟩)⟩,
          Subgroup.mem_map.mpr ⟨γ.val, γ.property, rfl⟩⟩
       map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one _
       map_mul' := by intro x y; apply Subtype.ext; apply Subtype.ext; exact map_mul _ _ _ } :
      ThetaReflectionData.rationalGamma R.A →* R.A.Gamma1)
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        apply Units.ext
        let w : InfinitePlace F := Classical.choice inferInstance
        have hw := congrArg (fun γ : R.A.Gamma1 => (γ.val.val.1 w : w.Completion)) h
        exact (algebraMap F w.Completion).injective hw
      · intro γ
        obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp γ.property
        refine ⟨⟨a, ha⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        exact he)

@[simp] lemma gammaEquiv_val (γ : ThetaReflectionData.rationalGamma R.A) :
    (gammaEquiv R γ).val.val = R.A.diagonal γ.val := rfl

end DedekindZetaZeroFree.OrbitFrequencies

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.UnmaskedAbsoluteSheetBounds
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem sheet_class_norm {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (P : Packet R Q) (v : R.A.UnitQuotient) (y : R.A.G) :
    ‖T.sheetIntegrand P v (QuotientGroup.mk' R.A.sixthPowers y) y‖ =
      ‖MomentSources.fourier R Q.dq (T.theta v)
        (diagonal R y * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)‖ := by
  have hself : R.probe.correction.H (QuotientGroup.mk' R.A.sixthPowers y)
      (QuotientGroup.mk' R.A.sixthPowers y) = 1 := by
    rw [R.probe.correction.H_actual, ← R.A.H_S6_on_representatives,
      R.A.H_S6_alternating]
    rfl
  simp only [Realization.sheetIntegrand, mul_inv_cancel,
    if_pos R.probe.correction.B.one_mem, hself, Units.val_one, map_one,
    one_pow, inv_one, one_mul, norm_mul, DigitMasks.branch_norm, one_mul]

theorem unmasked_full_sheet_integrable (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (H : SameResidueProfiles R Q T P) (v : R.A.UnitQuotient) (x : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    Integrable (fun y : Sheet R.A x => MomentSources.fourier R Q.dq (T.theta v)
      (diagonal R y.val * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12))
      (sheetHaar R.A P.v₀ N.groupHaar x) := by
  letI := N.groupHaar_isHaar
  letI := H.finite_classes
  letI : Fintype R.A.V := Fintype.ofFinite _
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  have hc : Continuous (fun y : Sheet R.A x => MomentSources.fourier R Q.dq (T.theta v)
      (diagonal R y.val * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)) :=
    (SheetRescaling.fourier_continuous T v).comp
      (((DigitMasks.diagonal_selected_continuous R).comp continuous_subtype_val).mul continuous_const)
  have hi := integrable_finsetSum Finset.univ (fun κ _ =>
    (selected_full_sheet_integrable R N T P H v κ x).norm)
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [] with y
  rw [← sheet_class_norm R T P v y.val]
  exact Finset.single_le_sum (fun κ _ => norm_nonneg (T.sheetIntegrand P v κ y.val))
    (Finset.mem_univ (QuotientGroup.mk' R.A.sixthPowers y.val))

theorem unmasked_full_sheet_norm_bound (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (H : SameResidueProfiles R Q T P) (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v (x : PositiveAxis),
      letI := N.groupHaar_isHaar;
      (∫ y : Sheet R.A x, ‖MomentSources.fourier R Q.dq (T.theta v)
        (diagonal R y.val * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)‖
        ∂sheetHaar R.A P.v₀ N.groupHaar x) ≤
      K * min (Real.rpow x.val (1 / 8)) (Real.rpow x.val (-B)) := by
  letI := H.finite_classes
  letI : Fintype R.A.V := Fintype.ofFinite _
  obtain ⟨K, hK, hb⟩ := selected_full_sheet_norm_bound R N T P H B hB
  refine ⟨Fintype.card R.A.V * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro v x
  letI := N.groupHaar_isHaar
  have hs := integrable_finsetSum Finset.univ (fun κ _ =>
    (selected_full_sheet_integrable R N T P H v κ x).norm)
  calc
    _ ≤ ∫ y : Sheet R.A x, ∑ κ : R.A.V, ‖T.sheetIntegrand P v κ y.val‖
        ∂sheetHaar R.A P.v₀ N.groupHaar x := by
      apply integral_mono (unmasked_full_sheet_integrable R N T P H v x).norm hs
      intro y
      dsimp only
      rw [← sheet_class_norm R T P v y.val]
      exact Finset.single_le_sum (fun κ _ => norm_nonneg (T.sheetIntegrand P v κ y.val))
        (Finset.mem_univ _)
    _ = ∑ κ : R.A.V, ∫ y : Sheet R.A x, ‖T.sheetIntegrand P v κ y.val‖
        ∂sheetHaar R.A P.v₀ N.groupHaar x :=
      integral_finsetSum _ (fun κ _ => (selected_full_sheet_integrable R N T P H v κ x).norm)
    _ ≤ ∑ κ : R.A.V, K * min (Real.rpow x.val (1 / 8)) (Real.rpow x.val (-B)) :=
      Finset.sum_le_sum (fun κ _ => hb v κ x)
    _ = _ := by simp [mul_assoc]

end DedekindZetaZeroFree.OrbitFrequencies

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SmoothingMassFubini
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem sheet_mass_coordinates (N : TraceHaarTransport R) (w : InfinitePlace F)
    (l : PositiveAxis) (f : Sheet R.A l → ℂ) :
    letI := N.groupHaar_isHaar;
    (∫ z : Sheet R.A l, ‖f z‖ ∂pregroupingSheetHaar R.A w N.groupHaar l) =
      ∫ y : R.A.G1, ‖f (sheetTranslation R.A w l y)‖
        ∂((kernelHaar R.A w N.groupHaar).restrict (pregroupingDomain R.A).carrier) := by
  letI := N.groupHaar_isHaar
  rw [pregroupingSheetHaar_eq_map,
    (sheetTranslation R.A w l).measurableEmbedding.integral_map]

theorem smoothing_mass_integrable_of_product (N : TraceHaarTransport R)
    (w : InfinitePlace F) (Z : ℝ) (hZ : 0 < Z)
    (f : (t : PositiveAxis) → Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩ → ℂ)
    (hp : letI := N.groupHaar_isHaar;
      Integrable (fun p : PositiveAxis × R.A.G1 =>
        f p.1 (sheetTranslation R.A w ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2))
        (positiveHaar.prod ((kernelHaar R.A w N.groupHaar).restrict (pregroupingDomain R.A).carrier))) :
    letI := N.groupHaar_isHaar;
    Integrable (fun t : PositiveAxis =>
      ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩, ‖f t z‖
        ∂pregroupingSheetHaar R.A w N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar := by
  letI := N.groupHaar_isHaar
  letI : LocallyCompactSpace R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).1
  letI : SecondCountableTopology R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).2
  simp_rw [sheet_mass_coordinates R N w]
  exact hp.integral_norm_prod_left

end DedekindZetaZeroFree.OrbitFrequencies

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RationalOrbitMassBounds
section










set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma kernel_continuous (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (P : Packet R Q) : Continuous (fun t : PositiveAxis => P.kernel t.val) :=
  (thetaProfileGaussianKernel_continuousOn _ _ _ (GaussianSmoothing.C0_pos N P) P.A₀_pos
    (Fintype.card_pos_iff.mpr ⟨P.v₀⟩)).comp_continuous continuous_subtype_val (fun t => t.property)

lemma kernel_square_moment_integrable (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (P : Packet R Q) : Integrable (fun t : PositiveAxis => ‖P.kernel t.val‖ * t.val ^ 2) positiveHaar := by
  have hi := thetaProfileGaussianKernel_absolute_moment P.C₀ P.A₀ (Fintype.card (InfinitePlace F))
    (GaussianSmoothing.C0_pos N P) P.A₀_pos (Fintype.card_pos_iff.mpr ⟨P.v₀⟩) 2
  let f : ℝ → ℝ := fun t => ‖P.kernel t‖ * t ^ 2
  have he : MeasurableEmbedding (Subtype.val : PositiveAxis → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  change Integrable (f ∘ Subtype.val) positiveHaar
  rw [← he.integrable_map_iff, positiveHaar_map_val, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), smul_eq_mul, f, Packet.kernel,
    div_eq_mul_inv]
  change ‖thetaProfileGaussianKernel P.C₀ P.A₀ (Fintype.card (InfinitePlace F)) t‖ * (t ^ (2 : ℝ)) * t⁻¹ = _
  rw [Real.rpow_two]
  ring
lemma kernel_inverse_square_moment_integrable (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (P : Packet R Q) : Integrable (fun t : PositiveAxis => ‖P.kernel t.val‖ * (t.val ^ 2)⁻¹) positiveHaar := by
  have hi := thetaProfileGaussianKernel_absolute_moment P.C₀ P.A₀ (Fintype.card (InfinitePlace F))
    (GaussianSmoothing.C0_pos N P) P.A₀_pos (Fintype.card_pos_iff.mpr ⟨P.v₀⟩) (-2)
  let f : ℝ → ℝ := fun t => ‖P.kernel t‖ * (t ^ 2)⁻¹
  have he : MeasurableEmbedding (Subtype.val : PositiveAxis → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  change Integrable (f ∘ Subtype.val) positiveHaar
  rw [← he.integrable_map_iff, positiveHaar_map_val, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), smul_eq_mul, f, Packet.kernel,
    div_eq_mul_inv]
  change ‖thetaProfileGaussianKernel P.C₀ P.A₀ (Fintype.card (InfinitePlace F)) t‖ * (t ^ (-2 : ℝ)) * t⁻¹ = _
  rw [Real.rpow_neg ht.le, Real.rpow_two]
  ring
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MeasureTheory
open scoped Classical

lemma dominated_nonnegative_series {X I : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : I → X → ℝ) (g : X → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hs : ∀ x, Summable (fun i => f i x))
    (hb : ∀ x, (∑' i, f i x) ≤ g x) (hg : Integrable g μ) :
    (∀ i, Integrable (f i) μ) ∧ Summable (fun i => ∫ x, f i x ∂μ) := by
  have hi : ∀ i, Integrable (f i) μ := by
    intro i
    apply hg.mono' (hm i)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf i x)]
    exact (Summable.le_tsum (hs x) i (fun j _ => hf j x)).trans (hb x)
  refine ⟨hi, ?_⟩
  apply summable_of_sum_le (fun i => integral_nonneg (hf i))
  intro s
  rw [← integral_finsetSum s (fun i _ => hi i)]
  apply integral_mono (integrable_finsetSum s (fun i _ => hi i)) hg
  intro x
  exact (Summable.sum_le_tsum s (fun i _ => hf i x) (hs x)).trans (hb x)
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma gamma_unit (γ : ThetaReflectionData.rationalGamma R.A) : γ.val ∈ R.A.U := by
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp γ.property
  rw [← he]
  exact R.A.U.pow_mem hu 6

lemma gamma_integral_iff (γ : ThetaReflectionData.rationalGamma R.A) (a : Fˣ) :
    ((a * γ.val : Fˣ) : F) ∈ R.A.R ↔ (a : F) ∈ R.A.R := by
  change (∀ p, p ∉ R.A.Sf → p.valuation F ((a * γ.val : Fˣ) : F) ≤ 1) ↔ _
  simp only [Units.val_mul, map_mul]
  have he (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) : p.valuation F (γ.val : F) = 1 :=
    gamma_unit R γ p hp
  constructor
  · intro h p hp
    simpa only [he p hp, mul_one] using h p hp
  · intro h p hp
    simpa only [he p hp, mul_one] using h p hp

theorem unmasked_orbit_sheet_mass (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (H : SameResidueProfiles R Q T P) (v : R.A.UnitQuotient) (a : Fˣ) (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A =>
      ∫ y : Sheet R.A l, ‖fourier R Q.dq (T.theta v)
        (diagonal R (R.A.diagonal (γ.val * a) / y.val) *
          KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)‖
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l) ∧
    (∑' γ : ThetaReflectionData.rationalGamma R.A,
      ∫ y : Sheet R.A l, ‖fourier R Q.dq (T.theta v)
        (diagonal R (R.A.diagonal (γ.val * a) / y.val) *
          KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)‖
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l) =
    ∫ y : Sheet R.A (q R.A a / l), ‖fourier R Q.dq (T.theta v)
      (diagonal R y.val * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)‖
      ∂sheetHaar R.A P.v₀ N.groupHaar (q R.A a / l) := by
  letI := N.groupHaar_isHaar
  let f : R.A.G → ℂ := fun y => fourier R Q.dq (T.theta v)
    (diagonal R y * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)
  have hf := unmasked_full_sheet_integrable R N T P H v (q R.A a / l)
  have hu := integral_div_unfold R.A P.v₀ N.groupHaar a l
    (pregroupingSheet R.A P.v₀ l) (pregroupingSheet_fundamental R.A P.v₀ N.groupHaar l)
    (fun y => (‖f y‖ : ℂ)) (Complex.ofRealCLM.integrable_comp hf.norm)
  have hs := hu.1.map Complex.reCLM Complex.reCLM.continuous
  simp only [Function.comp_def, integral_complex_ofReal, Complex.reCLM_apply,
    Complex.ofReal_re] at hs
  refine ⟨?_, ?_⟩
  · have h := hs.comp_injective (gammaEquiv R).injective
    simpa only [Function.comp_def, gammaEquiv_val, ← map_mul, pregroupingSheetHaar, f] using h
  · have ht := (gammaEquiv R).toEquiv.tsum_eq (fun γ : R.A.Gamma1 =>
      ∫ y in pregroupingSheet R.A P.v₀ l,
        ‖f (γ.val.val * R.A.diagonal a / y.val)‖ ∂sheetHaar R.A P.v₀ N.groupHaar l)
    have hc := hu.1.hasSum.map Complex.reCLM Complex.reCLM.continuous
    rw [hu.2] at hc
    have hv : (∑' γ : R.A.Gamma1, ∫ y in pregroupingSheet R.A P.v₀ l,
        ‖f (γ.val.val * R.A.diagonal a / y.val)‖ ∂sheetHaar R.A P.v₀ N.groupHaar l) =
        ∫ y : Sheet R.A (q R.A a / l), ‖f y.val‖ ∂sheetHaar R.A P.v₀ N.groupHaar (q R.A a / l) := by
      simpa only [Function.comp_def, integral_complex_ofReal, Complex.reCLM_apply,
        Complex.ofReal_re] using hc.tsum_eq
    have hval (γ : ThetaReflectionData.rationalGamma R.A) :
        ((gammaEquiv R).toEquiv γ).val.val = R.A.diagonal γ.val := rfl
    simpa only [hval, ← map_mul, pregroupingSheetHaar, f] using ht.trans hv

lemma orbit_reverse_zero_off_support {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A)
    (γ : ThetaReflectionData.rationalGamma R.A) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m))
    (h : ((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ : Fˣ) : F) ∉ R.A.R) :
    orbitFrequencyValue R Q T v (ξ, γ) (signedArgument R m false y d) = 0 := by
  apply norm_eq_zero.mp
  rw [orbit_reverse_norm R D]
  have he : digitExterior R D m (Quotient.out ξ * γ.val) d = 0 := by
    by_contra hn
    have hi := digitExterior_row_square_integral R D E m _ d hn
    rw [← mul_assoc] at hi
    exact h ((gamma_integral_iff R γ _).mp hi)
  change ‖digitExterior R D m (Quotient.out ξ * γ.val) d‖ * _ = 0
  rw [he, norm_zero, zero_mul]
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
def orbitMass (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (ξ : ThetaReflectionData.Frequency R.A)
    (γ : ThetaReflectionData.rationalGamma R.A) (d : ThetaDigitAverage.Dig (RowPrime R m))
    (l : PositiveAxis) : ℝ := by
  letI := N.groupHaar_isHaar
  exact ∫ y : Sheet R.A l, ‖orbitFrequencyValue R Q T v (ξ, γ)
    (signedArgument R m b y.val d)‖ ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l
lemma orbitMass_nonneg (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) b ξ γ d l : 0 ≤ orbitMass R N T P v m b ξ γ d l := by
  unfold orbitMass
  exact integral_nonneg (fun _ => norm_nonneg _)
lemma sheet_coordinates_continuous (w : InfinitePlace F) (Z : ℝ) (hZ : 0 < Z) :
    Continuous (fun p : PositiveAxis × R.A.G1 =>
      (sheetTranslation R.A w ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val) := by
  have ht : Continuous (fun p : PositiveAxis × R.A.G1 =>
      (⟨p.1.val / Z, div_pos p.1.property hZ⟩ : PositiveAxis)) :=
    ((continuous_subtype_val.comp continuous_fst).div_const Z).subtype_mk _
  change Continuous (fun p : PositiveAxis × R.A.G1 =>
    normSection R.A w ⟨p.1.val / Z, div_pos p.1.property hZ⟩ * p.2.val)
  have he : (fun p : PositiveAxis × R.A.G1 =>
    normSection R.A w ⟨p.1.val / Z, div_pos p.1.property hZ⟩ * p.2.val) =
    (normSplit R.A w) ∘ (fun p => (⟨p.1.val / Z, div_pos p.1.property hZ⟩, p.2)) := rfl
  rw [he]
  exact (normSplit R.A w).continuous.comp (ht.prodMk continuous_snd)
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma orbitMass_measurable (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) b ξ γ d (Z : ℝ) (hZ : 0 < Z) :
    StronglyMeasurable (fun t : PositiveAxis =>
      orbitMass R N T P v m b ξ γ d ⟨t.val / Z, div_pos t.property hZ⟩) := by
  letI := N.groupHaar_isHaar
  letI : LocallyCompactSpace R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).1
  letI : SecondCountableTopology R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).2
  have hc : Continuous (fun p : PositiveAxis × R.A.G1 =>
      orbitFrequencyValue R Q T v (ξ, γ) (signedArgument R m b
        (sheetTranslation R.A P.v₀ ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d)) :=
    (orbitFrequencyValue_continuous R T v (ξ, γ)).comp
      ((DigitMasks.signedArgument_continuous R m b d).comp (sheet_coordinates_continuous R P.v₀ Z hZ))
  have he (t : PositiveAxis) : orbitMass R N T P v m b ξ γ d
      ⟨t.val / Z, div_pos t.property hZ⟩ =
      ∫ z : R.A.G1, ‖orbitFrequencyValue R Q T v (ξ, γ) (signedArgument R m b
        (sheetTranslation R.A P.v₀ ⟨t.val / Z, div_pos t.property hZ⟩ z).val d)‖
        ∂((kernelHaar R.A P.v₀ N.groupHaar).restrict (pregroupingDomain R.A).carrier) := by
    unfold orbitMass
    rw [pregroupingSheetHaar_eq_map,
      (sheetTranslation R.A P.v₀ ⟨t.val / Z, div_pos t.property hZ⟩).measurableEmbedding.integral_map]
  simp_rw [he]
  exact hc.norm.stronglyMeasurable.integral_prod_right'

lemma orbit_product_continuous (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) b ξ γ d (Z : ℝ) (hZ : 0 < Z) :
    Continuous (fun p : PositiveAxis × R.A.G1 =>
      P.kernel p.1.val * digitWeight R m d * orbitFrequencyValue R Q T v (ξ, γ)
        (signedArgument R m b
          (sheetTranslation R.A P.v₀ ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d)) :=
  (((kernel_continuous R N P).comp continuous_fst).mul continuous_const).mul
    ((orbitFrequencyValue_continuous R T v (ξ, γ)).comp
      ((DigitMasks.signedArgument_continuous R m b d).comp (sheet_coordinates_continuous R P.v₀ Z hZ)))

lemma orbitMass_reverse_bound (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A)
    (γ : ThetaReflectionData.rationalGamma R.A) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    orbitMass R N T P v m false ξ γ d l ≤
      ∫ y : Sheet R.A l, ‖fourier R Q.dq (T.theta v)
        (diagonal R (R.A.diagonal (γ.val * Quotient.out ξ) / y.val) *
          KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)‖
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l := by
  letI := N.groupHaar_isHaar
  have hi : Integrable (fun y : Sheet R.A l => orbitFrequencyValue R Q T v (ξ, γ)
      (signedArgument R m false y.val d)) (pregroupingSheetHaar R.A P.v₀ N.groupHaar l) :=
    continuous_pregroupingSheet_integrable R N P.v₀ l _
      ((orbitFrequencyValue_continuous R T v (ξ, γ)).comp
        ((DigitMasks.signedArgument_continuous R m false d).comp continuous_subtype_val))
  have hj : Integrable (fun y : Sheet R.A l => fourier R Q.dq (T.theta v)
      (diagonal R (R.A.diagonal (γ.val * Quotient.out ξ) / y.val) *
        KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12))
      (pregroupingSheetHaar R.A P.v₀ N.groupHaar l) := by
    apply continuous_pregroupingSheet_integrable R N P.v₀ l
    exact (SheetRescaling.fourier_continuous T v).comp
      (((DigitMasks.diagonal_selected_continuous R).comp
        (continuous_const.div' continuous_subtype_val)).mul continuous_const)
  apply integral_mono hi.norm hj.norm
  intro y
  dsimp only
  rw [orbit_reverse_norm R D, mul_comm (Quotient.out ξ) γ.val]
  change ‖digitExterior R D m (γ.val * Quotient.out ξ) d‖ * _ ≤ _
  exact mul_le_of_le_one_left (norm_nonneg _) (digitExterior_norm_le_one R D E m _ d)

theorem orbitMass_reverse_summable_bound (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (H : SameResidueProfiles R Q T P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v m ξ d (l : PositiveAxis),
      Summable (fun γ => orbitMass R N T P v m false ξ γ d l) ∧
      (∑' γ, orbitMass R N T P v m false ξ γ d l) ≤ K * l.val ^ 2 * frequencyMajorant R m ξ := by
  obtain ⟨K, hK, hb⟩ := unmasked_full_sheet_norm_bound R N T P H 2 (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro v m ξ d l
  letI := N.groupHaar_isHaar
  by_cases hx : ((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ : Fˣ) : F) ∈ R.A.R
  · have hs := unmasked_orbit_sheet_mass R N T P H v (Quotient.out ξ) l
    have ht : Summable (fun γ => orbitMass R N T P v m false ξ γ d l) :=
      Summable.of_nonneg_of_le (fun γ => orbitMass_nonneg R N T P v m false ξ γ d l)
        (fun γ => orbitMass_reverse_bound R N T P D E v ξ γ m d l) hs.1
    refine ⟨ht, ?_⟩
    have hle := Summable.tsum_le_tsum
      (fun γ => orbitMass_reverse_bound R N T P D E v ξ γ m d l) ht hs.1
    rw [hs.2] at hle
    have hn : (q R.A (Quotient.out ξ)).val = ThetaReflectionData.frequencyNorm R.A ξ := by
      have he := ThetaReflectionData.frequencyNorm_mk R.A (Quotient.out ξ)
      simpa only [Quotient.out_eq, q] using he.symm
    refine hle.trans ((hb v (q R.A (Quotient.out ξ) / l)).trans ?_)
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans_eq
    simp only [frequencyMajorant, ite_eq_left hx]
    change K * (((q R.A (Quotient.out ξ)).val / l.val) ^ (-2 : ℝ)) = _
    rw [hn]
    rw [Real.rpow_neg (div_pos (ThetaReflectionData.frequencyNorm_pos R.A ξ) l.property).le, Real.rpow_two]
    simp only [zpow_neg, zpow_ofNat, div_pow, inv_div]
    ring
  · have he (γ : ThetaReflectionData.rationalGamma R.A) : orbitMass R N T P v m false ξ γ d l = 0 := by
      unfold orbitMass
      simp only [orbit_reverse_zero_off_support R D E v ξ γ _ m d hx, norm_zero, integral_zero]
    simp only [he, tsum_zero, frequencyMajorant, ite_eq_right hx, mul_zero, le_refl]
    exact ⟨summable_zero, trivial⟩
end DedekindZetaZeroFree.OrbitFrequencies
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.AbsoluteReverseIntegration
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma orbitFrequencyValue_one {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A) (g : Group R) :
    orbitFrequencyValue R Q T v (ξ, 1) g = frequencyValue R Q T v ξ g := by
  simp only [orbitFrequencyValue, orbitFrequencyIntegrand, OneMemClass.coe_one,
    mul_one, frequencyValue, frequencyIntegrand]

theorem reverseAbsolute_of_orbit (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (hs : ∀ v (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z),
      letI := N.groupHaar_isHaar;
      Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
        ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
          ∫ t : PositiveAxis, ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
            ‖P.kernel t.val * digitWeight R m d *
              orbitFrequencyValue R Q T v i (signedArgument R m b z.val d)‖
            ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩
            ∂positiveHaar))
    (hp : ∀ v (m : ThetaReflectionData.Row R.A) b Z (hZ : 0 < Z) i d,
      letI := N.groupHaar_isHaar;
      Integrable (fun p : PositiveAxis × R.A.G1 =>
        P.kernel p.1.val * digitWeight R m d * orbitFrequencyValue R Q T v i
          (signedArgument R m b (sheetTranslation R.A P.v₀
            ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d))
        (positiveHaar.prod ((kernelHaar R.A P.v₀ N.groupHaar).restrict (pregroupingDomain R.A).carrier))) :
    ReverseAbsolute R N Q T P := by
  refine {
    period_integrable := frequencyIntegrand_integrable R T
    orbit_period_integrable := orbitFrequencyIntegrand_integrable R T
    orbit_pregrouping := hs
    pregrouping := ?_
    orbit_smoothing_integrable := ?_
    orbit_sheet_integrable := orbit_sheet_integrable R N T P
    smoothing_integrable := ?_
    joint_integrable := ?_
    orbit_product_integrable := hp
    product_integrable := ?_
  }
  · intro v m b Z hZ
    letI := N.groupHaar_isHaar
    have he : Function.Injective (fun ξ : ThetaReflectionData.Frequency R.A =>
        (ξ, (1 : ThetaReflectionData.rationalGamma R.A))) := fun x y h => congrArg Prod.fst h
    have h := (hs v m b Z hZ).comp_injective he
    simpa only [Function.comp_def, orbitFrequencyValue_one] using h
  · intro v m b Z hZ i d
    exact smoothing_mass_integrable_of_product R N P.v₀ Z hZ
      (fun t z => P.kernel t.val * digitWeight R m d *
        orbitFrequencyValue R Q T v i (signedArgument R m b z.val d))
      (hp v m b Z hZ i d)
  · intro v m b Z hZ ξ d
    have h := smoothing_mass_integrable_of_product R N P.v₀ Z hZ
      (fun t z => P.kernel t.val * digitWeight R m d *
        orbitFrequencyValue R Q T v (ξ, 1) (signedArgument R m b z.val d))
      (hp v m b Z hZ (ξ, 1) d)
    simpa only [orbitFrequencyValue_one] using h
  · intro v m b Z hZ ξ d l
    exact frequency_sheet_integrable R N T P v m b ξ d l
  · intro v m b Z hZ ξ d
    simpa only [orbitFrequencyValue_one] using hp v m b Z hZ (ξ, 1) d

end DedekindZetaZeroFree.OrbitFrequencies

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ReverseOrbitAbsoluteIntegrability
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma orbitMass_reverse_joint_bound (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (H : SameResidueProfiles R Q T P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v m d (l : PositiveAxis),
      Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
        orbitMass R N T P v m false i.1 i.2 d l) ∧
      (∑' i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A,
        orbitMass R N T P v m false i.1 i.2 d l) ≤
        K * l.val ^ 2 * (∑' ξ, frequencyMajorant R m ξ) := by
  obtain ⟨K, hK, hb⟩ := orbitMass_reverse_summable_bound R N T P D E H
  refine ⟨K, hK, ?_⟩
  intro v m d l
  have hξ : Summable (fun ξ => ∑' γ, orbitMass R N T P v m false ξ γ d l) :=
    Summable.of_nonneg_of_le (fun ξ => tsum_nonneg (fun γ => orbitMass_nonneg R N T P v m false ξ γ d l))
      (fun ξ => (hb v m ξ d l).2) ((frequencyMajorant_summable R m).mul_left (K * l.val ^ 2))
  have hs := (summable_prod_of_nonneg (fun i => orbitMass_nonneg R N T P v m false i.1 i.2 d l)).mpr
    ⟨fun ξ => (hb v m ξ d l).1, hξ⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun ξ => (hb v m ξ d l).2) hξ
    ((frequencyMajorant_summable R m).mul_left (K * l.val ^ 2))

lemma orbitMass_reverse_smoothed (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (H : SameResidueProfiles R Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (Z : ℝ) (hZ : 0 < Z) :
    (∀ i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A,
      Integrable (fun t : PositiveAxis => ‖P.kernel t.val‖ * ‖digitWeight R m d‖ *
        orbitMass R N T P v m false i.1 i.2 d ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar) ∧
    Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
      ∫ t : PositiveAxis, ‖P.kernel t.val‖ * ‖digitWeight R m d‖ *
        orbitMass R N T P v m false i.1 i.2 d ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar) := by
  obtain ⟨K, hK, hb⟩ := orbitMass_reverse_joint_bound R N T P D E H
  let C : ℝ := ‖digitWeight R m d‖ * K / Z ^ 2 * (∑' ξ, frequencyMajorant R m ξ)
  apply dominated_nonnegative_series
    (g := fun t : PositiveAxis => C * (‖P.kernel t.val‖ * t.val ^ 2))
  · intro i t
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (orbitMass_nonneg R N T P _ _ _ _ _ _ _)
  · intro i
    exact (((kernel_continuous R N P).norm.stronglyMeasurable.mul stronglyMeasurable_const).mul
      (orbitMass_measurable R N T P v m false i.1 i.2 d Z hZ)).aestronglyMeasurable
  · intro t
    exact ((hb v m d ⟨t.val / Z, div_pos t.property hZ⟩).1).mul_left _
  · intro t
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left ((hb v m d ⟨t.val / Z, div_pos t.property hZ⟩).2)
      (mul_nonneg (norm_nonneg (P.kernel t.val)) (norm_nonneg (digitWeight R m d)))
    refine h.trans_eq ?_
    dsimp only [C]
    field_simp
  · exact (kernel_square_moment_integrable R N P).const_mul C

lemma orbitMass_weighted_eq (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) b i d
    (t : PositiveAxis) (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    (∫ y : Sheet R.A l, ‖P.kernel t.val * digitWeight R m d *
      orbitFrequencyValue R Q T v i (signedArgument R m b y.val d)‖
      ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l) =
      ‖P.kernel t.val‖ * ‖digitWeight R m d‖ * orbitMass R N T P v m b i.1 i.2 d l := by
  letI := N.groupHaar_isHaar
  simp only [norm_mul, ← integral_const_mul, orbitMass]

theorem reverse_orbit_product_integrable (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (H : SameResidueProfiles R Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) Z (hZ : 0 < Z)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) :
    letI := N.groupHaar_isHaar;
    Integrable (fun p : PositiveAxis × R.A.G1 =>
      P.kernel p.1.val * digitWeight R m d * orbitFrequencyValue R Q T v i
        (signedArgument R m false (sheetTranslation R.A P.v₀
          ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d))
      (positiveHaar.prod ((kernelHaar R.A P.v₀ N.groupHaar).restrict (pregroupingDomain R.A).carrier)) := by
  letI := N.groupHaar_isHaar
  letI : LocallyCompactSpace R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).1
  letI : SecondCountableTopology R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).2
  apply (integrable_prod_iff (orbit_product_continuous R N T P v m false i.1 i.2 d Z hZ).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [] with t
    have hc : Continuous (fun y : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩ =>
      P.kernel t.val * digitWeight R m d * orbitFrequencyValue R Q T v i (signedArgument R m false y.val d)) :=
      continuous_const.mul ((orbitFrequencyValue_continuous R T v i).comp
        ((DigitMasks.signedArgument_continuous R m false d).comp continuous_subtype_val))
    have hi := continuous_pregroupingSheet_integrable R N P.v₀ _ _ hc
    rw [pregroupingSheetHaar_eq_map] at hi
    exact (sheetTranslation R.A P.v₀ _).measurableEmbedding.integrable_map_iff.mp hi
  · have hi := (orbitMass_reverse_smoothed R N T P D E H v m d Z hZ).1 i
    have he (t : PositiveAxis) := (sheet_mass_coordinates R N P.v₀
      ⟨t.val / Z, div_pos t.property hZ⟩ (fun y =>
        P.kernel t.val * digitWeight R m d * orbitFrequencyValue R Q T v i (signedArgument R m false y.val d))).symm
    simp_rw [he, orbitMass_weighted_eq R N T P]
    exact hi

theorem reverse_orbit_pregrouping (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (H : SameResidueProfiles R Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) Z (hZ : 0 < Z) :
    letI := N.groupHaar_isHaar;
    Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
      ∑ d : ThetaDigitAverage.Dig (RowPrime R m),
        ∫ t : PositiveAxis, ∫ y : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
          ‖P.kernel t.val * digitWeight R m d * orbitFrequencyValue R Q T v i
            (signedArgument R m false y.val d)‖
          ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar) := by
  letI := N.groupHaar_isHaar
  simp_rw [orbitMass_weighted_eq R N T P]
  exact summable_sum (fun d _ => (orbitMass_reverse_smoothed R N T P D E H v m d Z hZ).2)
end DedekindZetaZeroFree.OrbitFrequencies
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ForwardOrbitAbsoluteIntegrability
section








set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)
include D

lemma rationalValue_left_root (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) (t : KPAdeles F) :
    rationalValue R T v a (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 t * g) =
      (adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * t) : ℂ) * rationalValue R T v a g := by
  let A := KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
    (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
  have hc := KPRationalAdelicSplitting.quotient_upper_diagonal F R.A.zeta12 R.A.primitive_zeta12
    (algebraMap F (KPAdeles F) (a : F) * t)
    (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
  have he : (algebraMap F (KPAdeles F) (a : F) * t) * algebraMap F (KPAdeles F) (a⁻¹ : Fˣ) = t := by
    rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  change KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (algebraMap F (KPAdeles F) (a : F) * t) * A = A *
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        ((algebraMap F (KPAdeles F) (a : F) * t) * algebraMap F (KPAdeles F) (a⁻¹ : Fˣ)) at hc
  rw [he] at hc
  rw [rationalValue_eq_fourier R T, ← mul_assoc, ← hc, mul_assoc]
  letI := Q.quotientHaar
  rw [ExteriorWhittakerValues.StoredWhittaker.fourier_left_root R Q.dq (T.theta v)
    (ExteriorWhittakerValues.StoredWhittaker.core_rational_root R D (D.selected v) |>
      fun h => by simpa only [D.selected_eq] using h) _ (A * g) (D.period_integrable v (A * g))]
  have hχ := adelicTraceQuotientCharacter_mk F (algebraMap F (KPAdeles F) (a : F) * t)
  refine congrArg₂ (fun z : Circle => fun c : ℂ => (z : ℂ) * c) hχ ?_
  exact (rationalValue_eq_fourier R T v a g).symm

lemma orbit_forward_digit_norm (v : R.A.UnitQuotient)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (y : R.A.G) (m : ThetaReflectionData.Row R.A) (d : ThetaDigitAverage.Dig (RowPrime R m)) :
    ‖orbitFrequencyValue R Q T v i (signedArgument R m true y d)‖ =
      ‖rationalValue R T v (Quotient.out i.1 * i.2.val) (diagonal R y)‖ := by
  change ‖rationalValue R T v (Quotient.out i.1 * i.2.val) (signedArgument R m true y d)‖ = _
  simp only [signedArgument, ite_eq_left, one_mul]
  change ‖rationalValue R T v (Quotient.out i.1 * i.2.val)
    (diagonal R y * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d))‖ = _
  rw [(OrbitExpansion.diagonal_commute_digit_root R y m d).eq, rationalValue_left_root R D, norm_mul]
  simp only [Circle.norm_coe, one_mul]

lemma rational_diagonal_norm_list (v : R.A.UnitQuotient) (a : Fˣ) (y : R.A.G)
    (L : List (ThetaBranch.ExteriorPrime R.A)) (hL : L.Nodup)
    (ha : ∀ p : ThetaBranch.ExteriorPrime R.A, p ∉ L → p.val.valuation F (a : F) = 1) :
    ‖rationalValue R T v a (diagonal R y)‖ =
      ‖(L.map (fun p => D.exteriorValue R p a)).prod‖ *
        ‖fourier R Q.dq (T.theta v) (diagonal R (R.A.diagonal a * y))‖ := by
  have ht := OrbitExpansion.rationalTail_mem R a L hL ha
  have htc := (OrbitExpansion.raw_s_commute R y _ ht).map (OrbitExpansion.rawToGroup R)
  change Commute (diagonal R y) (OrbitExpansion.rawToGroup R (OrbitExpansion.rationalTail R a L)) at htc
  have hlc : Commute (diagonal R y)
      (L.map (fun p => OrbitExpansion.finiteLift R p.val (OrbitExpansion.rationalLocalA R a (.inr p.val)))).prod := by
    apply (OrbitExpansion.commute_list_product _ _ _).symm
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact (OrbitExpansion.diagonal_commute_exterior R y p _).symm
  rw [rationalValue_eq_fourier R T, OrbitExpansion.rationalLift_decomposition, mul_assoc,
    ← htc.eq, ← mul_assoc, OrbitExpansion.fourier_full_exterior R T v _ ht,
    mul_assoc, ← hlc.eq, ← mul_assoc]
  rw [OrbitExpansion.fourier_exterior_list R D v L hL _ _]
  · simp_rw [OrbitExpansion.exteriorLiftValue_rational]
    rw [norm_mul]
    congr 1
    simpa only [mul_one] using fourier_diagonal_mul_norm R (T := T) v (R.A.diagonal a) y 1
  · intro p hp t
    exact (OrbitExpansion.diagonal_commute_exterior_root R _ p t).mul_left
      (OrbitExpansion.diagonal_commute_exterior_root R _ p t)

def forwardExterior (a : Fˣ) : ℂ := ∏ᶠ p : ThetaBranch.ExteriorPrime R.A, D.exteriorValue R p a

lemma forwardExterior_finite (E : ExteriorCoefficients R Q T D) (a : Fˣ) :
    Function.HasFiniteMulSupport (fun p : ThetaBranch.ExteriorPrime R.A => D.exteriorValue R p a) := by
  apply (OrbitExpansion.exterior_order_support_finite R a).subset
  intro p hp
  by_contra hn
  simp only [Set.mem_ofPred_eq, not_not] at hn
  apply hp
  dsimp only
  rw [E.rational_exact]
  exact OrbitExpansion.sphericalFactor_order_zero R p a hn

lemma rational_diagonal_norm (E : ExteriorCoefficients R Q T D) (P : Packet R Q)
    (hf : ForwardIdentity R Q T P) (v : R.A.UnitQuotient) (a : Fˣ) (y : R.A.G) :
    ‖rationalValue R T v a (diagonal R y)‖ = ‖forwardExterior R D a‖ * ‖P.forwardProfile v (R.A.diagonal a * y)‖ := by
  let s := (OrbitExpansion.exterior_order_support_finite R a).toFinset
  have ha (p : ThetaBranch.ExteriorPrime R.A) (hp : p ∉ s) : p.val.valuation F (a : F) = 1 := by
    apply (OrbitExpansion.order_eq_zero_iff _ _).mp
    simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hp
  rw [rational_diagonal_norm_list R D v a y s.toList s.nodup_toList
    (by simpa only [Finset.mem_toList] using ha), hf]
  congr 2
  rw [Finset.prod_map_toList]
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  by_contra hn
  apply hp
  dsimp only
  rw [E.rational_exact]
  exact OrbitExpansion.sphericalFactor_order_zero R p a ((OrbitExpansion.order_eq_zero_iff _ _).mpr (ha p hn))
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical

lemma positiveAxis_le_secondMoment (V : PositiveAxis → ℝ)
    (hV : ∀ x, 0 ≤ V x)
    (hratio : ∀ x y : PositiveAxis, x.val ≤ y.val → V y ≤ (y.val / x.val) * V x)
    (hint : Integrable (fun x : PositiveAxis => V x * x.val ^ 2) positiveHaar) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : PositiveAxis, V x ≤ B / x.val ^ 2 := by
  let f : ℝ → ℝ := fun t => if ht : 0 < t then V ⟨t, ht⟩ * t else 0
  have hf : IntegrableOn f (Set.Ioi 0) volume := by
    have he : MeasurableEmbedding (Subtype.val : PositiveAxis → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    have h : Integrable (fun x : PositiveAxis => f x.val * x.val) positiveHaar := by
      simpa only [f, dite_eq_left (show 0 < (↑_ : ℝ) from Subtype.property _), pow_two, mul_assoc] using hint
    change Integrable ((fun t : ℝ => f t * t) ∘ Subtype.val) positiveHaar at h
    rw [← he.integrable_map_iff, positiveHaar_map_val, restrict_withDensity measurableSet_Ioi,
      integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
    change t⁻¹ * (f t * t) = f t
    field_simp [ne_of_gt (show 0 < t from ht)]
  let J : ℝ := ∫ t in Set.Ioi 0, f t
  have hnon (t : ℝ) : 0 ≤ f t := by
    dsimp [f]; split_ifs with ht
    · exact mul_nonneg (hV _) ht.le
    · rfl
  have hJ : 0 ≤ J := integral_nonneg hnon
  refine ⟨8 * J, by positivity, ?_⟩
  intro x
  have hsub : Set.Icc (x.val / 2) x.val ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht; exact lt_of_lt_of_le (div_pos x.property (by norm_num)) ht.1
  have hfx := hf.mono_set hsub
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (x.val / 2) x.val) : V x * x.val / 4 ≤ f t := by
    have htpos : 0 < t := hsub ht
    have hr := hratio ⟨t, htpos⟩ x ht.2
    have hmul : V x * t ≤ x.val * V ⟨t, htpos⟩ := by
      apply (le_div_iff₀ htpos).mp
      simpa [div_mul_eq_mul_div] using hr
    have hhalf : V x / 2 ≤ V ⟨t, htpos⟩ := by
      nlinarith [mul_nonneg (hV x) (sub_nonneg.mpr ht.1), x.property]
    dsimp [f]; rw [dite_eq_left htpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) htpos.le,
      mul_nonneg (hV x) (sub_nonneg.mpr ht.1)]
  have hlow : (x.val / 2) * (V x * x.val / 4) ≤ ∫ t in Set.Icc (x.val / 2) x.val, f t := by
    have h := setIntegral_mono_on (integrableOn_const (C := V x * x.val / 4) (hs := by simp)) hfx
      measurableSet_Icc hpoint
    have hxhalf : 0 ≤ x.val / 2 := (div_pos x.property (by norm_num)).le
    simpa [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul,
      sub_half, ENNReal.toReal_ofReal hxhalf] using h
  have hupp : (∫ t in Set.Icc (x.val / 2) x.val, f t) ≤ J :=
    setIntegral_mono_set hf (Filter.Eventually.of_forall hnon) (Filter.Eventually.of_forall (fun t => hsub (a := t)))
  apply (le_div_iff₀ (sq_pos_of_pos x.property)).mpr
  nlinarith [hlow.trans hupp]

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma positiveSheet_inverse_square_bound (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (P : Packet R Q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : PositiveAxis, P.positiveSheet x ≤ B / x.val ^ 2 := by
  apply positiveAxis_le_secondMoment
  · intro x; exact (GaussianSmoothing.positiveSheet_pos N P x).le
  · intro x y hxy
    rw [GaussianSmoothing.positiveSheet_eq N P, GaussianSmoothing.sheet, GaussianSmoothing.sheet, ← integral_const_mul]
    apply integral_mono (GaussianSmoothing.sheet_integrable N P y) ((GaussianSmoothing.sheet_integrable N P x).const_mul _)
    intro z
    exact GaussianSmoothing.radial_section_le P P.v₀ x y hxy z.val
  · have hi := (GaussianSmoothing.sheet_mellin N P 2 (by norm_num)).1
    have hr := Complex.reCLM.integrable_comp hi
    simpa only [Complex.cpow_ofNat, Complex.reCLM_apply, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] using hr
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma positive_profile_norm {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : ‖P.forwardProfile v y‖ = GaussianSmoothing.radial P y := by
  rw [OrbitExpansion.forwardProfile_branch, norm_mul, DigitMasks.branch_norm, one_mul]
  change ‖(GaussianSmoothing.radial P y : ℂ)‖ = GaussianSmoothing.radial P y
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (GaussianSmoothing.radial_nonneg P y)]

lemma positive_full_sheet_integrable (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (P : Packet R Q) (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    Integrable (fun y : Sheet R.A l => (GaussianSmoothing.radial P y.val : ℂ)) (sheetHaar R.A P.v₀ N.groupHaar l) := by
  letI := N.groupHaar_isHaar
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe]
  exact (sheetTranslation R.A P.v₀ l).measurableEmbedding.integrable_map_iff.mpr
    (Complex.ofRealCLM.integrable_comp (GaussianSmoothing.sheet_integrable N P l))

lemma positive_full_sheet_integral (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (P : Packet R Q) (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    (∫ y : Sheet R.A l, (GaussianSmoothing.radial P y.val : ℂ) ∂sheetHaar R.A P.v₀ N.groupHaar l) =
      (P.positiveSheet l : ℂ) := by
  letI := N.groupHaar_isHaar
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe,
    (sheetTranslation R.A P.v₀ l).measurableEmbedding.integral_map, integral_complex_ofReal,
    GaussianSmoothing.positiveSheet_eq N P]
  rfl

lemma positive_orbit_sheet_mass (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (a : Fˣ) (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A =>
      ∫ y : Sheet R.A l, GaussianSmoothing.radial P (R.A.diagonal (γ.val * a) * y.val)
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l) ∧
    (∑' γ : ThetaReflectionData.rationalGamma R.A,
      ∫ y : Sheet R.A l, GaussianSmoothing.radial P (R.A.diagonal (γ.val * a) * y.val)
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l) = P.positiveSheet (q R.A a * l) := by
  letI := N.groupHaar_isHaar
  have hu := integral_mul_unfold R.A P.v₀ N.groupHaar a l
    (pregroupingSheet R.A P.v₀ l) (pregroupingSheet_fundamental R.A P.v₀ N.groupHaar l)
    (fun y => (GaussianSmoothing.radial P y : ℂ)) (positive_full_sheet_integrable R N P (q R.A a * l))
  have hs := hu.1.map Complex.reCLM Complex.reCLM.continuous
  simp only [Function.comp_def, integral_complex_ofReal, Complex.reCLM_apply, Complex.ofReal_re] at hs
  refine ⟨?_, ?_⟩
  · have h := hs.comp_injective (gammaEquiv R).injective
    simpa only [Function.comp_def, gammaEquiv_val, ← map_mul, pregroupingSheetHaar] using h
  · have hc := hu.1.hasSum.map Complex.reCLM Complex.reCLM.continuous
    rw [hu.2, positive_full_sheet_integral R N P] at hc
    have hv : (∑' γ : R.A.Gamma1, ∫ y in pregroupingSheet R.A P.v₀ l,
        GaussianSmoothing.radial P (γ.val.val * R.A.diagonal a * y.val) ∂sheetHaar R.A P.v₀ N.groupHaar l) =
        P.positiveSheet (q R.A a * l) := by
      simpa only [Function.comp_def, integral_complex_ofReal, Complex.reCLM_apply, Complex.ofReal_re] using hc.tsum_eq
    have ht := (gammaEquiv R).toEquiv.tsum_eq (fun γ : R.A.Gamma1 =>
      ∫ y in pregroupingSheet R.A P.v₀ l, GaussianSmoothing.radial P (γ.val.val * R.A.diagonal a * y.val)
        ∂sheetHaar R.A P.v₀ N.groupHaar l)
    have hval (γ : ThetaReflectionData.rationalGamma R.A) :
      ((gammaEquiv R).toEquiv γ).val.val = R.A.diagonal γ.val := rfl
    simpa only [hval, ← map_mul, pregroupingSheetHaar] using ht.trans hv

lemma forwardExterior_norm_le_one {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D) (a : Fˣ) :
    ‖forwardExterior R D a‖ ≤ 1 := by
  have ht := finprod_eq_prod_of_mulSupport_subset (f := fun p : ThetaBranch.ExteriorPrime R.A => D.exteriorValue R p a)
    (s := (forwardExterior_finite R D E a).toFinset)
    (by intro p hp; exact (forwardExterior_finite R D E a).mem_toFinset.mpr hp)
  rw [forwardExterior, ht, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => exteriorValue_norm_le_one R D E p a)

lemma forwardExterior_zero_nonintegral {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D) (a : Fˣ)
    (ha : (a : F) ∉ R.A.R) : forwardExterior R D a = 0 := by
  change ¬ (∀ p, p ∉ R.A.Sf → p.valuation F (a : F) ≤ 1) at ha
  push Not at ha
  obtain ⟨p, hp, hv⟩ := ha
  apply finprod_eq_zero _ (⟨p, hp⟩ : ThetaBranch.ExteriorPrime R.A) _ (forwardExterior_finite R D E a)
  exact exteriorValue_zero_of_order_neg R D E _ _ (OrbitExpansion.order_negative_of_valuation_gt_one p a hv)

lemma orbitMass_forward_bound (N : TraceHaarTransport R) {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (P : Packet R Q) (D : SourceFactorization R Q T)
    (E : ExteriorCoefficients R Q T D) (hf : ForwardIdentity R Q T P)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A)
    (γ : ThetaReflectionData.rationalGamma R.A) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (l : PositiveAxis) :
    letI := N.groupHaar_isHaar;
    orbitMass R N T P v m true ξ γ d l ≤
      ∫ y : Sheet R.A l, GaussianSmoothing.radial P (R.A.diagonal (γ.val * Quotient.out ξ) * y.val)
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar l := by
  letI := N.groupHaar_isHaar
  have hi : Integrable (fun y : Sheet R.A l => orbitFrequencyValue R Q T v (ξ, γ)
      (signedArgument R m true y.val d)) (pregroupingSheetHaar R.A P.v₀ N.groupHaar l) :=
    continuous_pregroupingSheet_integrable R N P.v₀ l _
      ((orbitFrequencyValue_continuous R T v (ξ, γ)).comp
        ((DigitMasks.signedArgument_continuous R m true d).comp continuous_subtype_val))
  have hj := continuous_pregroupingSheet_integrable R N P.v₀ l
    (fun y => (GaussianSmoothing.radial P (R.A.diagonal (γ.val * Quotient.out ξ) * y.val) : ℂ))
    (Complex.continuous_ofReal.comp ((GaussianSmoothing.continuous_radial P).comp (continuous_const.mul continuous_subtype_val)))
  apply integral_mono hi.norm (Complex.reCLM.integrable_comp hj)
  intro y
  dsimp only
  rw [orbit_forward_digit_norm R D, rational_diagonal_norm R D E P hf, positive_profile_norm R,
    mul_comm (Quotient.out ξ) γ.val]
  exact mul_le_of_le_one_left (GaussianSmoothing.radial_nonneg P _) (forwardExterior_norm_le_one R D E _)

lemma orbit_forward_zero_off_support {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (P : Packet R Q) (hf : ForwardIdentity R Q T P)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A)
    (γ : ThetaReflectionData.rationalGamma R.A) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m))
    (h : ((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ : Fˣ) : F) ∉ R.A.R) :
    orbitFrequencyValue R Q T v (ξ, γ) (signedArgument R m true y d) = 0 := by
  have hx : (Quotient.out ξ : Fˣ).val ∉ R.A.R := by
    intro hx
    apply h
    have hm : (ThetaReflectionData.rowUnit R.A m : F) ∈ R.A.R := m.val.property
    exact R.A.R.mul_mem (R.A.R.pow_mem hm 2) hx
  have ha : ((Quotient.out ξ * γ.val : Fˣ) : F) ∉ R.A.R := fun ha => hx ((gamma_integral_iff R γ _).mp ha)
  apply norm_eq_zero.mp
  rw [orbit_forward_digit_norm R D, rational_diagonal_norm R D E P hf,
    forwardExterior_zero_nonintegral R D E _ ha, norm_zero, zero_mul]

 theorem orbitMass_forward_summable_bound (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (hf : ForwardIdentity R Q T P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v m ξ d (l : PositiveAxis),
      Summable (fun γ => orbitMass R N T P v m true ξ γ d l) ∧
      (∑' γ, orbitMass R N T P v m true ξ γ d l) ≤ K * (l.val ^ 2)⁻¹ * frequencyMajorant R m ξ := by
  obtain ⟨K, hK, hb⟩ := positiveSheet_inverse_square_bound R N P
  refine ⟨K, hK, ?_⟩
  intro v m ξ d l
  letI := N.groupHaar_isHaar
  by_cases hx : ((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ : Fˣ) : F) ∈ R.A.R
  · have hs := positive_orbit_sheet_mass R N P (Quotient.out ξ) l
    have ht : Summable (fun γ => orbitMass R N T P v m true ξ γ d l) :=
      Summable.of_nonneg_of_le (fun γ => orbitMass_nonneg R N T P v m true ξ γ d l)
        (fun γ => orbitMass_forward_bound R N T P D E hf v ξ γ m d l) hs.1
    refine ⟨ht, ?_⟩
    have hle := Summable.tsum_le_tsum (fun γ => orbitMass_forward_bound R N T P D E hf v ξ γ m d l) ht hs.1
    rw [hs.2] at hle
    refine hle.trans ((hb (q R.A (Quotient.out ξ) * l)).trans_eq ?_)
    have hn : (q R.A (Quotient.out ξ)).val = ThetaReflectionData.frequencyNorm R.A ξ := by
      have he := ThetaReflectionData.frequencyNorm_mk R.A (Quotient.out ξ)
      simpa only [Quotient.out_eq, q] using he.symm
    simp only [frequencyMajorant, ite_eq_left hx, zpow_neg, zpow_ofNat]
    change K / ((q R.A (Quotient.out ξ)).val * l.val) ^ 2 = _
    rw [hn]; simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]; ring
  · have he (γ : ThetaReflectionData.rationalGamma R.A) : orbitMass R N T P v m true ξ γ d l = 0 := by
      unfold orbitMass
      simp only [orbit_forward_zero_off_support R D E P hf v ξ γ _ m d hx, norm_zero, integral_zero]
    simp only [he, tsum_zero, frequencyMajorant, ite_eq_right hx, mul_zero, le_refl]
    exact ⟨summable_zero, trivial⟩
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma orbitMass_forward_joint_bound (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (hf : ForwardIdentity R Q T P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v m d (l : PositiveAxis),
      Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
        orbitMass R N T P v m true i.1 i.2 d l) ∧
      (∑' i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A,
        orbitMass R N T P v m true i.1 i.2 d l) ≤
        K * (l.val ^ 2)⁻¹ * (∑' ξ, frequencyMajorant R m ξ) := by
  obtain ⟨K, hK, hb⟩ := orbitMass_forward_summable_bound R N T P D E hf
  refine ⟨K, hK, ?_⟩
  intro v m d l
  have hξ : Summable (fun ξ => ∑' γ, orbitMass R N T P v m true ξ γ d l) :=
    Summable.of_nonneg_of_le (fun ξ => tsum_nonneg (fun γ => orbitMass_nonneg R N T P v m true ξ γ d l))
      (fun ξ => (hb v m ξ d l).2) ((frequencyMajorant_summable R m).mul_left (K * (l.val ^ 2)⁻¹))
  have hs := (summable_prod_of_nonneg (fun i => orbitMass_nonneg R N T P v m true i.1 i.2 d l)).mpr
    ⟨fun ξ => (hb v m ξ d l).1, hξ⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun ξ => (hb v m ξ d l).2) hξ
    ((frequencyMajorant_summable R m).mul_left (K * (l.val ^ 2)⁻¹))

lemma orbitMass_forward_smoothed (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (hf : ForwardIdentity R Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (Z : ℝ) (hZ : 0 < Z) :
    (∀ i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A,
      Integrable (fun t : PositiveAxis => ‖P.kernel t.val‖ * ‖digitWeight R m d‖ *
        orbitMass R N T P v m true i.1 i.2 d ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar) ∧
    Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
      ∫ t : PositiveAxis, ‖P.kernel t.val‖ * ‖digitWeight R m d‖ *
        orbitMass R N T P v m true i.1 i.2 d ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar) := by
  obtain ⟨K, hK, hb⟩ := orbitMass_forward_joint_bound R N T P D E hf
  let C : ℝ := ‖digitWeight R m d‖ * K * Z ^ 2 * (∑' ξ, frequencyMajorant R m ξ)
  apply dominated_nonnegative_series
    (g := fun t : PositiveAxis => C * (‖P.kernel t.val‖ * (t.val ^ 2)⁻¹))
  · intro i t
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (orbitMass_nonneg R N T P _ _ _ _ _ _ _)
  · intro i
    exact (((kernel_continuous R N P).norm.stronglyMeasurable.mul stronglyMeasurable_const).mul
      (orbitMass_measurable R N T P v m true i.1 i.2 d Z hZ)).aestronglyMeasurable
  · intro t
    exact ((hb v m d ⟨t.val / Z, div_pos t.property hZ⟩).1).mul_left _
  · intro t
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left ((hb v m d ⟨t.val / Z, div_pos t.property hZ⟩).2)
      (mul_nonneg (norm_nonneg (P.kernel t.val)) (norm_nonneg (digitWeight R m d)))
    refine h.trans_eq ?_
    dsimp only [C]
    change ‖P.kernel t.val‖ * ‖digitWeight R m d‖ *
      (K * ((t.val / Z) ^ 2)⁻¹ * _) = _
    rw [div_pow, inv_div]
    simp only [div_eq_mul_inv]
    ring
  · exact (kernel_inverse_square_moment_integrable R N P).const_mul C

lemma orbit_product_integrable_of_mass (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) b Z (hZ : 0 < Z)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m))
    (hi : Integrable (fun t : PositiveAxis => ‖P.kernel t.val‖ * ‖digitWeight R m d‖ *
      orbitMass R N T P v m b i.1 i.2 d ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar) :
    letI := N.groupHaar_isHaar;
    Integrable (fun p : PositiveAxis × R.A.G1 =>
      P.kernel p.1.val * digitWeight R m d * orbitFrequencyValue R Q T v i
        (signedArgument R m b (sheetTranslation R.A P.v₀
          ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d))
      (positiveHaar.prod ((kernelHaar R.A P.v₀ N.groupHaar).restrict (pregroupingDomain R.A).carrier)) := by
  letI := N.groupHaar_isHaar
  letI : LocallyCompactSpace R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).1
  letI : SecondCountableTopology R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).2
  apply (integrable_prod_iff (orbit_product_continuous R N T P v m b i.1 i.2 d Z hZ).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [] with t
    have hc : Continuous (fun y : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩ =>
      P.kernel t.val * digitWeight R m d * orbitFrequencyValue R Q T v i (signedArgument R m b y.val d)) :=
      continuous_const.mul ((orbitFrequencyValue_continuous R T v i).comp
        ((DigitMasks.signedArgument_continuous R m b d).comp continuous_subtype_val))
    have hi := continuous_pregroupingSheet_integrable R N P.v₀ _ _ hc
    rw [pregroupingSheetHaar_eq_map] at hi
    exact (sheetTranslation R.A P.v₀ _).measurableEmbedding.integrable_map_iff.mp hi
  · have he (t : PositiveAxis) := (sheet_mass_coordinates R N P.v₀
      ⟨t.val / Z, div_pos t.property hZ⟩ (fun y =>
        P.kernel t.val * digitWeight R m d * orbitFrequencyValue R Q T v i (signedArgument R m b y.val d))).symm
    simp_rw [he, orbitMass_weighted_eq R N T P]
    exact hi

 theorem forward_orbit_product_integrable (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (hf : ForwardIdentity R Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) Z (hZ : 0 < Z)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) :
    letI := N.groupHaar_isHaar;
    Integrable (fun p : PositiveAxis × R.A.G1 =>
      P.kernel p.1.val * digitWeight R m d * orbitFrequencyValue R Q T v i
        (signedArgument R m true (sheetTranslation R.A P.v₀
          ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d))
      (positiveHaar.prod ((kernelHaar R.A P.v₀ N.groupHaar).restrict (pregroupingDomain R.A).carrier)) :=
  orbit_product_integrable_of_mass R N T P v m true Z hZ i d
    ((orbitMass_forward_smoothed R N T P D E hf v m d Z hZ).1 i)

 theorem forward_orbit_pregrouping (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (hf : ForwardIdentity R Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) Z (hZ : 0 < Z) :
    letI := N.groupHaar_isHaar;
    Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
      ∑ d : ThetaDigitAverage.Dig (RowPrime R m),
        ∫ t : PositiveAxis, ∫ y : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
          ‖P.kernel t.val * digitWeight R m d * orbitFrequencyValue R Q T v i
            (signedArgument R m true y.val d)‖
          ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar) := by
  letI := N.groupHaar_isHaar
  simp_rw [orbitMass_weighted_eq R N T P]
  exact summable_sum (fun d _ => (orbitMass_forward_smoothed R N T P D E hf v m d Z hZ).2)
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem reverseAbsolute (N : TraceHaarTransport R)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)
    (hf : ForwardIdentity R Q T P) (H : SameResidueProfiles R Q T P) :
    ReverseAbsolute R N Q T P := by
  apply reverseAbsolute_of_orbit R N T P
  · intro v m b Z hZ
    cases b with
    | false => exact reverse_orbit_pregrouping R N T P D E H v m Z hZ
    | true => exact forward_orbit_pregrouping R N T P D E hf v m Z hZ
  · intro v m b Z hZ i d
    cases b with
    | false => exact reverse_orbit_product_integrable R N T P D E H v m Z hZ i d
    | true => exact forward_orbit_product_integrable R N T P D E hf v m Z hZ i d

def jointReverseAbsoluteSources {N : TraceHaarTransport R} (C : JointSameResidueProfileSources R N) : JointReverseAbsoluteSources R N where
  toJointSameResidueProfileSources := C
  absolute := reverseAbsolute R C.transport C.realization C.packet C.factorization
    C.exterior C.forward C.profiles
end DedekindZetaZeroFree.OrbitFrequencies
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.WeightedQuotientIntegrability
section






noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
open DedekindZetaZeroFree.ThetaProfileHaarSheets DedekindZetaZeroFree.ThetaSheetExactUnfolding
namespace DedekindZetaZeroFree.ThetaExpansion.QuotientDescent
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_theta_quotient_integrable
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (C : JointMellinGaussianSources R N)
    (hdesc : ∀ v m b (γ : R.A.Gamma) y,
      weightedDigits R C.sources C.realization C.packet v m b (γ.val * y) =
        weightedDigits R C.sources C.realization C.packet v m b y) :
    ∀ v m b l, letI := C.transport.groupHaar_isHaar;
      Integrable (quotientTheta R C.sources C.realization C.packet v m b l)
        (sheetQuotientHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
  intro v m b l
  letI := C.transport.groupHaar_isHaar
  exact DedekindZetaZeroFree.DigitMasks.quotient_integrable_of_continuous_bdd_weight
    R.A C.packet.v₀ C.transport.groupHaar l
    (signedDigits R C.sources C.realization v m b)
    (DedekindZetaZeroFree.DigitMasks.thetaWeight R C.packet v)
    (quotientTheta R C.sources C.realization C.packet v m b l)
    (DedekindZetaZeroFree.DigitMasks.signedDigits_continuous R C.realization v m b)
    (DedekindZetaZeroFree.DigitMasks.thetaWeight_measurable R C.packet v)
    (DedekindZetaZeroFree.DigitMasks.thetaWeight_norm_le_one R C.packet v)
    (DedekindZetaZeroFree.DigitMasks.quotientTheta_projection R C.realization C.packet
      hdesc v m b l)
end DedekindZetaZeroFree.ThetaExpansion.QuotientDescent

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.PrimeGeneratorFrequencyIndex
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoordinateProof renaming idealEquiv → ThetaBranch.CanonicalCoordinateProof.idealEquiv

open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoordinateProof renaming order_eq_of_frequency_eq → ThetaBranch.CanonicalCoordinateProof.order_eq_of_frequency_eq
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoordinateProof renaming exterior_ideal_of_exponents → ThetaBranch.CanonicalCoordinateProof.exterior_ideal_of_exponents
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoordinateProof renaming squarefree_of_exponents_le_one → ThetaBranch.CanonicalCoordinateProof.squarefree_of_exponents_le_one
open _root_.DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical renaming ord_prod → ord_prod
open _root_.DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical renaming ord_pow → ord_pow
open _root_.DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical renaming prime_ord → prime_ord
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

abbrev ForwardIndex := ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior

def forwardFrequency (j : ForwardIndex R) : ThetaReflectionData.Frequency R.A :=
  QuotientGroup.mk (forwardGenerator R j.1 j.2)

lemma forwardFrequency_injective : Function.Injective (forwardFrequency R) := by
  intro j k he
  have ho (p : ThetaBranch.ExteriorPrime R.A) :=
    ThetaBranch.CanonicalCoordinateProof.order_eq_of_frequency_eq R.A _ _ he p
  simp only [forwardGenerator_order] at ho
  have hj := ExteriorWhittakerValues.NumericalSpherical.squarefree_exps R.A j.1
  have hk := ExteriorWhittakerValues.NumericalSpherical.squarefree_exps R.A k.1
  have hex (p : ThetaBranch.ExteriorPrime R.A) :
      idealPrimeExponent p.val.asIdeal j.1.val.val = idealPrimeExponent p.val.asIdeal k.1.val.val ∧
      idealPrimeExponent p.val.asIdeal j.2.val = idealPrimeExponent p.val.asIdeal k.2.val := by
    have := ho p
    have := hj p
    have := hk p
    omega
  apply Prod.ext
  · apply Subtype.ext
    apply (ThetaBranch.CanonicalCoordinateProof.idealEquiv R.A).injective
    ext p
    exact (hex p).1
  · apply (ThetaBranch.CanonicalCoordinateProof.idealEquiv R.A).injective
    ext p
    exact (hex p).2

lemma forwardFrequency_exists (a : Fˣ)
    (ha : ThetaReflectionData.rationalClass R.A a ∈ R.probe.correction.B)
    (ho : ∀ p : ThetaBranch.ExteriorPrime R.A,
      0 ≤ ThetaBranch.order p.val a ∧ (ThetaBranch.order p.val a % 3 = 0 ∨ ThetaBranch.order p.val a % 3 = 1)) :
    ∃ j : ForwardIndex R, forwardFrequency R j = QuotientGroup.mk a := by
  let e := fun p : ThetaBranch.ExteriorPrime R.A => (ThetaBranch.order p.val a).toNat % 3
  let f := fun p : ThetaBranch.ExteriorPrime R.A => (ThetaBranch.order p.val a).toNat / 3
  have he : {p | e p ≠ 0}.Finite := (exterior_order_support_finite R a).subset (by
    intro p hp hn; exact hp (by simp [e, hn]))
  have hf : {p | f p ≠ 0}.Finite := (exterior_order_support_finite R a).subset (by
    intro p hp hn; exact hp (by simp [f, hn]))
  obtain ⟨c, hc⟩ := ThetaBranch.CanonicalCoordinateProof.exterior_ideal_of_exponents R.A e he
  obtain ⟨n, hn⟩ := ThetaBranch.CanonicalCoordinateProof.exterior_ideal_of_exponents R.A f hf
  have hsf : Squarefree c.val := by
    apply ThetaBranch.CanonicalCoordinateProof.squarefree_of_exponents_le_one R.A c
    intro p
    rw [hc]
    dsimp [e]
    have h := ho p
    have ht := Int.toNat_of_nonneg h.1
    omega
  let j : ForwardIndex R := (⟨c, hsf⟩, n)
  refine ⟨j, ?_⟩
  apply allowed_frequency_eq R
  · rw [R.probe.sameComplement]; exact forwardGenerator_allowed R _ _
  · rwa [R.probe.sameComplement]
  intro p
  rw [forwardGenerator_order, hc, hn]
  dsimp [e, f]
  have ht := Int.toNat_of_nonneg (ho p).1
  omega

lemma forwardExterior_supported {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (a : Fˣ) (ha : forwardExterior R C a ≠ 0) (p : ThetaBranch.ExteriorPrime R.A) :
    0 ≤ ThetaBranch.order p.val a ∧
      (ThetaBranch.order p.val a % 3 = 0 ∨ ThetaBranch.order p.val a % 3 = 1) := by
  have hp : C.factorization.exteriorValue R p a ≠ 0 := by
    intro hz
    exact ha (finprod_eq_zero _ p hz (forwardExterior_finite R C a))
  rw [C.exterior.rational_exact] at hp
  unfold ThetaBranch.sphericalFactor sexticSphericalCoefficient at hp
  split_ifs at hp <;> simp_all <;> omega

lemma forwardGenerator_primeProduct (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior)
    (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (hc : ∀ p ∉ P, idealPrimeExponent p.val.asIdeal c.val.val = 0)
    (hn : ∀ p ∉ P, idealPrimeExponent p.val.asIdeal n.val = 0) :
    (QuotientGroup.mk (forwardGenerator R c n) : ThetaReflectionData.Frequency R.A) =
      QuotientGroup.mk (∏ p ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) ^
        (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val)) := by
  apply allowed_frequency_eq R
  · rw [R.probe.sameComplement]; exact forwardGenerator_allowed R c n
  · rw [map_prod]
    have hm (T : Finset (ThetaBranch.ExteriorPrime R.A)) :
        (∏ p ∈ T, ThetaReflectionData.rationalClass R.A
          (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) ^
            (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val))) ∈
          R.probe.allowed.B := by
      induction T using Finset.induction_on with
      | empty => simpa using R.probe.allowed.B.one_mem
      | @insert p T hp ih =>
        rw [Finset.prod_insert hp]
        apply R.probe.allowed.B.mul_mem
        · rw [map_pow]; exact R.probe.allowed.B.pow_mem (R.probe.allowed.allowed _) _
        · exact ih
    exact hm P
  intro p
  rw [forwardGenerator_order, ord_prod]
  simp_rw [ord_pow, prime_ord]
  by_cases hp : p ∈ P
  · simp [hp]
  · simp [hp, hc p hp, hn p hp]

lemma forwardExterior_eq_of_frequency_eq {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (a b : Fˣ) (he : (QuotientGroup.mk a : ThetaReflectionData.Frequency R.A) = QuotientGroup.mk b) :
    forwardExterior R C a = forwardExterior R C b := by
  let γ : ThetaReflectionData.rationalGamma R.A := ⟨a / b, QuotientGroup.eq_iff_div_mem.mp he⟩
  have h : a = b * γ.val := by dsimp [γ]; simp
  rw [h, forwardExterior_gamma]

lemma forwardMask_eq_of_frequency_eq (m : ThetaReflectionData.Row R.A)
    (a b : Fˣ) (he : (QuotientGroup.mk a : ThetaReflectionData.Frequency R.A) = QuotientGroup.mk b) :
    forwardMask R m a = forwardMask R m b := by
  let γ : ThetaReflectionData.rationalGamma R.A := ⟨a / b, QuotientGroup.eq_iff_div_mem.mp he⟩
  have h : a = b * γ.val := by dsimp [γ]; simp
  rw [h, forwardMask_gamma]

lemma L_eq_of_frequency_eq {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (a b : Fˣ)
    (he : (QuotientGroup.mk a : ThetaReflectionData.Frequency R.A) = QuotientGroup.mk b) :
    Characters.L R v a = Characters.L R v b := by
  let γ : ThetaReflectionData.rationalGamma R.A := ⟨a / b, QuotientGroup.eq_iff_div_mem.mp he⟩
  have h : a = b * γ.val := by dsimp [γ]; simp
  rw [← packet_branch_rational R C.packet, h, map_mul, map_mul,
    packet_branch_gamma, mul_one, packet_branch_rational]

open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoefficientProof renaming extSupport → ThetaBranch.CanonicalCoefficientProof.extSupport
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoefficientProof renaming mem_extSupport → ThetaBranch.CanonicalCoefficientProof.mem_extSupport
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoefficientProof renaming ext_prod_val → ThetaBranch.CanonicalCoefficientProof.ext_prod_val
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoefficientProof renaming ideal_factorization → ThetaBranch.CanonicalCoefficientProof.ideal_factorization
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoefficientProof renaming support_prod → ThetaBranch.CanonicalCoefficientProof.support_prod
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoefficientProof renaming exp_zero → ThetaBranch.CanonicalCoefficientProof.exp_zero
 alias ThetaBranch.extSupport := ThetaBranch.CanonicalCoefficientProof.extSupport

private alias ThetaBranch.exp_zero := ThetaBranch.CanonicalCoefficientProof.exp_zero

lemma exterior_factorization (I : R.A.Exterior) (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (hP : ThetaBranch.extSupport R.A I ⊆ P) :
    I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val := by
  have h : (∏ p ∈ ThetaBranch.extSupport R.A I,
      p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) = I.val := by
    unfold ThetaBranch.extSupport
    exact (ThetaBranch.CanonicalCoefficientProof.ext_prod_val R.A I
      (fun p => p.asIdeal ^ idealPrimeExponent p.asIdeal I.val)).trans
      ((ThetaBranch.CanonicalCoefficientProof.support_prod I.val I.property.1
        (fun p => p ^ idealPrimeExponent p I.val)).trans
        (ThetaBranch.CanonicalCoefficientProof.ideal_factorization I.val I.property.1).symm)
  refine h.symm.trans (Finset.prod_subset hP ?_)
  intro p hp hn
  have hs : p.val ∉ ThetaBranch.support I.val := by
    simpa only [ThetaBranch.extSupport, ThetaBranch.CanonicalCoefficientProof.mem_extSupport] using hn
  rw [ThetaBranch.exp_zero _ _ hs, pow_zero]

lemma forwardExterior_generator {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    forwardExterior R C (forwardGenerator R c n) = R.probe.coefficients.gammaTwo c /
      ((Real.sqrt (R.A.exteriorNorm c.val) : ℂ) * (R.A.exteriorNorm n : ℂ)) := by
  let P := ThetaBranch.extSupport R.A c.val ∪ ThetaBranch.extSupport R.A n
  have hc (p : ThetaBranch.ExteriorPrime R.A) (hp : p ∉ P) :
      idealPrimeExponent p.val.asIdeal c.val.val = 0 := by
    apply ThetaBranch.exp_zero
    exact fun h => hp (Finset.mem_union_left _
      (by simpa only [ThetaBranch.extSupport, ThetaBranch.CanonicalCoefficientProof.mem_extSupport] using h))
  have hn (p : ThetaBranch.ExteriorPrime R.A) (hp : p ∉ P) :
      idealPrimeExponent p.val.asIdeal n.val = 0 := by
    apply ThetaBranch.exp_zero
    exact fun h => hp (Finset.mem_union_right _
      (by simpa only [ThetaBranch.extSupport, ThetaBranch.CanonicalCoefficientProof.mem_extSupport] using h))
  let b := ∏ p ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) ^
        (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val)
  have he : (QuotientGroup.mk (forwardGenerator R c n) : ThetaReflectionData.Frequency R.A) = QuotientGroup.mk b :=
    forwardGenerator_primeProduct R c n P hc hn
  rw [forwardExterior_eq_of_frequency_eq R C _ b he]
  rw [forwardExterior_eq_prod R C b P (by
    intro p hp
    apply (order_eq_zero_iff _ _).mp
    rw [← ThetaBranch.CanonicalCoordinateProof.order_eq_of_frequency_eq R.A _ _ he p,
      forwardGenerator_order, hc p hp, hn p hp]
    simp)]
  exact C.exterior.crt_product c n P
    (exterior_factorization R c.val P Finset.subset_union_left)
    (exterior_factorization R n P Finset.subset_union_right)

lemma forwardModulus_generates (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    R.A.Generates (forwardIdeal R c n) (ThetaReflectionData.forwardModulus R.A R.probe.coefficients c n) := by
  constructor
  · exact mul_ne_zero (R.probe.coefficients.generates c.val).1
      (pow_ne_zero 3 (R.probe.coefficients.generates n).1)
  · change Ideal.span {R.probe.coefficients.generator c.val * R.probe.coefficients.generator n ^ 3} = _
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      (R.probe.coefficients.generates c.val).2, (R.probe.coefficients.generates n).2]
    exact (by unfold forwardIdeal SArithmeticData.extendIdeal; rw [Ideal.map_mul, Ideal.map_pow])

lemma forwardGenerator_norm (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    (q R.A (forwardGenerator R c n)).val = R.A.exteriorNorm c.val * R.A.exteriorNorm n ^ 3 := by
  change R.A.norm (R.A.diagonal (forwardGenerator R c n)) = _
  rw [R.A.generator_norm (forwardIdeal R c n) _ (forwardModulus_generates R c n) _
    (forwardGenerator_val R c n)]
  simp only [SArithmeticData.exteriorNorm, forwardIdeal, idealNorm, map_mul, map_pow,
    Nat.cast_mul, Nat.cast_pow]

lemma forwardGenerator_rowCharacter (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior)
    (m : R.A.R) : ThetaReflectionData.forwardRowCharacter R.A R.probe.coefficients c n m =
      R.σ (R.A.sexticResidue (forwardIdeal R c n) m) := by
  rw [show ThetaReflectionData.forwardRowCharacter R.A R.probe.coefficients c n m =
    NormalizedProbe.exteriorSexticRowCharacter R.A R.σ (forwardIdeal R c n) m from
      R.probe.exteriorCharacters _ _ _ (forwardModulus_generates R c n), exteriorCharacter_eq_sextic]

lemma forwardGenerator_theta (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    R.probe.coefficients.theta (ThetaReflectionData.forwardModulus R.A R.probe.coefficients c n) =
      (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id
        (R.A.diagonal (forwardGenerator R c n)) : ℂ) := by
  rw [R.probe.theta_principal ⟨_, (forwardModulus_generates R c n).1⟩]
  have he : ThetaReflectionData.rowUnit R.A
    ⟨ThetaReflectionData.forwardModulus R.A R.probe.coefficients c n,
      (forwardModulus_generates R c n).1⟩ = forwardGenerator R c n :=
    Units.ext (forwardGenerator_val R c n).symm
  rw [he, R.probe.principalIdele]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.GroupedForwardOrbitEvaluation
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma groupedOrbitTerm_forward_generator {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m)
    (Z : ℝ) (hZ : 0 < Z) (j : ForwardIndex R) :
    groupedOrbitTerm R C (QuotientGroup.mk D.epsilon) m true Z hZ (forwardFrequency R j) =
      ThetaReflectionData.forwardSummand R.A R.probe.coefficients m Z j.1 j.2 := by
  let a := forwardGenerator R j.1 j.2
  have he : (QuotientGroup.mk (Quotient.out (forwardFrequency R j)) : ThetaReflectionData.Frequency R.A) =
      QuotientGroup.mk a := Quotient.out_eq _
  have hg : ThetaReflectionData.rationalClass R.A (Quotient.out (forwardFrequency R j)) ∈
      R.probe.correction.B := by
    have hh := congrArg (ThetaReflectionData.frequencyClass R.A) he
    simp only [ThetaReflectionData.frequencyClass_mk] at hh
    rw [hh]
    exact forwardGenerator_allowed R j.1 j.2
  have hi : (Quotient.out (forwardFrequency R j) : Fˣ).val ∈ R.A.R := by
    let γ : ThetaReflectionData.rationalGamma R.A :=
      ⟨Quotient.out (forwardFrequency R j) / a, QuotientGroup.eq_iff_div_mem.mp he⟩
    have h : Quotient.out (forwardFrequency R j) = a * γ.val := by dsimp [γ]; simp
    rw [h]
    have ha := forwardGenerator_integral R j.1 j.2
    intro p hp
    simp only [Units.val_mul, map_mul, gamma_valuation R γ ⟨p, hp⟩, mul_one]
    exact ha p hp
  rw [groupedOrbitTerm_forward_allowed R C hx _ m _ Z hZ hi hg,
    forwardMask_eq_of_frequency_eq R m _ a he,
    forwardExterior_eq_of_frequency_eq R C _ a he,
    L_eq_of_frequency_eq R C _ _ a he]
  have hq : (q R.A (Quotient.out (forwardFrequency R j))).val = (q R.A a).val := by
    exact congrArg (ThetaReflectionData.frequencyNorm R.A) he
  rw [hq]
  have hm := forwardMask_mul_L R m D (forwardIdeal R j.1 j.2)
    (ThetaReflectionData.forwardModulus R.A R.probe.coefficients j.1 j.2) a
    (forwardModulus_generates R j.1 j.2) (forwardGenerator_val R j.1 j.2)
    (forwardGenerator_allowed R j.1 j.2)
  change _ = _ at hm
  have hmul : forwardMask R m a * forwardExterior R C a * Characters.L R (QuotientGroup.mk D.epsilon) a =
      forwardExterior R C a * (forwardMask R m a * Characters.L R (QuotientGroup.mk D.epsilon) a) := by ring
  rw [hmul, hm, forwardExterior_generator R C, ← forwardGenerator_theta,
    forwardGenerator_norm R, ← forwardGenerator_rowCharacter]
  unfold ThetaReflectionData.forwardSummand ThetaReflectionData.forwardArithmeticWeight
  ring

lemma groupedOrbitTerm_forward_support {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ThetaReflectionData.Frequency R.A)
    (hξ : groupedOrbitTerm R C v m true Z hZ ξ ≠ 0) :
    ξ ∈ Set.range (forwardFrequency R) := by
  by_cases ha : (Quotient.out ξ : Fˣ).val ∈ R.A.R
  · by_cases hb : ThetaReflectionData.rationalClass R.A (Quotient.out ξ) ∈ R.probe.correction.B
    · have he := groupedOrbitTerm_forward_allowed R C hx v m ξ Z hZ ha hb
      have hn : forwardExterior R C (Quotient.out ξ) ≠ 0 := by
        intro hz
        rw [hz, mul_zero, zero_mul, zero_mul] at he
        exact hξ he
      obtain ⟨j, hj⟩ := forwardFrequency_exists R (Quotient.out ξ) hb
        (fun p => forwardExterior_supported R C _ hn p)
      exact ⟨j, hj.trans (Quotient.out_eq ξ)⟩
    · exact False.elim (hξ (groupedOrbitTerm_forward_nonallowed R C v m ξ Z hZ ha hb))
  · exact False.elim (hξ (groupedOrbitTerm_forward_nonintegral R C v m ξ Z hZ ha))

theorem forward_orbit_evaluation {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (u : R.A.Rˣ) (h d : R.A.Exterior)
    (hh : Powerful h.val) (hd : Squarefree d.val) (hc : h.val ⊔ d.val = ⊤)
    (Z : ℝ) (hZ : 0 < Z) :
    HasSum (orbitTerm R C (rowClass R u)
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z hZ)
      (ThetaReflectionData.forwardB R.A R.probe.coefficients
        (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z) := by
  let m := ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d
  obtain ⟨D, _, _⟩ := SignedUnfoldingSub7.dyadic_row_factorization R u h d hh hd hc
  have hv := dyadicRow_companion R u h d D
  have heval (j : ForwardIndex R) : groupedOrbitTerm R C (rowClass R u) m true Z hZ (forwardFrequency R j) =
      ThetaReflectionData.forwardSummand R.A R.probe.coefficients m Z j.1 j.2 := by
    rw [← hv]
    exact groupedOrbitTerm_forward_generator R C hx m D Z hZ j
  have heq : (∑' ξ, groupedOrbitTerm R C (rowClass R u) m true Z hZ ξ) =
      ThetaReflectionData.forwardB R.A R.probe.coefficients m Z := by
    rw [← (forwardFrequency_injective R).tsum_eq
      (fun ξ => groupedOrbitTerm_forward_support R C hx (rowClass R u) m Z hZ ξ)]
    simp_rw [heval]
    exact (MomentSources.forward_hasSum R m Z hZ).tsum_eq
  have hg := groupedOrbitTerm_hasSum R C hx (rowClass R u) m true Z hZ
  have hall := (hx (rowClass R u) m true Z hZ).2.2.1.of_norm.hasSum
  have htotal : (∑' i, orbitTerm R C (rowClass R u) m true Z hZ i) =
      ThetaReflectionData.forwardB R.A R.probe.coefficients m Z := hg.tsum_eq.symm.trans heq
  rw [← htotal]
  exact hall

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.PositiveOrbitSeriesEvaluation
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem forward_orbit_evaluation {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (u : R.A.Rˣ) (h d : R.A.Exterior)
    (hh : Powerful h.val) (hd : Squarefree d.val) (hc : h.val ⊔ d.val = ⊤)
    (Z : ℝ) (hZ : 0 < Z) :
    HasSum (orbitTerm R C (rowClass R u)
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z hZ)
      (ThetaReflectionData.forwardB R.A R.probe.coefficients
        (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z) := by
  exact DedekindZetaZeroFree.OrbitExpansion.forward_orbit_evaluation R C hx u h d hh hd hc Z hZ

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end
