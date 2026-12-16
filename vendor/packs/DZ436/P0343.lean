-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0311
public import DZ436.P0321
public import DZ436.P0336
public import DZ436.P0242
public import DZ436.P0270
public import DZ436.P0338
public import DZ436.P0309
public import DZ436.P0315
public import DZ436.P0255
public import DZ436.P0348
public import DZ436.P0331
public import DZ436.P0319
public import DZ436.P0313
public import DZ436.P0234
public import DZ436.P0232
public import DZ436.P0217
public import DZ436.P0287

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.MinkowskiCuspHeight
section







noncomputable section

open scoped nonZeroDivisors Classical

open NumberField

namespace DedekindZetaZeroFree.CuspHeightProof

variable (F : Type*) [Field F] [NumberField F]

def coordEquiv (hF : InfinitePlace.nrRealPlaces F = 0) :
    CuspShortRows.Space (InfinitePlace.nrComplexPlaces F) ≃ₗ[ℝ]
      (Fin 2 → mixedEmbedding.mixedSpace F) where
  toFun r j := (0, fun w => r (Fintype.equivFin {w : InfinitePlace F // w.IsComplex} w, j))
  invFun f := WithLp.toLp 2 (fun ij => (f ij.2).2
    ((Fintype.equivFin {w : InfinitePlace F // w.IsComplex}).symm ij.1))
  left_inv r := by ext ij; simp
  right_inv f := by
    haveI : IsEmpty {w : InfinitePlace F // w.IsReal} := Fintype.card_eq_zero_iff.mp hF
    funext j
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · funext w; simp
  map_add' r s := by ext j w <;> simp
  map_smul' a r := by ext j w <;> simp

def rowBasis (hF : InfinitePlace.nrRealPlaces F = 0) :=
  (Pi.basis (fun _ : Fin 2 => mixedEmbedding.latticeBasis F)).map (coordEquiv F hF).symm

def rowLattice (hF : InfinitePlace.nrRealPlaces F = 0) :
    Submodule ℤ (CuspShortRows.Space (InfinitePlace.nrComplexPlaces F)) :=
  Submodule.span ℤ (Set.range (rowBasis F hF))

instance instDiscreteTopologyCuspRowLattice (hF : InfinitePlace.nrRealPlaces F = 0) : DiscreteTopology (rowLattice F hF) := by
  unfold rowLattice rowBasis
  infer_instance

end DedekindZetaZeroFree.CuspHeightProof

end

section

noncomputable section
open scoped nonZeroDivisors Classical
open NumberField

namespace DedekindZetaZeroFree.CuspHeightProof
variable (F : Type*) [Field F] [NumberField F]

private theorem mem_coords (hF : InfinitePlace.nrRealPlaces F = 0)
    (r : CuspShortRows.Space (InfinitePlace.nrComplexPlaces F)) (hr : r ∈ rowLattice F hF)
    (j : Fin 2) : coordEquiv F hF r j ∈ mixedEmbedding.integerLattice F := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only [rowBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    rw [Pi.basis_apply]
    by_cases h : j = i.1
    · subst j
      simp only [Pi.single_eq_same]
      rw [← mixedEmbedding.span_latticeBasis]
      exact Submodule.subset_span (Set.mem_range_self _)
    · simp [Pi.single_eq_of_ne h]
  | zero => simp
  | add x y hx hy ihx ihy => simpa using add_mem ihx ihy
  | smul a x hx ih => simpa using Submodule.smul_mem (mixedEmbedding.integerLattice F) a ih

private theorem exists_integral_coords (hF : InfinitePlace.nrRealPlaces F = 0)
    (r : CuspShortRows.Space (InfinitePlace.nrComplexPlaces F)) (hr : r ∈ rowLattice F hF) :
    ∃ a b : 𝓞 F, ∀ i, r (i, 0) = (KPCusp.complexPlace F i).embedding (a : F) ∧
      r (i, 1) = (KPCusp.complexPlace F i).embedding (b : F) := by
  obtain ⟨a, ha⟩ := mem_coords F hF r hr 0
  obtain ⟨b, hb⟩ := mem_coords F hF r hr 1
  refine ⟨a, b, fun i => ?_⟩
  have ha' := congrArg (fun x : mixedEmbedding.mixedSpace F => x.2
    ((Fintype.equivFin {w : InfinitePlace F // w.IsComplex}).symm i)) ha
  have hb' := congrArg (fun x : mixedEmbedding.mixedSpace F => x.2
    ((Fintype.equivFin {w : InfinitePlace F // w.IsComplex}).symm i)) hb
  exact ⟨by simpa [coordEquiv, KPCusp.complexPlace] using ha'.symm,
    by simpa [coordEquiv, KPCusp.complexPlace] using hb'.symm⟩

private theorem nonzero_rows (hF : InfinitePlace.nrRealPlaces F = 0)
    (r : CuspShortRows.Space (InfinitePlace.nrComplexPlaces F)) (hr : r ∈ rowLattice F hF)
    (hr0 : r ≠ 0) (i : Fin (InfinitePlace.nrComplexPlaces F)) :
    CuspShortRows.row _ r i ≠ 0 := by
  obtain ⟨a, b, hab⟩ := exists_integral_coords F hF r hr
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [CuspShortRows.row, (hab i).1] at h0
  rw [CuspShortRows.row, (hab i).2] at h1
  have ha : (a : F) = 0 := (KPCusp.complexPlace F i).embedding.injective (by simpa using h0)
  have hb : (b : F) = 0 := (KPCusp.complexPlace F i).embedding.injective (by simpa using h1)
  apply hr0
  ext ⟨k, j⟩
  fin_cases j <;> simp [(hab k).1, (hab k).2, ha, hb]

private theorem iwasawa_norm (a b x : ℂ) (y : ℝ) (hy : 0 < y) :
    ‖WithLp.toLp 2 (Matrix.vecMul ![a,b] (CuspShortRows.iwasawaMatrix (x,y)))‖ ^ 2 =
      (‖a*x+b‖ ^ 2 + ‖a‖ ^ 2 * y^2) / y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hs2 := Real.sq_sqrt hy.le
  have hsc : (Real.sqrt y : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hv : Matrix.vecMul ![a,b] (CuspShortRows.iwasawaMatrix (x,y)) =
      ![a * (Real.sqrt y : ℂ), (a*x+b) / (Real.sqrt y : ℂ)] := by
    ext j
    fin_cases j <;> simp [CuspShortRows.iwasawaMatrix, Matrix.vecMul, Fin.sum_univ_two]
    ring
  rw [hv, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  field_simp
  rw [show Real.sqrt y ^ 4 = y ^ 2 by nlinarith]
  rw [hs2]
  ring

private theorem norm_height (r : KPCusp.Row F)
    (v : CuspShortRows.Space (InfinitePlace.nrComplexPlaces F))
    (hv : ∀ i, v (i,0) = (KPCusp.complexPlace F i).embedding r.val.1 ∧
      v (i,1) = (KPCusp.complexPlace F i).embedding r.val.2)
    (z : KPArch.Space (InfinitePlace.nrComplexPlaces F)) :
    CuspShortRows.height _ v
      (fun i => CuspShortRows.iwasawa ((z i).1, KPArch.height (z i)) (Real.exp_pos _)) =
    (∏ i, KPArch.height (z i)) / ∏ i, KPCusp.rowDenominator F r i (z i) := by
  have hh : ∀ i, CuspShortRows.row _ v i =
      ![(KPCusp.complexPlace F i).embedding r.val.1,
        (KPCusp.complexPlace F i).embedding r.val.2] := by
    intro i; ext j; fin_cases j <;> simp [CuspShortRows.row, (hv i).1, (hv i).2]
  simp only [CuspShortRows.height, CuspShortRows.rowNormSq, CuspShortRows.iwasawa, hh]
  have hi : ∀ i, 0 < KPArch.height (z i) := fun i => Real.exp_pos _
  simp_rw [iwasawa_norm _ _ _ _ (hi _)]
  simp only [KPCusp.rowDenominator, Finset.prod_div_distrib, inv_div]

private theorem content_lower (J : FractionalIdeal (𝓞 F)⁰ F) (hJ : J ≠ 0)
    (r : KPCusp.Row F) (a b : 𝓞 F) (ha : r.val.1 = a) (hb : r.val.2 = b) :
    0 < (FractionalIdeal.absNorm (1+J) : ℝ) ∧
      (FractionalIdeal.absNorm (1+J) : ℝ) ≤ (FractionalIdeal.absNorm (KPCusp.content F J r) : ℝ) := by
  have hn : KPCusp.content F J r ≠ 0 := by
    intro h
    change _ + _ = 0 at h
    rw [← FractionalIdeal.sup_eq_add] at h
    have hs := sup_eq_bot_iff.mp h
    have hc := FractionalIdeal.spanSingleton_eq_zero_iff.mp hs.1
    have hd := FractionalIdeal.spanSingleton_eq_zero_iff.mp ((mul_eq_zero.mp hs.2).resolve_right hJ)
    exact r.property (Prod.ext hc hd)
  have hle : KPCusp.content F J r ≤ 1+J := by
    have ha' : FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) ≤ 1 := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem]
      exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨a, rfl⟩
    have hb' : FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) ≤ 1 := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem]
      exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨b, rfl⟩
    simpa [KPCusp.content, ha, hb] using add_le_add ha' (mul_le_mul' hb' (le_refl J))
  have hN : (1+J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    intro h
    rw [← FractionalIdeal.sup_eq_add] at h
    exact one_ne_zero (sup_eq_bot_iff.mp h).1
  have hnpos : 0 < FractionalIdeal.absNorm (1+J) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hN))
  have hint : KPCusp.content F J r * (1+J)⁻¹ ≤ 1 := by
    calc _ ≤ (1+J)*(1+J)⁻¹ := mul_le_mul' hle le_rfl
         _ = 1 := mul_inv_cancel₀ hN
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hint
  have hi0 : I ≠ ⊥ := by
    intro hi
    have hz : KPCusp.content F J r * (1+J)⁻¹ = 0 := by simpa [hi] using hI.symm
    exact mul_ne_zero hn (inv_ne_zero hN) hz
  have hn1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (KPCusp.content F J r * (1+J)⁻¹) := by
    rw [← hI, FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hi0)
  rw [map_mul, map_inv₀, ← div_eq_mul_inv] at hn1
  have hbound := (le_div_iff₀ hnpos).mp hn1
  exact ⟨by exact_mod_cast hnpos, by exact_mod_cast (by simpa using hbound : FractionalIdeal.absNorm (1+J) ≤ FractionalIdeal.absNorm (KPCusp.content F J r))⟩

private theorem normalized_height_aux (hF : InfinitePlace.nrRealPlaces F = 0)
    (J : FractionalIdeal (𝓞 F)⁰ F) (hJ : J ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : KPArch.Space (InfinitePlace.nrComplexPlaces F),
      ∃ r : KPCusp.Row F, c ≤ KPCusp.normalizedHeight F J r z := by
  classical
  have hd : 1 ≤ InfinitePlace.nrComplexPlaces F := by
    have hr := InfinitePlace.card_add_two_mul_card_eq_rank F
    have hp := Module.finrank_pos (R := ℚ) (M := F)
    omega
  letI : IsZLattice ℝ (rowLattice F hF) := by unfold rowLattice rowBasis; infer_instance
  obtain ⟨c, hc, hshort⟩ := kp_cusp_minkowski_iwasawa_height
    (InfinitePlace.nrComplexPlaces F) hd (rowLattice F hF) (nonzero_rows F hF)
  have hn : 0 < (FractionalIdeal.absNorm (1+J) : ℝ) := by
    have hN : (1+J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
      intro h
      rw [← FractionalIdeal.sup_eq_add] at h
      exact one_ne_zero (sup_eq_bot_iff.mp h).1
    have hnpos : 0 < FractionalIdeal.absNorm (1+J) :=
      lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hN))
    exact_mod_cast hnpos
  refine ⟨(FractionalIdeal.absNorm (1+J) : ℝ)*c, mul_pos hn hc, fun z => ?_⟩
  obtain ⟨v, hv, hv0, hheight⟩ := hshort (fun i => ((z i).1, KPArch.height (z i)))
    (fun i => Real.exp_pos _)
  obtain ⟨a,b,hab⟩ := exists_integral_coords F hF v hv
  have hab0 : ((a : F), (b : F)) ≠ 0 := by
    intro hz
    have ha : (a : F) = 0 := congrArg Prod.fst hz
    have hb : (b : F) = 0 := congrArg Prod.snd hz
    apply hv0
    ext ⟨i,j⟩
    fin_cases j <;> simp [(hab i).1, (hab i).2, ha, hb]
  let r : KPCusp.Row F := ⟨((a : F), (b : F)), hab0⟩
  have hbound := (content_lower F J hJ r a b rfl rfl).2
  rw [norm_height F r v hab z] at hheight
  have hratio : 0 < (∏ i, KPArch.height (z i)) / ∏ i, KPCusp.rowDenominator F r i (z i) :=
    lt_of_lt_of_le hc hheight
  refine ⟨r, ?_⟩
  calc (FractionalIdeal.absNorm (1+J) : ℝ)*c ≤
      (FractionalIdeal.absNorm (1+J) : ℝ)*((∏ i, KPArch.height (z i)) / ∏ i, KPCusp.rowDenominator F r i (z i)) :=
        mul_le_mul_of_nonneg_left hheight hn.le
    _ ≤ (FractionalIdeal.absNorm (KPCusp.content F J r) : ℝ)*
      ((∏ i, KPArch.height (z i)) / ∏ i, KPCusp.rowDenominator F r i (z i)) :=
        mul_le_mul_of_nonneg_right hbound hratio.le
    _ = KPCusp.normalizedHeight F J r z := by rw [KPCusp.normalizedHeight, mul_div_assoc]

end DedekindZetaZeroFree.CuspHeightProof

namespace DedekindZetaZeroFree

theorem kp_cusp_minkowski_normalized_height (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z : KPArch.Space (NumberField.InfinitePlace.nrComplexPlaces F),
        ∃ r : KPCusp.Row F, c ≤ KPCusp.normalizedHeight F J r z := by
  exact CuspHeightProof.normalized_height_aux F hF J hJ

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.SiegelReduction.CoverFromFrameBounds
section







section

noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

theorem exists_openEmbedding_cuspQuotient
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (U : Set (KPArch.Space (KPCuspLogShape.dimension F))) (hU : IsOpen U)
    (hident : ∀ (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F)),
      z ∈ U → action F (γ : KPCuspArithmetic.PGL2 F) z ∈ U →
      (γ : KPCuspArithmetic.PGL2 F) ∈ parabolic F Γ q) :
    ∃ e : CuspQuotient F Γ q U → OrbitQuotient F Γ,
      Topology.IsOpenEmbedding e ∧
      (∀ z : U, e (Quotient.mk _ z) = projection F Γ z) := by
  have hrel (x y : U)
      (h : (Setoid.comap (Subtype.val : U → KPArch.Space (KPCuspLogShape.dimension F))
        (MulAction.orbitRel (parabolic F Γ q) (KPArch.Space (KPCuspLogShape.dimension F)))) x y) :
      projection F Γ x = projection F Γ y := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    exact ⟨⟨g, g.property.1⟩, hg⟩
  let e : CuspQuotient F Γ q U → OrbitQuotient F Γ :=
    Quotient.lift (fun z : U => projection F Γ z) hrel
  have he (z : U) : e (Quotient.mk _ z) = projection F Γ z := rfl
  refine ⟨e, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, he⟩
  · exact ((continuous_projection F Γ).comp continuous_subtype_val).quotient_lift hrel
  · intro x y hxy
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        change projection F Γ x = projection F Γ y at hxy
        obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
          (MulAction.orbitRel_apply.mp (Quotient.exact hxy))
        apply Quotient.sound
        apply MulAction.orbitRel_apply.mpr
        apply MulAction.mem_orbit_iff.mpr
        have hm : (γ : KPCuspArithmetic.PGL2 F) ∈ parabolic F Γ q :=
          hident γ y y.property (by simpa only [show action F (γ : KPCuspArithmetic.PGL2 F) y = x from hγ] using x.property)
        exact ⟨⟨γ, hm⟩, hγ⟩
  · intro V hV
    let W : Set U := (Quotient.mk _) ⁻¹' V
    have hW : IsOpen W := continuous_quotient_mk'.isOpen_preimage V hV
    have hWV : e '' V = projection F Γ '' (Subtype.val '' W) := by
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective v
        exact ⟨z, ⟨z, hv, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨Quotient.mk _ w, hw, rfl⟩
    rw [hWV]
    exact isOpenMap_projection F Γ _ (hU.isOpenEmbedding_subtypeVal.isOpenMap W hW)

theorem exists_embedding_highCusp
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (hident : ∀ (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F)),
      z ∈ highCusp F σ T → action F (γ : KPCuspArithmetic.PGL2 F) z ∈ highCusp F σ T →
      (γ : KPCuspArithmetic.PGL2 F) ∈ parabolic F Γ q) :
    ∃ e : CuspQuotient F Γ q (highCusp F σ T) → OrbitQuotient F Γ,
      Topology.IsEmbedding e ∧
      (∀ z : highCusp F σ T, e (Quotient.mk _ z) = projection F Γ z) := by
  obtain ⟨e, he, hrep⟩ := exists_openEmbedding_cuspQuotient F Γ q _
    (isOpen_highCusp F σ T) hident
  exact ⟨e, he.isEmbedding, hrep⟩

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix

namespace DedekindZetaZeroFree.KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

theorem meanHeight_conjugated_parabolic
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q)
    (g : parabolic F Γ q) (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (action F (σ⁻¹ * (g : KPCuspArithmetic.PGL2 F) * σ) z) =
        KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z := by
  obtain ⟨hupper, J, L, E, ι, ρ, hJ, hL, hLindex, hhor, hE, hindex,
    hinj, hsurj, hexact, hiota, hratio⟩ :=
    kp_cusp_arithmetic_parabolic_stabilizers F M hM Γ hΓ hcomm q σ hσ
  let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
  let u : S := ⟨σ⁻¹ * (g : KPCuspArithmetic.PGL2 F) * σ,
    Subgroup.mem_map.mpr ⟨g, g.property, by simp [MulAut.conj_apply]⟩⟩
  obtain ⟨A, hA, hzero⟩ := hupper u u.property
  have hr := hratio u A hA hzero
  change KPCuspLogShape.meanHeight _ (action F (u : KPCuspArithmetic.PGL2 F) z) = _
  rw [← hA, action_mk]
  exact (KPCuspLogShape.actual_upper_height_shape F hF E hE (ρ u) A hzero hr z).1

theorem parabolic_mapsTo_highCusp
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q)
    (T : ℝ) (g : parabolic F Γ q) :
    Set.MapsTo (action F (g : KPCuspArithmetic.PGL2 F))
      (highCusp F σ T) (highCusp F σ T) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨action F (σ⁻¹ * (g : KPCuspArithmetic.PGL2 F) * σ) z, ?_, ?_⟩
  · change T < KPCuspLogShape.meanHeight _ _
    rw [meanHeight_conjugated_parabolic F hF M hM Γ hΓ hcomm q σ hσ]
    exact hz
  · change σ • ((σ⁻¹ * (g : KPCuspArithmetic.PGL2 F) * σ) • z) =
      (g : KPCuspArithmetic.PGL2 F) • (σ • z)
    simp only [mul_smul, smul_inv_smul]

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

def frameLowerRow (A : Matrix.GeneralLinearGroup (Fin 2) F) : KPCusp.Row F :=
  ⟨(A 1 0, A 1 1), by
    intro h
    have hc : A 1 0 = 0 := congrArg Prod.fst h
    have hd : A 1 1 = 0 := congrArg Prod.snd h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hc, hd]⟩

theorem prod_height_eq_exp_meanHeight
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    (∏ i, KPArch.height (z i)) =
      Real.exp ((KPCuspLogShape.dimension F : ℝ) *
        KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z) := by
  by_cases hd : KPCuspLogShape.dimension F = 0
  · haveI : IsEmpty (Fin (KPCuspLogShape.dimension F)) :=
      ⟨fun i => by have := i.isLt; omega⟩
    simp [KPCuspLogShape.meanHeight, hd]
  · simp only [KPArch.height, ← Real.exp_sum, KPCuspLogShape.meanHeight]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]

theorem normalizedHeight_frame_lower_row
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCusp.normalizedHeight F J (frameLowerRow F A) z =
      (FractionalIdeal.absNorm (KPCusp.content F J (frameLowerRow F A)) : ℝ) /
        (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A :
          Matrix (Fin 2) (Fin 2) ℂ).det‖) *
        Real.exp ((KPCuspLogShape.dimension F : ℝ) *
          KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (glAction F A z)) := by
  rw [← prod_height_eq_exp_meanHeight]
  have hden (i : Fin (KPCuspLogShape.dimension F)) :
      KPCusp.rowDenominator F (frameLowerRow F A) i (z i) =
        KPArch.actionDenominator
          (Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A) (z i) := rfl
  have hdet : (∏ i, ‖(Matrix.GeneralLinearGroup.map
      (KPCusp.complexPlace F i).embedding A : Matrix (Fin 2) (Fin 2) ℂ).det‖) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.map _ A).det_ne_zero
  simp only [glAction, KPArch.productAction, KPArch.action_height,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp only [KPCusp.normalizedHeight, hden]
  field_simp
  rfl

def frameHeightConstant
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) : ℝ :=
  (FractionalIdeal.absNorm (KPCusp.content F J (frameLowerRow F A)) : ℝ) /
    (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A :
      Matrix (Fin 2) (Fin 2) ℂ).det‖)

theorem frameHeightConstant_pos
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) : 0 < frameHeightConstant F J A := by
  have h := KPCusp.normalizedHeight_pos F J hJ (frameLowerRow F A)
    (fun _ => (0, 0))
  rw [normalizedHeight_frame_lower_row F] at h
  change 0 < frameHeightConstant F J A * _ at h
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp h

theorem highCusp_eq_normalized_horoball
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (T : ℝ)
    (hd : 0 < KPCuspLogShape.dimension F) :
    highCusp F (Matrix.ProjGenLinGroup.mk A⁻¹) T =
      KPCusp.horoball F J (frameLowerRow F A)
        (frameHeightConstant F J A * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T)) := by
  have hc := frameHeightConstant_pos F J hJ A
  have hdR : (0 : ℝ) < KPCuspLogShape.dimension F := by exact_mod_cast hd
  have hh (z : KPArch.Space (KPCuspLogShape.dimension F)) :
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (glAction F A z) ↔
      frameHeightConstant F J A * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T) <
        KPCusp.normalizedHeight F J (frameLowerRow F A) z := by
    rw [normalizedHeight_frame_lower_row F]
    change _ ↔ frameHeightConstant F J A * _ < frameHeightConstant F J A * _
    rw [mul_lt_mul_iff_right₀ hc, Real.exp_lt_exp, mul_lt_mul_iff_right₀ hdR]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (hh _).mp
    have he : glAction F A (action F (Matrix.ProjGenLinGroup.mk A⁻¹) w) = w := by
      rw [← action_mk]
      change Matrix.ProjGenLinGroup.mk A • (Matrix.ProjGenLinGroup.mk A⁻¹ • w) = w
      rw [map_inv]
      exact smul_inv_smul _ _
    rw [he]
    exact hw
  · intro hz
    refine ⟨glAction F A z, (hh z).mpr hz, ?_⟩
    rw [← action_mk]
    change Matrix.ProjGenLinGroup.mk A⁻¹ • (Matrix.ProjGenLinGroup.mk A • z) = z
    rw [map_inv]
    exact inv_smul_smul _ _

theorem normalized_horoballs_disjoint_of_threshold_product
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0)
    (r s : KPCusp.Row F) (hflags : KPCusp.flag F r ≠ KPCusp.flag F s)
    (U V : ℝ) (hU : 0 < U) (hV : 0 < V)
    (hUV : (FractionalIdeal.absNorm J : ℝ) ≤ U * V) :
    Disjoint (KPCusp.horoball F J r U) (KPCusp.horoball F J s V) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change U < KPCusp.normalizedHeight F J r z at hz
  change V < KPCusp.normalizedHeight F J s z at hz'
  have h := KPCusp.normalizedHeight_product_le_norm_twist F hF J hJ r s hflags z
  have hp : U * V < KPCusp.normalizedHeight F J r z * KPCusp.normalizedHeight F J s z :=
    mul_lt_mul hz hz'.le hV (KPCusp.normalizedHeight_pos F J hJ r z).le
  exact (not_lt_of_ge (h.trans hUV)) hp

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix

namespace DedekindZetaZeroFree.KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

def rowCusp (r : KPCusp.Row F) : KPCuspArithmetic.Cusp F :=
  Projectivization.mk F ![-r.val.2, r.val.1] (by
    intro h
    have h0 : r.val.2 = 0 := by simpa using congrFun h 0
    have h1 : r.val.1 = 0 := by simpa using congrFun h 1
    exact r.property (Prod.ext h1 h0))

theorem rowCusp_eq_of_flag_eq (r s : KPCusp.Row F)
    (h : KPCusp.flag F r = KPCusp.flag F s) : rowCusp F r = rowCusp F s := by
  have hv : (-r.val.2, r.val.1) ∈ KPCusp.flag F r := by
    change r.val.1 * (-r.val.2) + r.val.2 * r.val.1 = 0
    ring
  rw [h] at hv
  change s.val.1 * (-r.val.2) + s.val.2 * r.val.1 = 0 at hv
  apply (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
  by_cases hc : r.val.1 = 0
  · have hd : r.val.2 ≠ 0 := by
      intro hd
      exact r.property (Prod.ext hc hd)
    have hs : s.val.1 = 0 := by simpa [hc, hd] using hv
    have hd' : s.val.2 ≠ 0 := by
      intro hd'
      exact s.property (Prod.ext hs hd')
    refine ⟨Units.mk0 (r.val.2 / s.val.2) (div_ne_zero hd hd'), ?_⟩
    ext i
    fin_cases i <;> simp [hc, hs, div_mul_cancel₀ _ hd', mul_neg]
  · have hc' : s.val.1 ≠ 0 := by
      intro hs
      have hd' : s.val.2 = 0 := by simpa [hs, hc] using hv
      exact s.property (Prod.ext hs hd')
    refine ⟨Units.mk0 (r.val.1 / s.val.1) (div_ne_zero hc hc'), ?_⟩
    ext i
    fin_cases i
    · change (r.val.1 / s.val.1) * (-s.val.2) = -(r.val.2)
      field_simp
      linear_combination -hv
    · simp [div_mul_cancel₀ _ hc']

theorem flag_eq_of_rowCusp_eq (r s : KPCusp.Row F)
    (h : rowCusp F r = rowCusp F s) : KPCusp.flag F r = KPCusp.flag F s := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  have hc : r.val.1 = (a : F) * s.val.1 := by
    change r.val.1 = a • s.val.1
    exact (congrFun ha 1).symm
  have hd : r.val.2 = (a : F) * s.val.2 := by
    change r.val.2 = a • s.val.2
    have := congrFun ha 0
    simpa using congrArg Neg.neg this.symm
  ext v
  change r.val.1 * v.1 + r.val.2 * v.2 = 0 ↔ s.val.1 * v.1 + s.val.2 * v.2 = 0
  rw [hc, hd, mul_assoc, mul_assoc, ← mul_add]
  exact mul_eq_zero.trans (or_iff_right a.ne_zero)

theorem rowCusp_eq_iff_flag_eq (r s : KPCusp.Row F) :
    rowCusp F r = rowCusp F s ↔ KPCusp.flag F r = KPCusp.flag F s :=
  ⟨flag_eq_of_rowCusp_eq F r s, rowCusp_eq_of_flag_eq F r s⟩

theorem rowCusp_frameLowerRow (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    rowCusp F (frameLowerRow F A) =
      Matrix.ProjGenLinGroup.mk A⁻¹ • KPCuspArithmetic.infinity F := by
  have he : Matrix.ProjGenLinGroup.mk A • rowCusp F (frameLowerRow F A) =
      KPCuspArithmetic.infinity F := by
    rw [rowCusp, Projectivization.PGL.mk_smul_mk, KPCuspArithmetic.infinity]
    apply (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
    refine ⟨Units.mk0 (-(A : Matrix (Fin 2) (Fin 2) F).det) (neg_ne_zero.mpr A.det_ne_zero), ?_⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frameLowerRow, Matrix.det_fin_two] <;>
      ring
  rw [map_inv]
  rw [← he, inv_smul_smul]

theorem exists_frameLowerRow (r : KPCusp.Row F) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) F, frameLowerRow F A = r := by
  by_cases hc : r.val.1 = 0
  · have hd : r.val.2 ≠ 0 := by
      intro hd
      exact r.property (Prod.ext hc hd)
    let A := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; r.val.1, r.val.2]
      (by simpa [Matrix.det_fin_two] using hd)
    exact ⟨A, Subtype.ext (by rfl)⟩
  · let A := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; r.val.1, r.val.2]
      (by simpa [Matrix.det_fin_two] using hc)
    exact ⟨A, Subtype.ext (by rfl)⟩

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspSiegel
variable (F : Type*) [Field F] [NumberField F]

theorem exists_height_cover_of_frame_upper_bound {n : ℕ}
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : Fin n → KPCuspArithmetic.Cusp F)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ∀ a, Matrix.ProjGenLinGroup.mk (A a)⁻¹ • KPCuspArithmetic.infinity F = q a)
    (hcusps : ∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (a : Fin n) (G : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk G ∈ Γ → frameHeightConstant F 1 (A a * G⁻¹) ≤ C) :
    ∃ t₀ : ℝ, ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
      ∃ (γ : Γ) (a : Fin n) (w : KPArch.Space (KPCuspLogShape.dimension F)),
        t₀ ≤ KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) w ∧
        z = action F (γ : KPCuspArithmetic.PGL2 F)
          (action F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) w) := by
  obtain ⟨c, hc, hshort⟩ := kp_cusp_minkowski_normalized_height F hF 1 (by simp)
  have hd : (0 : ℝ) < KPCuspLogShape.dimension F := by
    exact_mod_cast KPCuspLogShape.dimension_pos F hF
  refine ⟨Real.log (c / C) / (KPCuspLogShape.dimension F : ℝ), ?_⟩
  intro z
  obtain ⟨r, hr⟩ := hshort z
  obtain ⟨a, γ, hγ⟩ := hcusps (rowCusp F r)
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (γ : KPCuspArithmetic.PGL2 F)
  change (γ : KPCuspArithmetic.PGL2 F) • q a = rowCusp F r at hγ
  have he : rowCusp F (frameLowerRow F (A a * G⁻¹)) = rowCusp F r := by
    rw [rowCusp_frameLowerRow]
    simpa only [mul_inv_rev, inv_inv, map_mul, mul_smul, hG, hA] using hγ
  have hh := KPCusp.normalizedHeight_eq_of_flag_eq F hF 1 _ _
    (flag_eq_of_rowCusp_eq F _ _ he) z
  have hl : c ≤ frameHeightConstant F 1 (A a * G⁻¹) *
      Real.exp ((KPCuspLogShape.dimension F : ℝ) *
        KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (glAction F (A a * G⁻¹) z)) := by
    rw [← hh, normalizedHeight_frame_lower_row F] at hr
    exact hr
  have hl' : c ≤ C * Real.exp ((KPCuspLogShape.dimension F : ℝ) *
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (glAction F (A a * G⁻¹) z)) :=
    hl.trans (mul_le_mul_of_nonneg_right (hbound a G (by rw [hG]; exact γ.property)) (Real.exp_pos _).le)
  refine ⟨γ, a, glAction F (A a * G⁻¹) z, ?_, ?_⟩
  · apply (div_le_iff₀ hd).mpr
    rw [mul_comm]
    have hle := (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hl')
    have hh' := Real.log_le_log (div_pos hc hC) hle
    rwa [Real.log_exp] at hh'
  · rw [← action_mk]
    change z = (γ : KPCuspArithmetic.PGL2 F) •
      (Matrix.ProjGenLinGroup.mk (A a)⁻¹ • (Matrix.ProjGenLinGroup.mk (A a * G⁻¹) • z))
    simp [map_mul, map_inv, hG, mul_smul]

theorem box_cover_of_height_cover {n : ℕ}
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : Fin n → KPCuspArithmetic.Cusp F)
    (σ : Fin n → KPCuspArithmetic.PGL2 F)
    (P : Fin n → Set (Fin (KPCuspLogShape.dimension F) → ℂ))
    (B : Fin n → Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)))
    (hrep : ∀ (a : Fin n) (z : KPArch.Space (KPCuspLogShape.dimension F)),
      ∃ g : KPCuspArithmetic.conjugatedStabilizer F Γ (q a) (σ a),
        ∃ x ∈ P a, ∃ b ∈ B a,
          action F (g : KPCuspArithmetic.PGL2 F) z =
            fun i => (x i, KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
              (b : Fin (KPCuspLogShape.dimension F) → ℝ) i))
    (t₀ : ℝ)
    (hcover : ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
      ∃ (γ : Γ) (a : Fin n) (w : KPArch.Space (KPCuspLogShape.dimension F)),
        t₀ ≤ KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) w ∧
        z = action F (γ : KPCuspArithmetic.PGL2 F) (action F (σ a) w)) :
    ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
      ∃ (γ : Γ) (a : Fin n) (w : KPArch.Space (KPCuspLogShape.dimension F)),
        w ∈ box F (P a) (B a) (Set.Ici t₀) ∧
        z = action F (γ : KPCuspArithmetic.PGL2 F) (action F (σ a) w) := by
  intro z
  obtain ⟨γ, a, w, hw, hz⟩ := hcover z
  obtain ⟨g, x, hx, b, hb, he⟩ := hrep a w
  obtain ⟨k, hk, hkg⟩ := Subgroup.mem_map.mp g.property
  have hg : (σ a)⁻¹ * k * σ a = (g : KPCuspArithmetic.PGL2 F) := by
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply, inv_inv] using hkg
  let δ : Γ := γ * (⟨k, hk.1⟩ : Γ)⁻¹
  refine ⟨δ, a, action F (g : KPCuspArithmetic.PGL2 F) w, ?_, ?_⟩
  · exact ⟨x, hx, b, hb, KPCuspLogShape.meanHeight _ w, hw, he⟩
  · rw [hz]
    change (γ : KPCuspArithmetic.PGL2 F) • (σ a • w) =
      ((γ : KPCuspArithmetic.PGL2 F) * k⁻¹) • (σ a • ((g : KPCuspArithmetic.PGL2 F) • w))
    rw [← hg]
    simp only [mul_smul, smul_inv_smul, inv_smul_smul]

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspSiegel
variable (F : Type*) [Field F] [NumberField F]

theorem action_image_highCusp (g σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    action F g '' highCusp F σ T = highCusp F (g * σ) T := by
  rw [highCusp, highCusp, Set.image_image]
  congr 1
  funext z
  exact (mul_smul g σ z).symm

theorem uniform_high_cusp_intersection_of_frame_bound {n : ℕ}
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : Fin n → KPCuspArithmetic.Cusp F)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ∀ a, Matrix.ProjGenLinGroup.mk (A a)⁻¹ • KPCuspArithmetic.infinity F = q a)
    (hirr : ∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b)
    (c : ℝ) (hc : 0 < c)
    (hbound : ∀ (a : Fin n) (G : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk G ∈ Γ → c ≤ frameHeightConstant F 1 (A a * G⁻¹))
    (t₀ : ℝ) :
    ∃ T₁ : ℝ, t₀ < T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      ∀ (a b : Fin n) (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F)),
        z ∈ highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T →
        action F (γ : KPCuspArithmetic.PGL2 F) z ∈
          highCusp F (Matrix.ProjGenLinGroup.mk (A b)⁻¹) T →
        a = b ∧ (γ : KPCuspArithmetic.PGL2 F) ∈ parabolic F Γ (q a) := by
  have hd : (0 : ℝ) < KPCuspLogShape.dimension F := by
    exact_mod_cast KPCuspLogShape.dimension_pos F hF
  let R : ℝ := Real.log (1 / c) / (KPCuspLogShape.dimension F : ℝ)
  refine ⟨max (t₀ + 1) R, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro T hT a b γ z hz hγz
  have hRT : R ≤ T := (le_max_right _ _).trans hT
  have hexp : 1 ≤ c * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T) := by
    have hl : Real.log (1 / c) ≤ (KPCuspLogShape.dimension F : ℝ) * T := by
      exact (div_le_iff₀ hd).mp hRT |>.trans_eq (mul_comm _ _)
    have he := Real.exp_le_exp.mpr hl
    rw [Real.exp_log (div_pos zero_lt_one hc)] at he
    calc
      1 = c * (1 / c) := by field_simp
      _ ≤ c * Real.exp _ := mul_le_mul_of_nonneg_left he hc.le
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (γ : KPCuspArithmetic.PGL2 F)
  have hGa : c ≤ frameHeightConstant F 1 (A a * G⁻¹) :=
    hbound a G (by rw [hG]; exact γ.property)
  have hGb : c ≤ frameHeightConstant F 1 (A b) := by
    simpa using hbound b 1 (by simp)
  have hcusp : highCusp F (Matrix.ProjGenLinGroup.mk (A a * G⁻¹)⁻¹) T =
      action F (γ : KPCuspArithmetic.PGL2 F) ''
        highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T := by
    rw [action_image_highCusp]
    congr 1
    simp [map_mul, map_inv, hG]
  have hflag : KPCusp.flag F (frameLowerRow F (A a * G⁻¹)) =
      KPCusp.flag F (frameLowerRow F (A b)) := by
    by_contra hn
    have hdis := normalized_horoballs_disjoint_of_threshold_product F hF 1 (by simp)
      _ _ hn
      (frameHeightConstant F 1 (A a * G⁻¹) * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T))
      (frameHeightConstant F 1 (A b) * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T))
      (mul_pos (frameHeightConstant_pos F 1 (by simp) _) (Real.exp_pos _))
      (mul_pos (frameHeightConstant_pos F 1 (by simp) _) (Real.exp_pos _))
    have hU : 1 ≤ frameHeightConstant F 1 (A a * G⁻¹) * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T) :=
      hexp.trans (mul_le_mul_of_nonneg_right hGa (Real.exp_pos _).le)
    have hV : 1 ≤ frameHeightConstant F 1 (A b) * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T) :=
      hexp.trans (mul_le_mul_of_nonneg_right hGb (Real.exp_pos _).le)
    have hp : (FractionalIdeal.absNorm (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) : ℝ) ≤
        (frameHeightConstant F 1 (A a * G⁻¹) * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T)) *
        (frameHeightConstant F 1 (A b) * Real.exp ((KPCuspLogShape.dimension F : ℝ) * T)) := by
      simpa using mul_le_mul hU hV (by norm_num) (le_trans (by norm_num) hU)
    have hz' : action F (γ : KPCuspArithmetic.PGL2 F) z ∈
        highCusp F (Matrix.ProjGenLinGroup.mk (A a * G⁻¹)⁻¹) T := by
      rw [hcusp]
      exact ⟨z, hz, rfl⟩
    rw [highCusp_eq_normalized_horoball F 1 (by simp) _ T
      (KPCuspLogShape.dimension_pos F hF)] at hz' hγz
    exact Set.disjoint_left.mp (hdis hp) hz' hγz
  have hq : γ • q a = q b := by
    change (γ : KPCuspArithmetic.PGL2 F) • q a = q b
    have he := rowCusp_eq_of_flag_eq F _ _ hflag
    rw [rowCusp_frameLowerRow, rowCusp_frameLowerRow] at he
    simpa only [mul_inv_rev, inv_inv, map_mul, mul_smul, hG, hA] using he
  have hab : a = b := by
    by_contra hn
    exact hirr a b hn γ hq
  refine ⟨hab, γ.property, ?_⟩
  change (γ : KPCuspArithmetic.PGL2 F) • q a = q a
  change (γ : KPCuspArithmetic.PGL2 F) • q a = q b at hq
  simpa only [hab] using hq

theorem pairwise_disjoint_projected_highCusps_of_intersection {n : ℕ}
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (σ : Fin n → KPCuspArithmetic.PGL2 F) (T : ℝ)
    (hident : ∀ (a b : Fin n) (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F)),
      z ∈ highCusp F (σ a) T → action F (γ : KPCuspArithmetic.PGL2 F) z ∈ highCusp F (σ b) T → a = b) :
    Pairwise fun a b : Fin n =>
      Disjoint (projection F Γ '' highCusp F (σ a) T)
        (projection F Γ '' highCusp F (σ b) T) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
  have he : projection F Γ y = projection F Γ x := hyp.trans hxp.symm
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact he))
  exact hab (hident a b γ x hx (by simpa only [show action F (γ : KPCuspArithmetic.PGL2 F) x = y from hγ] using hy))

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspSiegel
variable (F : Type*) [Field F] [NumberField F]

theorem siegel_cover_of_uniform_frame_bounds {n : ℕ}
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : Fin n → KPCuspArithmetic.Cusp F)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ∀ a, Matrix.ProjGenLinGroup.mk (A a)⁻¹ • KPCuspArithmetic.infinity F = q a)
    (hcusps : ∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r)
    (hirr : ∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ (a : Fin n) (G : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk G ∈ Γ → c ≤ frameHeightConstant F 1 (A a * G⁻¹))
    (hupper : ∀ (a : Fin n) (G : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk G ∈ Γ → frameHeightConstant F 1 (A a * G⁻¹) ≤ C) :
    ∃ (t₀ : ℝ)
      (P : Fin n → Set (Fin (KPCuspLogShape.dimension F) → ℂ))
      (B : Fin n → Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F))),
      (∀ a, IsCompact (P a) ∧ (P a).Nonempty ∧ IsCompact (B a) ∧ (B a).Nonempty) ∧
      (∀ z : KPArch.Space (KPCuspLogShape.dimension F),
        ∃ (γ : Γ) (a : Fin n) (w : KPArch.Space (KPCuspLogShape.dimension F)),
          w ∈ box F (P a) (B a) (Set.Ici t₀) ∧
          z = action F (γ : KPCuspArithmetic.PGL2 F)
            (action F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) w)) ∧
      (∀ (a : Fin n) (T : ℝ),
        projection F Γ '' highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T =
          projection F Γ '' (action F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) ''
            box F (P a) (B a) (Set.Ioi T))) ∧
      (∀ T : ℝ, t₀ < T →
        IsCompact (projection F Γ '' (⋃ a : Fin n,
          action F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) ''
            box F (P a) (B a) (Set.Icc t₀ T))) ∧
        IsCompact ((Set.univ : Set (OrbitQuotient F Γ)) \
          (⋃ a : Fin n, projection F Γ '' highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T))) ∧
      ∃ T₁ : ℝ, t₀ < T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
        (Pairwise fun a b : Fin n =>
          Disjoint (projection F Γ '' highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T)
            (projection F Γ '' highCusp F (Matrix.ProjGenLinGroup.mk (A b)⁻¹) T)) ∧
        (∀ (a b : Fin n) (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F)),
          z ∈ highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T →
          action F (γ : KPCuspArithmetic.PGL2 F) z ∈
            highCusp F (Matrix.ProjGenLinGroup.mk (A b)⁻¹) T →
          a = b ∧ (γ : KPCuspArithmetic.PGL2 F) ∈ parabolic F Γ (q a)) ∧
        (∀ (a : Fin n) (g : parabolic F Γ (q a)),
          Set.MapsTo (action F (g : KPCuspArithmetic.PGL2 F))
            (highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T)
            (highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T)) ∧
        (∀ a : Fin n, ∃ e : CuspQuotient F Γ (q a)
            (highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T) → OrbitQuotient F Γ,
          Topology.IsEmbedding e ∧
          (∀ z : highCusp F (Matrix.ProjGenLinGroup.mk (A a)⁻¹) T,
            e (Quotient.mk _ z) = projection F Γ z)) := by
  choose P B hP hPne hB hBne hrep hhigh using fun a =>
    exists_arithmetic_high_box_representatives F hF M hM Γ hΓ hcomm (q a)
      (Matrix.ProjGenLinGroup.mk (A a)⁻¹) (hA a)
  obtain ⟨t₀, hheight⟩ := exists_height_cover_of_frame_upper_bound F hF Γ q A hA hcusps C hC hupper
  have hcover := box_cover_of_height_cover F Γ q (fun a => Matrix.ProjGenLinGroup.mk (A a)⁻¹)
    P B hrep t₀ hheight
  refine ⟨t₀, P, B, fun a => ⟨hP a, hPne a, hB a, hBne a⟩, hcover, hhigh, ?_, ?_⟩
  · intro T _
    exact ⟨isCompact_projected_truncated_boxes F Γ _ P B hP hB t₀ T,
      isCompact_complement_of_cover F (KPCuspLogShape.dimension_pos F hF) Γ _ P B hP hB t₀ T hcover⟩
  · obtain ⟨T₁, ht, hident⟩ := uniform_high_cusp_intersection_of_frame_bound F hF Γ q A hA hirr c hc hlower t₀
    refine ⟨T₁, ht, ?_⟩
    intro T hT
    have hi := hident T hT
    refine ⟨pairwise_disjoint_projected_highCusps_of_intersection F Γ _ T
      (fun a b γ z hz hγz => (hi a b γ z hz hγz).1), hi, ?_, ?_⟩
    · intro a g
      exact parabolic_mapsTo_highCusp F hF M hM Γ hΓ hcomm (q a) _ (hA a) T g
    · intro a
      exact exists_embedding_highCusp F Γ (q a) _ T
        (fun γ z hz hγz => (hi a a γ z hz hγz).2)

end DedekindZetaZeroFree.KPCuspSiegel

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.PGL.SiegelReduction.UniformFrameBounds
section







section

noncomputable section
open scoped Classical Matrix

namespace DedekindZetaZeroFree.KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

 abbrev coordinates : (Fin 2 → F) ≃ₗ[F] F × F :=
  LinearEquiv.finTwoArrow F F

 def coordinateLattice
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M) :
    FullLattice (KPCuspArithmetic.Order F) F :=
  ⟨M.map ((coordinates F).restrictScalars (KPCuspArithmetic.Order F)).toLinearMap,
    { toIsLattice := by
        letI := hM.1
        exact Submodule.IsLattice.of_fg F ((Submodule.FG.of_finite (N := M)).map _)
      span_eq_top := by
        rw [Submodule.map_coe]
        change Submodule.span F ((coordinates F).toLinearMap '' (M : Set _)) = ⊤
        rw [← Submodule.map_span, hM.2]
        apply top_unique
        intro v _
        exact Submodule.mem_map.mpr ⟨(coordinates F).symm v, trivial,
          (coordinates F).apply_symm_apply v⟩ }⟩

private theorem coordinate_orbit
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (q r : RationalLine F)
    (h : lineEquivalent (KPCuspArithmetic.Order F) F (coordinateLattice F M hM).val q r) :
    MulAction.orbitRel (KPCuspArithmetic.projectiveAutomorphisms F M)
      (KPCuspArithmetic.Cusp F)
      (Projectivization.map (coordinates F).symm.toLinearMap (coordinates F).symm.injective q)
      (Projectivization.map (coordinates F).symm.toLinearMap (coordinates F).symm.injective r) := by
  obtain ⟨g, hg, hq⟩ := h
  let f := ((coordinates F).trans g).trans (coordinates F).symm
  let A := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv f)
  have hAv (v : Fin 2 → F) : (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v = f v := by
    have hh := congrArg (fun u : LinearMap.GeneralLinearGroup F (Fin 2 → F) => u.val v)
      (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
        (LinearMap.GeneralLinearGroup.ofLinearEquiv f))
    exact hh
  have hf : Submodule.map (f.restrictScalars (KPCuspArithmetic.Order F)).toLinearMap M = M := by
    change Submodule.map (((coordinates F).symm.restrictScalars _).toLinearMap.comp
      ((g.restrictScalars _).toLinearMap.comp ((coordinates F).restrictScalars _).toLinearMap)) M = M
    rw [Submodule.map_comp, Submodule.map_comp]
    change Submodule.map ((coordinates F).symm.restrictScalars _).toLinearMap
      (Submodule.map (g.restrictScalars _).toLinearMap (coordinateLattice F M hM).val) = M
    change Submodule.map (g.restrictScalars (KPCuspArithmetic.Order F)).toLinearMap
      (M.map ((coordinates F).restrictScalars _).toLinearMap) =
      M.map ((coordinates F).restrictScalars _).toLinearMap at hg
    change Submodule.map ((coordinates F).symm.restrictScalars _).toLinearMap
      (Submodule.map (g.restrictScalars _).toLinearMap
        (M.map ((coordinates F).restrictScalars _).toLinearMap)) = M
    rw [hg]
    ext v
    simp only [Submodule.mem_map_equiv]
    change (coordinates F).symm ((coordinates F) v) ∈ M ↔ v ∈ M
    rw [LinearEquiv.symm_apply_apply]
  have hA : Matrix.ProjGenLinGroup.mk A ∈ KPCuspArithmetic.projectiveAutomorphisms F M := by
    apply (KPCuspArithmetic.mem_projectiveAutomorphisms_iff F M _).mpr
    refine ⟨A, rfl, fun v => ?_⟩
    rw [hAv]
    have hh : f v ∈ Submodule.map (f.restrictScalars _).toLinearMap M ↔ v ∈ M := by
      rw [Submodule.mem_map_equiv]
      change f.symm (f v) ∈ M ↔ v ∈ M
      rw [LinearEquiv.symm_apply_apply]
    rw [hf] at hh
    exact hh.symm
  apply (MulAction.orbitRel (KPCuspArithmetic.projectiveAutomorphisms F M)
    (KPCuspArithmetic.Cusp F)).symm
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨⟨Matrix.ProjGenLinGroup.mk A, hA⟩, ?_⟩
  rw [← hq]
  induction q using Projectivization.ind with
  | h v hv =>
    simp only [Projectivization.map_mk]
    change Matrix.ProjGenLinGroup.mk A •
      Projectivization.mk F ((coordinates F).symm v) _ =
      Projectivization.mk F ((coordinates F).symm (g v)) _
    rw [Projectivization.PGL.mk_smul_mk]
    congr 1
    change (A : Matrix (Fin 2) (Fin 2) F) *ᵥ (coordinates F).symm v = _
    rw [hAv]
    simp [f]

theorem finite_integral_cusp_orbits
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M) :
    Finite (Quotient (MulAction.orbitRel (KPCuspArithmetic.projectiveAutomorphisms F M)
      (KPCuspArithmetic.Cusp F))) := by
  let L := coordinateLattice F M hM
  letI := kp_cusp_numberField_finite_lineOrbits F L
  let p : Quotient (lineSetoid (KPCuspArithmetic.Order F) F L.val) →
      Quotient (MulAction.orbitRel (KPCuspArithmetic.projectiveAutomorphisms F M)
        (KPCuspArithmetic.Cusp F)) :=
    Quotient.map (Projectivization.map (coordinates F).symm.toLinearMap
      (coordinates F).symm.injective) (coordinate_orbit F M hM)
  apply Finite.of_surjective p
  intro z
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective z
  refine ⟨Quotient.mk _ (Projectivization.map (coordinates F).toLinearMap
    (coordinates F).injective q), ?_⟩
  induction q using Projectivization.ind with
  | h v hv =>
    change Quotient.mk _ (Projectivization.map (coordinates F).symm.toLinearMap
      (coordinates F).symm.injective (Projectivization.map (coordinates F).toLinearMap
        (coordinates F).injective (Projectivization.mk F v hv))) = _
    rw [Projectivization.map_mk, Projectivization.map_mk]
    congr 2
    exact (coordinates F).symm_apply_apply v

theorem finite_arithmetic_cusp_orbits
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M)) :
    Finite (Quotient (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F))) := by
  let G := KPCuspArithmetic.projectiveAutomorphisms F M
  have hle : Γ ≤ G := fun g hg =>
    (KPCuspArithmetic.preservesUpToHomothety_iff_mem_projectiveAutomorphisms F M g).mp (hΓ g hg)
  let H := Γ.subgroupOf G
  letI : H.FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hcomm.1
  letI := finite_integral_cusp_orbits F M hM
  letI : Finite (Quotient (MulAction.orbitRel H (KPCuspArithmetic.Cusp F))) := inferInstance
  let p : Quotient (MulAction.orbitRel H (KPCuspArithmetic.Cusp F)) →
      Quotient (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)) :=
    Quotient.map id (by
      intro x y h
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      apply MulAction.orbitRel_apply.mpr
      exact MulAction.mem_orbit_iff.mpr ⟨⟨g.val.val, g.property⟩, hg⟩)
  apply Finite.of_surjective p
  intro z
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective z
  exact ⟨Quotient.mk _ q, rfl⟩

theorem exists_cusp_frame (q : KPCuspArithmetic.Cusp F) :
    ∃ σ : KPCuspArithmetic.PGL2 F, σ • KPCuspArithmetic.infinity F = q := by
  let v := q.rep
  have hv : v ≠ 0 := q.rep_nonzero
  have hcol (A : Matrix.GeneralLinearGroup (Fin 2) F)
      (hc : A 0 0 = v 0 ∧ A 1 0 = v 1) :
      Matrix.ProjGenLinGroup.mk A • KPCuspArithmetic.infinity F = q := by
    rw [KPCuspArithmetic.infinity, Projectivization.PGL.mk_smul_mk,
      ← Projectivization.mk_rep q]
    congr 1
    change (A : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0] = v
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    let A := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![v 0, 1; v 1, 0] (by simpa [Matrix.det_fin_two] using h1)
    exact ⟨Matrix.ProjGenLinGroup.mk A, hcol A ⟨rfl, rfl⟩⟩
  · let A := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![v 0, 0; v 1, 1] (by simpa [Matrix.det_fin_two] using h0)
    exact ⟨Matrix.ProjGenLinGroup.mk A, hcol A ⟨rfl, rfl⟩⟩

theorem exists_finite_cusp_frames
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M)) :
    ∃ (n : ℕ) (q : Fin n → KPCuspArithmetic.Cusp F)
      (σ : Fin n → KPCuspArithmetic.PGL2 F),
      0 < n ∧
      (∀ a, σ a • KPCuspArithmetic.infinity F = q a) ∧
      (∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r) ∧
      (∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b) := by
  let Q := Quotient (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F))
  letI : Finite Q := finite_arithmetic_cusp_orbits F M hM Γ hΓ hcomm
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Nonempty Q := ⟨Quotient.mk _ (KPCuspArithmetic.infinity F)⟩
  let e := Fintype.equivFin Q
  let q : Fin (Fintype.card Q) → KPCuspArithmetic.Cusp F := fun a => (e.symm a).out
  choose σ hσ using fun a => exists_cusp_frame F (q a)
  refine ⟨Fintype.card Q, q, σ, Fintype.card_pos, hσ, ?_, ?_⟩
  · intro r
    let a := e (Quotient.mk _ r)
    have he : Quotient.mk (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)) (q a) =
        Quotient.mk _ r := by
      change Quotient.mk _ (e.symm (e (Quotient.mk _ r))).out = Quotient.mk _ r
      rw [Equiv.symm_apply_apply, Quotient.out_eq]
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact he.symm))
    exact ⟨a, γ, hγ⟩
  · intro a b hab γ hγ
    apply hab
    have he : Quotient.mk (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)) (q a) =
        Quotient.mk _ (q b) := by
      apply Quotient.sound
      apply (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)).symm
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨γ, hγ⟩)
    have hout (a) : Quotient.mk (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)) (q a) =
        e.symm a := Quotient.out_eq _
    rw [hout, hout] at he
    exact e.symm.injective he

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors
namespace DedekindZetaZeroFree.KPCuspSiegel
variable (F : Type*) [Field F] [NumberField F]

theorem integral_lattice_determinant_unit
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ∀ v, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M) :
    ∃ u : (NumberField.RingOfIntegers F)ˣ,
      algebraMap (NumberField.RingOfIntegers F) F (u : NumberField.RingOfIntegers F) =
        (A : Matrix (Fin 2) (Fin 2) F).det := by
  let e := LinearEquiv.finTwoArrow F F
  let L : FullLattice (NumberField.RingOfIntegers F) F :=
    ⟨M.map (e.restrictScalars _).toLinearMap,
      { toIsLattice := by
          letI := hM.1
          exact Submodule.IsLattice.of_fg F ((Submodule.FG.of_finite (N := M)).map _)
        span_eq_top := by
          rw [Submodule.map_coe]
          change Submodule.span F (e.toLinearMap '' (M : Set _)) = ⊤
          rw [← Submodule.map_span, hM.2]
          apply top_unique
          intro v _
          exact Submodule.mem_map.mpr ⟨e.symm v, trivial, e.apply_symm_apply v⟩ }⟩
  let f := (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
  let g := (e.symm.trans f).trans e
  have hmap : Submodule.map (g.restrictScalars _).toLinearMap L.val = L.val := by
    ext x
    simp only [Submodule.mem_map_equiv]
    change g.symm x ∈ Submodule.map (e.restrictScalars _).toLinearMap M ↔
      x ∈ Submodule.map (e.restrictScalars _).toLinearMap M
    simp only [Submodule.mem_map_equiv]
    change e.symm (g.symm x) ∈ M ↔ e.symm x ∈ M
    simp only [g, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    have hh := hA (f.symm (e.symm x))
    change f.symm (e.symm x) ∈ M ↔ f (f.symm (e.symm x)) ∈ M at hh
    simpa using hh
  have hd : LinearMap.det g.toLinearMap = (A : Matrix (Fin 2) (Fin 2) F).det := by
    change LinearMap.det (e.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.symm.toLinearMap) = _
    rw [LinearMap.det_conj]
    change LinearMap.det (Matrix.toLin' (A : Matrix (Fin 2) (Fin 2) F)) = _
    simp
  let N := determinantSubmodule (NumberField.RingOfIntegers F) F L.val
  have hs : Submodule.map (LinearMap.mulLeft (NumberField.RingOfIntegers F)
      (A : Matrix (Fin 2) (Fin 2) F).det) N = N := by
    rw [← hd, ← kp_cusp_determinantSubmodule_map]
    change determinantSubmodule (NumberField.RingOfIntegers F) F
      (Submodule.map (g.restrictScalars _).toLinearMap L.val) = N
    rw [hmap]
  have hg : ∀ x ∈ N, (A : Matrix (Fin 2) (Fin 2) F).det * x ∈ N := by
    intro x hx
    rw [← hs]
    exact Submodule.mem_map_of_mem hx
  have hi : ∀ x ∈ N, ((Matrix.GeneralLinearGroup.det A)⁻¹ : Fˣ).val * x ∈ N := by
    intro x hx
    rw [← hs] at hx
    obtain ⟨y, hy, he⟩ := hx
    change (A : Matrix (Fin 2) (Fin 2) F).det * y = x at he
    rw [← he, ← mul_assoc]
    change ((Matrix.GeneralLinearGroup.det A)⁻¹ : Fˣ).val *
      (Matrix.GeneralLinearGroup.det A : Fˣ).val * y ∈ N
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    exact hy
  have hu := KPCuspParabolicLattices.scalar_integral_unit F
    (Matrix.GeneralLinearGroup.det A) N N
    (kp_cusp_determinantSubmodule_ne_bot _ _ L)
    (kp_cusp_determinantSubmodule_ne_bot _ _ L)
    (kp_cusp_determinantSubmodule_fg _ _ L)
    (kp_cusp_determinantSubmodule_fg _ _ L) hg hi
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, congrArg Units.val hu⟩

theorem fractional_absNorm_antitone
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJ : J ≠ 0) (h : I ≤ J) :
    FractionalIdeal.absNorm J ≤ FractionalIdeal.absNorm I := by
  have hmul : I * J⁻¹ ≤ 1 := by
    calc I * J⁻¹ ≤ J * J⁻¹ := mul_le_mul_of_nonneg_right h zero_le
         _ = 1 := by rw [mul_inv_cancel₀ hJ]
  obtain ⟨K, hK⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hmul
  have hK0 : K ≠ ⊥ := by
    intro hzero
    have hz : I * J⁻¹ = 0 := by rw [← hK, hzero, FractionalIdeal.coeIdeal_bot]
    exact (mul_ne_zero hI (inv_ne_zero hJ)) hz
  have hnorm : (1 : ℚ) ≤ FractionalIdeal.absNorm (I * J⁻¹) := by
    rw [← hK, FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hK0)
  have hp : 0 < FractionalIdeal.absNorm J :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg J)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hJ))
  rw [map_mul, map_inv₀, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul] at hnorm
  exact hnorm

theorem integral_lattice_entry_denominator
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M) :
    ∃ c : F, c ≠ 0 ∧ ∀ A : Matrix.GeneralLinearGroup (Fin 2) F,
      (∀ v, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M) →
      ∀ i j, c * A i j ∈ (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) := by
  letI : Submodule.IsLattice F M := Submodule.IsLattice.of_fg F (Module.Finite.iff_fg.mp hM.1)
  letI : Submodule.IsFullLattice F M := ⟨hM.2⟩
  have hd (i : Fin 2) : ∃ c : (NumberField.RingOfIntegers F)⁰,
      ∀ v ∈ M, algebraMap (NumberField.RingOfIntegers F) F c * v i ∈
        (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) := by
    let p : (Fin 2 → F) →ₗ[NumberField.RingOfIntegers F] F := LinearMap.proj i
    obtain ⟨c, hc⟩ := FractionalIdeal.isFractional_of_fg
      (S := (NumberField.RingOfIntegers F)⁰) ((Module.Finite.iff_fg.mp hM.1).map p)
    refine ⟨⟨c, hc.1⟩, fun v hv => ?_⟩
    have hh := hc.2 (p v) (Submodule.mem_map_of_mem hv)
    exact (FractionalIdeal.mem_one_iff _).mpr hh
  choose c hc using hd
  have hr (j : Fin 2) : ∃ r : NumberField.RingOfIntegers F, r ≠ 0 ∧
      algebraMap (NumberField.RingOfIntegers F) F r • Pi.single j (1 : F) ∈ M :=
    kp_cusp_full_lattice_clear_denominators _ F _ M (Pi.single j 1)
  choose r hr hrv using hr
  let d : NumberField.RingOfIntegers F := c 0 * c 1 * (r 0 * r 1)
  have hd0 : d ≠ 0 := mul_ne_zero
    (mul_ne_zero (nonZeroDivisors.ne_zero (c 0).property)
      (nonZeroDivisors.ne_zero (c 1).property)) (mul_ne_zero (hr 0) (hr 1))
  refine ⟨algebraMap (NumberField.RingOfIntegers F) F d,
    (map_ne_zero_iff _ (IsFractionRing.injective _ F)).mpr hd0, ?_⟩
  intro A hA i j
  have hh := hc i ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ
    (algebraMap (NumberField.RingOfIntegers F) F (r j) • Pi.single j 1))
    ((hA _).mp (hrv j))
  rw [Matrix.mulVec_smul, Matrix.mulVec_single_one] at hh
  change algebraMap (NumberField.RingOfIntegers F) F (c i) *
    (algebraMap (NumberField.RingOfIntegers F) F (r j) * A i j) ∈ _ at hh
  have hscale (a : NumberField.RingOfIntegers F) :
      algebraMap (NumberField.RingOfIntegers F) F a *
        (algebraMap (NumberField.RingOfIntegers F) F (c i) *
          (algebraMap (NumberField.RingOfIntegers F) F (r j) * A i j)) ∈
        (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) := by
    simpa only [one_mul] using FractionalIdeal.mul_mem_mul
      (FractionalIdeal.coe_mem_one (S := (NumberField.RingOfIntegers F)⁰) a) hh
  fin_cases i <;> fin_cases j
  · convert hscale ((c 1 : NumberField.RingOfIntegers F) * r 1) using 1 <;> simp [d, map_mul] <;> ring
  · convert hscale ((c 1 : NumberField.RingOfIntegers F) * r 0) using 1 <;> simp [d, map_mul] <;> ring
  · convert hscale ((c 0 : NumberField.RingOfIntegers F) * r 1) using 1 <;> simp [d, map_mul] <;> ring
  · convert hscale ((c 0 : NumberField.RingOfIntegers F) * r 0) using 1 <;> simp [d, map_mul] <;> ring

theorem lower_row_content_mul_le
    (A G : Matrix.GeneralLinearGroup (Fin 2) F) (c : F)
    (hc : ∀ i j, c * G i j ∈
      (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) :
    FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ c *
      KPCusp.content F 1 (frameLowerRow F (A * G)) ≤
        KPCusp.content F 1 (frameLowerRow F A) := by
  have hentry (k j : Fin 2) : A 1 k * (c * G k j) ∈
      KPCusp.content F 1 (frameLowerRow F A) := by
    obtain ⟨u, hu⟩ := (FractionalIdeal.mem_one_iff _).mp (hc k j)
    rw [← hu, mul_comm]
    change u • A 1 k ∈ _
    apply Submodule.smul_mem
    fin_cases k
    · apply (show FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ (A 1 0) ≤
          KPCusp.content F 1 (frameLowerRow F A) from le_add_of_nonneg_right zero_le)
      exact FractionalIdeal.mem_spanSingleton_self _ _
    · apply (show FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ (A 1 1) ≤
          KPCusp.content F 1 (frameLowerRow F A) from by
            simp only [KPCusp.content, frameLowerRow, mul_one]
            exact le_add_of_nonneg_left zero_le)
      exact FractionalIdeal.mem_spanSingleton_self _ _
  have hcol (j : Fin 2) : c * (A * G) 1 j ∈
      KPCusp.content F 1 (frameLowerRow F A) := by
    have hh := Submodule.add_mem (KPCusp.content F 1 (frameLowerRow F A)).val
      (hentry 0 j) (hentry 1 j)
    change A 1 0 * (c * G 0 j) + A 1 1 * (c * G 1 j) ∈
      KPCusp.content F 1 (frameLowerRow F A) at hh
    convert hh using 1
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  change FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ c *
    (FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ ((A * G) 1 0) +
      FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ ((A * G) 1 1) * 1) ≤ _
  rw [mul_one, mul_add, FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton, ← FractionalIdeal.sup_eq_add]
  exact sup_le
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr (hcol 0))
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr (hcol 1))

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors
namespace DedekindZetaZeroFree.KPCuspSiegel
variable (F : Type*) [Field F] [NumberField F]

theorem frameHeightConstant_eq_of_mk_eq
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    frameHeightConstant F 1 A = frameHeightConstant F 1 B := by
  have hr : rowCusp F (frameLowerRow F A) = rowCusp F (frameLowerRow F B) := by
    rw [rowCusp_frameLowerRow, rowCusp_frameLowerRow, map_inv, map_inv, h]
  have hh := KPCusp.normalizedHeight_eq_of_flag_eq F hF 1
    (frameLowerRow F A) (frameLowerRow F B)
    (flag_eq_of_rowCusp_eq F _ _ hr) (fun _ => (0, 0))
  rw [normalizedHeight_frame_lower_row, normalizedHeight_frame_lower_row] at hh
  change frameHeightConstant F 1 A * _ = frameHeightConstant F 1 B * _ at hh
  have ha : glAction F A (fun _ => (0, 0)) = glAction F B (fun _ => (0, 0)) := by
    rw [← action_mk, ← action_mk, h]
  rw [ha] at hh
  exact mul_right_cancel₀ (ne_of_gt (Real.exp_pos _)) hh

theorem complex_det_norm_product_sq
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A :
      Matrix (Fin 2) (Fin 2) ℂ).det‖) ^ 2 =
        (|Algebra.norm ℚ (A : Matrix (Fin 2) (Fin 2) F).det| : ℝ) := by
  letI : NumberField.IsTotallyComplex F := NumberField.nrRealPlaces_eq_zero_iff.mp hF
  rw [← Rat.cast_abs, ← NumberField.InfinitePlace.prod_eq_abs_norm, ← Finset.prod_pow]
  simp only [NumberField.IsTotallyComplex.mult_eq]
  let e : Fin (NumberField.InfinitePlace.nrComplexPlaces F) ≃ NumberField.InfinitePlace F :=
    (Fintype.equivFin {w : NumberField.InfinitePlace F // w.IsComplex}).symm.trans
      (Equiv.subtypeUnivEquiv fun w => NumberField.IsTotallyComplex.isComplex w)
  apply Fintype.prod_equiv e
  intro i
  change ‖((KPCusp.complexPlace F i).embedding.mapMatrix (A : Matrix (Fin 2) (Fin 2) F)).det‖ ^ 2 = _
  rw [← RingHom.map_det]
  simp [e, KPCusp.complexPlace, NumberField.InfinitePlace.norm_embedding_eq]

theorem integral_lattice_complex_det_norm_product
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ∀ v, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M) :
    (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A :
      Matrix (Fin 2) (Fin 2) ℂ).det‖) = 1 := by
  obtain ⟨u, hu⟩ := integral_lattice_determinant_unit F M hM A hA
  have hs : FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰
      (A : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    rw [← hu]
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  have hn : |Algebra.norm ℚ (A : Matrix (Fin 2) (Fin 2) F).det| = 1 := by
    rw [← FractionalIdeal.absNorm_span_singleton (R := NumberField.RingOfIntegers F), hs, map_one]
  have hp := complex_det_norm_product_sq F hF A
  rw [← Rat.cast_abs, hn, Rat.cast_one] at hp
  have hnonneg : 0 ≤ (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A :
      Matrix (Fin 2) (Fin 2) ℂ).det‖) := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  nlinarith

theorem integral_lattice_det_norm_mul
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (A G : Matrix.GeneralLinearGroup (Fin 2) F)
    (hG : ∀ v, v ∈ M ↔ (G : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M) :
    (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding (A * G) :
      Matrix (Fin 2) (Fin 2) ℂ).det‖) =
    (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A :
      Matrix (Fin 2) (Fin 2) ℂ).det‖) := by
  simp only [map_mul, Units.val_mul, Matrix.det_mul, norm_mul, Finset.prod_mul_distrib]
  rw [integral_lattice_complex_det_norm_product F hF M hM G hG, mul_one]

theorem integral_lattice_content_norm_bounds
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M) :
    ∃ k : ℝ, 0 < k ∧ ∀ A G : Matrix.GeneralLinearGroup (Fin 2) F,
      (∀ v, v ∈ M ↔ (G : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M) →
      (FractionalIdeal.absNorm (KPCusp.content F 1 (frameLowerRow F A)) : ℝ) / k ≤
        (FractionalIdeal.absNorm (KPCusp.content F 1 (frameLowerRow F (A * G))) : ℝ) ∧
      (FractionalIdeal.absNorm (KPCusp.content F 1 (frameLowerRow F (A * G))) : ℝ) ≤
        k * (FractionalIdeal.absNorm (KPCusp.content F 1 (frameLowerRow F A)) : ℝ) := by
  obtain ⟨c, hc, hden⟩ := integral_lattice_entry_denominator F M hM
  let S := FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ c
  have hS : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc
  have hk : 0 < (FractionalIdeal.absNorm S : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg S)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hS))
  have hn (A : Matrix.GeneralLinearGroup (Fin 2) F) :
      KPCusp.content F 1 (frameLowerRow F A) ≠ 0 := by
    have hp := frameHeightConstant_pos F 1 one_ne_zero A
    intro hz
    simp [frameHeightConstant, hz] at hp
  refine ⟨FractionalIdeal.absNorm S, hk, ?_⟩
  intro A G hG
  have hiG : ∀ v, v ∈ M ↔ (↑(G⁻¹) : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M := by
    intro v
    have hh := hG ((↑(G⁻¹) : Matrix (Fin 2) (Fin 2) F) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at hh
    exact hh.symm
  have hl := fractional_absNorm_antitone F _ _ (mul_ne_zero hS (hn (A * G))) (hn A)
    (lower_row_content_mul_le F A G c (hden G hG))
  have hu := fractional_absNorm_antitone F _ _ (mul_ne_zero hS (hn A)) (hn (A * G))
    (by simpa only [mul_inv_cancel_right] using
      lower_row_content_mul_le F (A * G) G⁻¹ c (hden G⁻¹ hiG))
  rw [map_mul] at hl hu
  constructor
  · rw [div_le_iff₀ hk, mul_comm]
    exact_mod_cast hl
  · exact_mod_cast hu

theorem exists_projective_frame_bounds
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ G : Matrix.GeneralLinearGroup (Fin 2) F,
      Matrix.ProjGenLinGroup.mk G ∈ KPCuspArithmetic.projectiveAutomorphisms F M →
      c ≤ frameHeightConstant F 1 (A * G⁻¹) ∧ frameHeightConstant F 1 (A * G⁻¹) ≤ C := by
  obtain ⟨k, hk, hb⟩ := integral_lattice_content_norm_bounds F M hM
  have hA := frameHeightConstant_pos F 1 one_ne_zero A
  refine ⟨frameHeightConstant F 1 A / k, k * frameHeightConstant F 1 A,
    div_pos hA hk, mul_pos hk hA, ?_⟩
  intro G hG
  obtain ⟨H, hH, hh⟩ := (KPCuspArithmetic.mem_projectiveAutomorphisms_iff F M _).mp
    (Subgroup.inv_mem _ hG)
  have he : frameHeightConstant F 1 (A * G⁻¹) = frameHeightConstant F 1 (A * H) := by
    apply frameHeightConstant_eq_of_mk_eq F hF
    rw [map_mul, map_mul, hH]
    rfl
  rw [he]
  obtain ⟨hl, hu⟩ := hb A H hh
  have hd : 0 < (∏ i, ‖(Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A :
      Matrix (Fin 2) (Fin 2) ℂ).det‖) := by
    exact Finset.prod_pos fun i _ => norm_pos_iff.mpr (Matrix.GeneralLinearGroup.map _ A).det_ne_zero
  unfold frameHeightConstant
  rw [integral_lattice_det_norm_mul F hF M hM A H hh]
  constructor
  · rw [div_div, mul_comm _ k, ← div_div]
    exact div_le_div_of_nonneg_right hl (le_of_lt hd)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu (le_of_lt hd)

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors
namespace DedekindZetaZeroFree.KPCuspSiegel
variable (F : Type*) [Field F] [NumberField F]

theorem exists_uniform_arithmetic_frame_bounds {n : ℕ} (hn : 0 < n)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin 2) F) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (a : Fin n) (G : Matrix.GeneralLinearGroup (Fin 2) F),
        Matrix.ProjGenLinGroup.mk G ∈ Γ → c ≤ frameHeightConstant F 1 (A a * G⁻¹)) ∧
      (∀ (a : Fin n) (G : Matrix.GeneralLinearGroup (Fin 2) F),
        Matrix.ProjGenLinGroup.mk G ∈ Γ → frameHeightConstant F 1 (A a * G⁻¹) ≤ C) := by
  choose c C hc hC hb using fun a => exists_projective_frame_bounds F hF M hM (A a)
  have hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let c₀ := Finset.univ.inf' hu c
  let C₀ := Finset.univ.sup' hu C
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hu).mpr (fun a _ => hc a)
  have hC₀ : 0 < C₀ := (hC ⟨0, hn⟩).trans_le (Finset.le_sup' C (Finset.mem_univ _))
  have hle := KPCuspArithmetic.subgroup_le_projectiveAutomorphisms F M Γ hΓ
  refine ⟨c₀, C₀, hc₀, hC₀, ?_, ?_⟩
  · intro a G hG
    exact (Finset.inf'_le c (Finset.mem_univ a)).trans (hb a G (hle hG)).1
  · intro a G hG
    exact (hb a G (hle hG)).2.trans (Finset.le_sup' C (Finset.mem_univ a))

end DedekindZetaZeroFree.KPCuspSiegel

end

end

section

noncomputable section
open scoped Classical Matrix nonZeroDivisors
namespace DedekindZetaZeroFree

theorem kp_cusp_siegel_cover_and_truncation_proved
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M)) :
    ∃ (n : ℕ) (q : Fin n → KPCuspArithmetic.Cusp F)
      (σ : Fin n → KPCuspArithmetic.PGL2 F) (t₀ : ℝ)
      (P : Fin n → Set (Fin (KPCuspLogShape.dimension F) → ℂ))
      (B : Fin n → Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F))),
      0 < n ∧
      (∀ a, σ a • KPCuspArithmetic.infinity F = q a) ∧
      (∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r) ∧
      (∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b) ∧
      (∀ a, IsCompact (P a) ∧ (P a).Nonempty ∧ IsCompact (B a) ∧ (B a).Nonempty) ∧
      (∀ z : KPArch.Space (KPCuspLogShape.dimension F),
        ∃ (γ : Γ) (a : Fin n) (w : KPArch.Space (KPCuspLogShape.dimension F)),
          w ∈ KPCuspSiegel.box F (P a) (B a) (Set.Ici t₀) ∧
          z = KPCuspSiegel.action F (γ : KPCuspArithmetic.PGL2 F)
            (KPCuspSiegel.action F (σ a) w)) ∧
      (∀ (a : Fin n) (T : ℝ),
        KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T =
          KPCuspSiegel.projection F Γ ''
            (KPCuspSiegel.action F (σ a) ''
              KPCuspSiegel.box F (P a) (B a) (Set.Ioi T))) ∧
      (∀ T : ℝ, t₀ < T →
        IsCompact (KPCuspSiegel.projection F Γ ''
          (⋃ a : Fin n, KPCuspSiegel.action F (σ a) ''
            KPCuspSiegel.box F (P a) (B a) (Set.Icc t₀ T))) ∧
        IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F Γ)) \
          (⋃ a : Fin n, KPCuspSiegel.projection F Γ ''
            KPCuspSiegel.highCusp F (σ a) T))) ∧
      ∃ T₁ : ℝ, t₀ < T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
        (Pairwise fun a b : Fin n =>
          Disjoint (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T)
            (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ b) T)) ∧
        (∀ (a b : Fin n) (γ : Γ)
          (z : KPArch.Space (KPCuspLogShape.dimension F)),
          z ∈ KPCuspSiegel.highCusp F (σ a) T →
          KPCuspSiegel.action F (γ : KPCuspArithmetic.PGL2 F) z ∈
            KPCuspSiegel.highCusp F (σ b) T →
          a = b ∧ (γ : KPCuspArithmetic.PGL2 F) ∈ KPCuspSiegel.parabolic F Γ (q a)) ∧
        (∀ (a : Fin n) (g : KPCuspSiegel.parabolic F Γ (q a)),
          Set.MapsTo (KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F))
            (KPCuspSiegel.highCusp F (σ a) T) (KPCuspSiegel.highCusp F (σ a) T)) ∧
        (∀ a : Fin n,
          ∃ e : KPCuspSiegel.CuspQuotient F Γ (q a) (KPCuspSiegel.highCusp F (σ a) T) →
            KPCuspSiegel.OrbitQuotient F Γ,
            Topology.IsEmbedding e ∧
            (∀ z : KPCuspSiegel.highCusp F (σ a) T,
              e (Quotient.mk _ z) = KPCuspSiegel.projection F Γ z)) := by
  obtain ⟨n, q, σ, hn, hσ, hcusps, hirr⟩ :=
    KPCuspSiegel.exists_finite_cusp_frames F M hM Γ hΓ hcomm
  choose A hA using fun a => Matrix.ProjGenLinGroup.mk_surjective (σ a)⁻¹
  have hframe (a : Fin n) :
      Matrix.ProjGenLinGroup.mk (A a)⁻¹ • KPCuspArithmetic.infinity F = q a := by
    rw [map_inv, hA, inv_inv]
    exact hσ a
  obtain ⟨c, C, hc, hC, hlo, hhi⟩ :=
    KPCuspSiegel.exists_uniform_arithmetic_frame_bounds F hn hF M hM Γ hΓ A
  obtain ⟨t₀, P, B, hPB, hcover, hhigh, hcompact, hends⟩ :=
    KPCuspSiegel.siegel_cover_of_uniform_frame_bounds F hF M hM Γ hΓ hcomm
      q A hframe hcusps hirr c C hc hC hlo hhi
  exact ⟨n, q, (fun a => Matrix.ProjGenLinGroup.mk (A a)⁻¹), t₀, P, B,
    hn, hframe, hcusps, hirr, hPB, hcover, hhigh, hcompact, hends⟩

end DedekindZetaZeroFree

end

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.EmbeddedEndVolume
section






noncomputable section
open scoped Classical NumberField Pointwise
open MeasureTheory

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

theorem fd_ae_unique {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    (s : Set X) (hs : IsFundamentalDomain G s μ) :
    ∀ᵐ x ∂μ, ∃! g : G, g • x ∈ s := by
  have hd : ∀ᵐ x ∂μ, ∀ a b : G, a ≠ b → ¬ (a • x ∈ s ∧ b • x ∈ s) := by
    apply (ae_all_iff).2
    intro a
    apply (ae_all_iff).2
    intro b
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall (by simp [hab])
    · have h := hs.aedisjoint (i := a⁻¹) (j := b⁻¹) (by simpa only [ne_eq, inv_inj] using hab)
      have he : μ ((a⁻¹ • s) ∩ (b⁻¹ • s)) = 0 := h
      have hz : ∀ᵐ x ∂μ, x ∉ ((a⁻¹ • s) ∩ (b⁻¹ • s)) := by
        exact ae_iff.mpr (by simpa using he)
      filter_upwards [hz] with x hx
      intro _
      simpa only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv,
        Set.mem_setOf_eq] using hx
  filter_upwards [hs.ae_covers, hd] with x hx hd
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ha, ?_⟩
  intro b hb
  by_contra hba
  exact hd b a hba ⟨hb, ha⟩

theorem fd_ae_free {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    (s : Set X) (hs : IsFundamentalDomain G s μ) :
    ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1 := by
  filter_upwards [fd_ae_unique μ s hs] with x hx
  intro g hg
  obtain ⟨a, ha, hu⟩ := hx
  have h := hu (a * g) (by simpa only [mul_smul, hg] using ha)
  exact mul_left_cancel (h.trans (mul_one a).symm)

theorem glue_partial_fd {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    (A B E : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hE : MeasurableSet E) (hBE : B ⊆ E)
    (hinv : ∀ g : G, (fun x => g • x) ⁻¹' E = E)
    (hFD : IsFundamentalDomain G A μ)
    (hlocal : IsFundamentalDomain G B (μ.restrict E)) :
    IsFundamentalDomain G (B ∪ (A \ E)) μ := by
  have hmem (g : G) (x : X) : g • x ∈ E ↔ x ∈ E := by
    change x ∈ (fun x => g • x) ⁻¹' E ↔ x ∈ E
    rw [hinv]
  refine IsFundamentalDomain.mk'' (hB.union (hA.diff hE)).nullMeasurableSet ?_ ?_
    (fun g => (measurePreserving_smul g μ).quasiMeasurePreserving)
  · have hc : ∀ᵐ x ∂μ, x ∈ E → ∃ g : G, g • x ∈ B := by
      exact (ae_restrict_iff' hE).mp hlocal.ae_covers
    filter_upwards [hFD.ae_covers, hc] with x hx hc
    by_cases hxE : x ∈ E
    · obtain ⟨g, hg⟩ := hc hxE
      exact ⟨g, Or.inl hg⟩
    · obtain ⟨g, hg⟩ := hx
      exact ⟨g, Or.inr ⟨hg, (hmem g x).not.mpr hxE⟩⟩
  · intro g hg
    have hl := hlocal.aedisjoint (i := g) (j := 1) hg
    have hlzero : (μ.restrict E) ((g • B) ∩ B) = 0 := by
      change (μ.restrict E) ((g • B) ∩ (1 • B)) = 0 at hl
      simpa only [one_smul] using hl
    have hlzero' : μ ((g • B) ∩ B) = 0 := by
      rw [Measure.restrict_apply ((hB.const_smul g).inter hB)] at hlzero
      rwa [Set.inter_eq_left.mpr (Set.inter_subset_right.trans hBE)] at hlzero
    have hazero : μ ((g • A) ∩ A) = 0 := by
      have h := hFD.aedisjoint (i := g) (j := 1) hg
      change μ ((g • A) ∩ (1 • A)) = 0 at h
      simpa only [one_smul] using h
    apply measure_mono_null (t := ((g • B) ∩ B) ∪ ((g • A) ∩ A)) ?_
      (measure_union_null hlzero' hazero)
    rintro x ⟨hxg, hxs⟩
    obtain ⟨y, hy, rfl⟩ := hxg
    rcases hy with hy | hy <;> rcases hxs with hx | hx
    · exact Or.inl ⟨Set.smul_mem_smul_set hy, hx⟩
    · exact False.elim (hx.2 ((hmem g y).mpr (hBE hy)))
    · exact False.elim (hy.2 ((hmem g y).mp (hBE hx)))
    · exact Or.inr ⟨Set.smul_mem_smul_set hy.1, hx.1⟩

theorem partial_fd_quotient_measure {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    (A B E : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hE : MeasurableSet E) (hBE : B ⊆ E)
    (hinv : ∀ g : G, (fun x => g • x) ⁻¹' E = E)
    (hFD : IsFundamentalDomain G A μ)
    (hlocal : IsFundamentalDomain G B (μ.restrict E)) :
    Measure.map (Quotient.mk (MulAction.orbitRel G X)) (μ.restrict B) =
    (Measure.map (Quotient.mk (MulAction.orbitRel G X)) (μ.restrict A)).restrict
      ((Quotient.mk (MulAction.orbitRel G X)) '' E) := by
  let π := Quotient.mk (MulAction.orbitRel G X)
  have hpre : π ⁻¹' (π '' E) = E := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, he⟩
      have hrel := Quotient.exact he
      obtain ⟨g, hg⟩ := hrel
      have hm : g • x ∈ E := by
        change g • x = y at hg
        rw [hg]
        exact hy
      change x ∈ (fun x => g • x) ⁻¹' E at hm
      rwa [hinv] at hm
    · exact Set.subset_preimage_image _ _
  have hπE : MeasurableSet (π '' E) := by
    apply measurableSet_quotient.mpr
    change MeasurableSet (π ⁻¹' (π '' E))
    rwa [hpre]
  have heq := hFD.quotientMeasure_eq μ (glue_partial_fd μ A B E hA hB hE hBE hinv hFD hlocal)
  rw [heq]
  ext V hV
  rw [Measure.restrict_apply hV,
    measure_map_restrict_apply (meas_U := hV.inter hπE),
    measure_map_restrict_apply (meas_U := hV)]
  apply congrArg μ
  change π ⁻¹' V ∩ B = π ⁻¹' (V ∩ π '' E) ∩ (B ∪ A \ E)
  rw [Set.preimage_inter, hpre]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]
  constructor
  · rintro ⟨hx, hb⟩; exact ⟨⟨hx, hBE hb⟩, Or.inl hb⟩
  · rintro ⟨⟨hx, he⟩, hb | ha⟩
    · exact ⟨hx, hb⟩
    · exact False.elim (ha.2 he)

theorem partial_fd_of_local_unique {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    (B U : Set X) (hB : MeasurableSet B) (hU : MeasurableSet U)
    (hunique : ∀ᵐ x ∂μ.restrict U, ∃! g : G, g • x ∈ B) :
    IsFundamentalDomain G B (μ.restrict (⋃ g : G, g • U)) := by
  let E := ⋃ g : G, g • U
  have hE : MeasurableSet E := .iUnion (fun g => hU.const_smul g)
  have hi (g : G) : (fun x : X => g • x) ⁻¹' E = E := by
    ext x
    simp only [E, Set.mem_preimage, Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨g⁻¹ * a, by simpa only [mul_inv_rev, inv_inv, mul_smul] using ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨g * a, by simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using ha⟩
  have hu : ∀ᵐ x ∂μ, x ∈ U → ∃! g : G, g • x ∈ B :=
    (ae_restrict_iff' hU).mp hunique
  have hall : ∀ᵐ x ∂μ, ∀ a : G, a⁻¹ • x ∈ U → ∃! g : G, g • (a⁻¹ • x) ∈ B := by
    apply ae_all_iff.mpr
    intro a
    exact (measurePreserving_smul a⁻¹ μ).quasiMeasurePreserving.ae hu
  have heuniq : ∀ᵐ x ∂μ.restrict E, ∃! g : G, g • x ∈ B := by
    apply (ae_restrict_iff' hE).mpr
    filter_upwards [hall] with x hx
    intro hxE
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hxE
    rw [Set.mem_smul_set_iff_inv_smul_mem] at ha
    obtain ⟨b, hb, hbu⟩ := hx a ha
    refine ⟨b * a⁻¹, by simpa only [mul_smul] using hb, ?_⟩
    intro c hc
    have hca := hbu (c * a) (by simpa only [mul_smul, smul_inv_smul] using hc)
    have hc' := congrArg (fun g : G => g * a⁻¹) hca
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hc'
  letI : SMulInvariantMeasure G X (μ.restrict E) := by
    constructor
    intro g s hs
    have hp := (measurePreserving_smul g μ).restrict_preimage hE
    rw [hi] at hp
    rw [← Measure.map_apply hp.measurable hs, hp.map_eq]
  refine IsFundamentalDomain.mk'' (hB.nullMeasurableSet) (heuniq.mono (fun _ h => h.exists))
    ?_ (fun g => (measurePreserving_smul g (μ.restrict E)).quasiMeasurePreserving)
  intro g hg
  change (μ.restrict E) ((g • B) ∩ B) = 0
  have hz : ∀ᵐ x ∂μ.restrict E, x ∉ ((g • B) ∩ B) := by
    filter_upwards [heuniq] with x hx
    simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem]
    rintro ⟨hxg, hxb⟩
    obtain ⟨a, ha, hu⟩ := hx
    have h1 := hu 1 (by simpa only [one_smul] using hxb)
    have hg' := hu g⁻¹ hxg
    exact hg (by simpa only [inv_eq_one] using hg'.trans h1.symm)
  simpa using ae_iff.mp hz

theorem chart_actual_cross_action
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S)
    (G : KPCuspCharts.ChartOutput F hF S D) (g : S) (p : KPCuspCharts.Coordinates F) :
    (g : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F p =
      KPCuspCharts.toArch F (G.crossAction g p.1, p.2) := by
  obtain ⟨A, hA, hc⟩ := D.upper g g.property
  change KPCuspSiegel.action F _ _ = _
  rw [G.actual_action g A hA hc, G.crossAction_formula g A hA hc]
  rfl

theorem arch_smul_measurePreserving
    (F : Type) [Field F] [NumberField F] (g : KPCuspArithmetic.PGL2 F) :
    MeasurePreserving (fun z : KPArch.Space (KPCuspLogShape.dimension F) => g • z)
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) := by
  refine ⟨(KPCuspCharts.projectiveHomeomorph F g).continuous.measurable, ?_⟩
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have he : (fun z : KPArch.Space (KPCuspLogShape.dimension F) =>
      Matrix.ProjGenLinGroup.mk A • z) = KPCuspSiegel.glAction F A := by
    funext z
    exact KPCuspSiegel.action_mk F A z
  rw [he]
  exact KPArch.hyperbolicVolume_invariant _ _

theorem cusp_end_coordinate_volume
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Γ S : Subgroup (KPCuspArithmetic.PGL2 F))
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (D : KPCuspCharts.ParabolicData F S)
    (G : KPCuspCharts.ChartOutput F hF S D)
    (f : KPCuspCharts.HighQuotient F S T → KPCuspSiegel.OrbitQuotient F Γ)
    (hf : ∀ (p : {p : KPCuspCharts.Coordinates F // T < p.2}),
      f (Quotient.mk _ p) =
        KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p.val)) :
    Measure.map f
      (Measure.map (G.highPresentation T)
        (G.sectionMeasure.prod
          (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
            (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))))) =
    Measure.map ((KPCuspSiegel.projection F Γ) ∘
      ((KPCuspCharts.projectiveHomeomorph F σ) ∘ (KPCuspCharts.toArchHomeomorph F
        G.positive_dimension)))
      ((((volume.prod G.shapeMeasure).prod
        (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
          {p : KPCuspCharts.Coordinates F | p.1 ∈ G.fundamentalDomain}).restrict
            {p : KPCuspCharts.Coordinates F | T < p.2}) := by
  have hproj : Measurable (KPCuspSiegel.projection F Γ) := measurable_quotient_mk''
  have hcoord : Measurable (fun p : KPCuspCharts.Coordinates F =>
      KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p)) :=
    hproj.comp ((KPCuspCharts.projectiveHomeomorph F σ).continuous.measurable.comp
      (KPCuspCharts.toArch_contDiff F).continuous.measurable)
  have hfm : Measurable f := measurable_from_quotient.mpr (by
    convert hcoord.comp measurable_subtype_coe using 1
    funext p
    exact hf p)
  rw [G.highVolume_formula T, Measure.map_map hfm measurable_quotient_mk'']
  have heq : f ∘ Quotient.mk (KPCuspCharts.highRelation F S T) =
      (fun p : KPCuspCharts.Coordinates F =>
        KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p)) ∘ Subtype.val := by
    funext p
    exact hf p
  rw [heq, ← Measure.map_map hcoord measurable_subtype_coe]
  congr 1
  exact map_comap_subtype_coe (s := {p : KPCuspCharts.Coordinates F | T < p.2})
    (measurableSet_lt measurable_const measurable_snd) _

theorem cusp_end_arch_volume
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Γ S : Subgroup (KPCuspArithmetic.PGL2 F))
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (D : KPCuspCharts.ParabolicData F S)
    (G : KPCuspCharts.ChartOutput F hF S D)
    (f : KPCuspCharts.HighQuotient F S T → KPCuspSiegel.OrbitQuotient F Γ)
    (hf : ∀ (p : {p : KPCuspCharts.Coordinates F // T < p.2}),
      f (Quotient.mk _ p) =
        KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p.val)) :
    Measure.map f
      (Measure.map (G.highPresentation T)
        (G.sectionMeasure.prod
          (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
            (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))))) =
    Measure.map (KPCuspSiegel.projection F Γ)
      ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
        ((fun p : KPCuspCharts.Coordinates F => σ • KPCuspCharts.toArch F p) ''
          {p | p.1 ∈ G.fundamentalDomain ∧ T < p.2})) := by
  let e := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).trans
    (KPCuspCharts.projectiveHomeomorph F σ)
  let μ : Measure (KPCuspCharts.Coordinates F) := (volume.prod G.shapeMeasure).prod
    (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))
  have he : Measure.map e μ = KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
    change Measure.map ((KPCuspCharts.projectiveHomeomorph F σ) ∘
      (KPCuspCharts.toArchHomeomorph F G.positive_dimension)) μ = _
    rw [← Measure.map_map
      (KPCuspCharts.projectiveHomeomorph F σ).continuous.measurable
      (KPCuspCharts.toArchHomeomorph F G.positive_dimension).continuous.measurable]
    change Measure.map (KPCuspSiegel.action F σ)
      (Measure.map (KPCuspCharts.toArch F) μ) = _
    rw [G.archVolume_formula]
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
    have ha : KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) =
        KPCuspSiegel.glAction F A := by
      funext z
      exact KPCuspSiegel.action_mk F A z
    rw [ha]
    exact KPArch.hyperbolicVolume_invariant _ _
  rw [cusp_end_coordinate_volume F hF Γ S σ T D G f hf]
  change Measure.map ((KPCuspSiegel.projection F Γ) ∘ e)
      ((μ.restrict {p | p.1 ∈ G.fundamentalDomain}).restrict {p | T < p.2}) =
    Measure.map (KPCuspSiegel.projection F Γ)
      ((KPArch.hyperbolicVolume _).restrict (e '' {p | p.1 ∈ G.fundamentalDomain ∧ T < p.2}))
  rw [← Measure.map_map (show Measurable (KPCuspSiegel.projection F Γ) from
    measurable_quotient_mk'') e.continuous.measurable]
  congr 1
  rw [Measure.restrict_restrict (measurableSet_lt measurable_const measurable_snd)]
  have hi : {p : KPCuspCharts.Coordinates F | T < p.2} ∩
      {p | p.1 ∈ G.fundamentalDomain} = {p | p.1 ∈ G.fundamentalDomain ∧ T < p.2} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_comm]
  rw [hi, ← he, e.measurableEmbedding.restrict_map,
    Set.preimage_image_eq _ e.injective]

section PartialDomain
open scoped Pointwise
variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace X]
 [Countable H] [MeasurableConstSMul H X]
 {μ : Measure X} [SMulInvariantMeasure H X μ]

end PartialDomain

theorem embedded_cusp_end_volume
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) (T : ℝ)
    (D : KPCuspCharts.ParabolicData F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ))
    (G : KPCuspCharts.ChartOutput F hF _ D)
    (f : KPCuspCharts.HighQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T →
        KPCuspSiegel.OrbitQuotient F Γ)
    (hf : ∀ (p : {p : KPCuspCharts.Coordinates F // T < p.2}),
      f (Quotient.mk _ p) =
        KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p.val))
    (he : Topology.IsEmbedding f)
    (A : Set (KPArch.Space (KPCuspLogShape.dimension F)))
    (hA : MeasurableSet A)
    (hFD : IsFundamentalDomain Γ A
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    Measure.map f
      (Measure.map (G.highPresentation T)
        (G.sectionMeasure.prod
          (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
            (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))))) =
    (Measure.map (KPCuspSiegel.projection F Γ)
      ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict A)).restrict
      (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ T) := by
  let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
  let e := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).trans
    (KPCuspCharts.projectiveHomeomorph F σ)
  let μ : Measure (KPCuspCharts.Coordinates F) := (volume.prod G.shapeMeasure).prod
    (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))
  let U := KPCuspSiegel.highCusp F σ T
  let C : Set (KPCuspCharts.Coordinates F) := {p | p.1 ∈ G.fundamentalDomain ∧ T < p.2}
  let B := e '' C
  have hC : MeasurableSet C :=
    (G.measurable_fundamentalDomain.preimage measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hB : MeasurableSet B := e.measurableEmbedding.measurableSet_image.mpr hC
  have hU : MeasurableSet U := (KPCuspSiegel.isOpen_highCusp F σ T).measurableSet
  have heμ : Measure.map e μ = KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
    change Measure.map ((KPCuspCharts.projectiveHomeomorph F σ) ∘
      (KPCuspCharts.toArchHomeomorph F G.positive_dimension)) μ = _
    rw [← Measure.map_map
      (KPCuspCharts.projectiveHomeomorph F σ).continuous.measurable
      (KPCuspCharts.toArchHomeomorph F G.positive_dimension).continuous.measurable]
    change Measure.map (fun z => σ • z) (Measure.map (KPCuspCharts.toArch F) μ) = _
    rw [G.archVolume_formula]
    exact (arch_smul_measurePreserving F σ).map_eq
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  letI : Countable S := inferInstance
  letI : Countable Γ := inferInstance
  letI := KPCuspCharts.homeomorphAction G.crossAction
  letI : MeasurableConstSMul S (KPCuspCharts.Cross F) := ⟨fun s => (G.crossAction s).measurable⟩
  letI : SMulInvariantMeasure S (KPCuspCharts.Cross F) (volume.prod G.shapeMeasure) := by
    constructor
    intro s V hV
    change (volume.prod G.shapeMeasure) ((G.crossAction s) ⁻¹' V) = _
    rw [← Measure.map_apply (G.crossAction s).measurable hV, G.measure_invariant]
  letI : SigmaFinite (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)) := by
    unfold KPCuspCharts.radialMeasure; infer_instance
  have hcross := fd_ae_unique (volume.prod G.shapeMeasure) G.fundamentalDomain G.isFundamentalDomain
  have hcoord : ∀ᵐ p ∂μ, ∃! s : S, G.crossAction s p.1 ∈ G.fundamentalDomain :=
    (Measure.quasiMeasurePreserving_fst (ν := KPCuspCharts.radialMeasure
      (KPCuspLogShape.dimension F))).ae hcross
  have harch : ∀ᵐ x ∂KPArch.hyperbolicVolume (KPCuspLogShape.dimension F),
      ∃! s : S, G.crossAction s (e.symm x).1 ∈ G.fundamentalDomain := by
    rw [← heμ]
    exact e.measurableEmbedding.ae_map_iff.mpr (by simpa using hcoord)
  let j : S → Γ := fun s => ⟨σ * (s : KPCuspArithmetic.PGL2 F) * σ⁻¹, by
    obtain ⟨a, ha, has⟩ := s.property
    have hs : σ⁻¹ * a * σ = (s : KPCuspArithmetic.PGL2 F) := by
      change σ⁻¹ * a * (σ⁻¹)⁻¹ = (s : KPCuspArithmetic.PGL2 F) at has
      simpa only [inv_inv] using has
    rw [← hs]
    have haΓ : a ∈ Γ := ha.1
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using haΓ⟩
  have jeq (s : S) : (j s : KPCuspArithmetic.PGL2 F) = σ * s * σ⁻¹ := rfl
  have hequiv (s : S) (p : KPCuspCharts.Coordinates F) :
      j s • e p = e (G.crossAction s p.1, p.2) := by
    change (σ * (s : KPCuspArithmetic.PGL2 F) * σ⁻¹) •
      (σ • KPCuspCharts.toArch F p) = σ • KPCuspCharts.toArch F _
    rw [mul_smul, mul_smul, inv_smul_smul, chart_actual_cross_action F hF S D G]
  have hhigh (p : KPCuspCharts.Coordinates F) : e p ∈ U ↔ T < p.2 := by
    change σ • KPCuspCharts.toArch F p ∈ KPCuspSiegel.highCusp F σ T ↔ _
    rw [KPCuspSiegel.highCusp]
    constructor
    · rintro ⟨z, hz, hez⟩
      have hz' : z = KPCuspCharts.toArch F p := by
        exact (MulAction.injective σ) hez
      rw [hz'] at hz
      change T < KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F p) at hz
      rwa [KPCuspCharts.toArch_meanHeight F G.positive_dimension] at hz
    · intro hp
      exact ⟨KPCuspCharts.toArch F p, by
        simpa only [Set.mem_setOf_eq, KPCuspCharts.toArch_meanHeight F G.positive_dimension] using hp, rfl⟩
  have hBU : B ⊆ U := by
    rintro x ⟨p, hp, rfl⟩
    exact (hhigh p).mpr hp.2
  letI : MeasurableConstSMul Γ (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun g => (arch_smul_measurePreserving F g).measurable⟩
  letI : SMulInvariantMeasure Γ (KPArch.Space (KPCuspLogShape.dimension F))
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) := by
    constructor
    intro g V hV
    exact (arch_smul_measurePreserving F g).measure_preimage hV.nullMeasurableSet
  have hlocal : ∀ᵐ x ∂(KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict U,
      ∃! g : Γ, g • x ∈ B := by
    apply (ae_restrict_iff' hU).mpr
    filter_upwards [harch, fd_ae_free _ A hFD] with x hx hfree
    intro hxU
    let p := e.symm x
    have hpx : e p = x := e.apply_symm_apply x
    have hp : T < p.2 := (hhigh p).mp (hpx.symm ▸ hxU)
    obtain ⟨s, hs, hsu⟩ := hx
    refine ⟨j s, ?_, ?_⟩
    · refine ⟨(G.crossAction s p.1, p.2), ⟨hs, hp⟩, ?_⟩
      rw [← hequiv, hpx]
    · intro g hg
      obtain ⟨r, hr, hrg⟩ := hg
      have hfr : f (Quotient.mk _ (⟨r, hr.2⟩ : {p : KPCuspCharts.Coordinates F // T < p.2})) =
          f (Quotient.mk _ (⟨p, hp⟩ : {p : KPCuspCharts.Coordinates F // T < p.2})) := by
        rw [hf, hf]
        change KPCuspSiegel.projection F Γ (e r) = KPCuspSiegel.projection F Γ (e p)
        rw [hrg, hpx]
        exact Quotient.sound (by exact ⟨g, rfl⟩)
      have hrel := Quotient.exact (he.injective hfr)
      obtain ⟨a, ha⟩ := hrel
      have hae : j a • e p = e r := by
        change (a : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F p =
          KPCuspCharts.toArch F r at ha
        change (σ * (a : KPCuspArithmetic.PGL2 F) * σ⁻¹) •
          (σ • KPCuspCharts.toArch F p) = σ • KPCuspCharts.toArch F r
        rw [mul_smul, mul_smul, inv_smul_smul, ha]
      have har : (G.crossAction a p.1, p.2) = r := e.injective ((hequiv a p).symm.trans hae)
      have has : a = s := hsu a (by rw [← har] at hr; exact hr.1)
      have hact : g • x = j s • x := hrg.symm.trans (by simpa only [hpx, has] using hae.symm)
      have hfix : ((j s)⁻¹ * g) • x = x := by rw [mul_smul, hact, inv_smul_smul]
      have h := hfree _ hfix
      exact (inv_mul_eq_one.mp h).symm
  let E := ⋃ g : Γ, g • U
  have hE : MeasurableSet E := .iUnion (fun g => hU.const_smul g)
  have hUE : U ⊆ E := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨1, by simpa only [one_smul] using hx⟩
  have hinv (g : Γ) : (fun x => g • x) ⁻¹' E = E := by
    ext x
    simp only [E, Set.mem_preimage, Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨g⁻¹ * a, by simpa only [mul_inv_rev, inv_inv, mul_smul] using ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨g * a, by simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using ha⟩
  have hlocalFD := partial_fd_of_local_unique
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) B U hB hU hlocal
  have hvol := partial_fd_quotient_measure
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) A B E hA hB hE
      (hBU.trans hUE) hinv hFD hlocalFD
  have himage : KPCuspSiegel.projection F Γ '' E = KPCuspSiegel.projection F Γ '' U := by
    apply Set.Subset.antisymm
    · rintro z ⟨x, hx, rfl⟩
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := hg
      refine ⟨y, hy, ?_⟩
      exact Quotient.sound (by exact ⟨g⁻¹, inv_smul_smul g y⟩)
    · exact Set.image_mono hUE
  rw [cusp_end_arch_volume F hF Γ S σ T D G f hf]
  change Measure.map (KPCuspSiegel.projection F Γ)
    ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict B) = _
  change Measure.map (KPCuspSiegel.projection F Γ)
    ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict B) =
    (Measure.map (KPCuspSiegel.projection F Γ)
      ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict A)).restrict
        (KPCuspSiegel.projection F Γ '' E) at hvol
  rw [himage] at hvol
  exact hvol

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.PlanarBesselKernelAndJacquetValues
section







namespace DedekindZetaZeroFree.KPCplxPlanarKernel

open MeasureTheory KPCplxCharacterHaar KPCplxBessel
open KPCplxJacquetFunctional KPCplxPrincipalSeriesCharts

noncomputable def planarSelfDualHaar (c : ℝ) : Measure ℂ :=
  ENNReal.ofReal (c / (2 * Real.pi)) • euclideanArea

noncomputable def besselCoefficient (c : ℝ) : ℝ :=
  (c / Real.Gamma (4 / 3 : ℝ)) * Real.rpow (c / 2) (1 / 3 : ℝ)

noncomputable def planarFourierKernel (c ρ : ℝ) (x : ℂ) : ℂ :=
  ((Real.rpow ρ (4 / 3 : ℝ) *
      Real.rpow (ρ ^ 2 + ‖x‖ ^ 2) (-(4 / 3 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ))

theorem characterHaar_eq_planarSelfDualHaar (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) :
    characterHaar β = planarSelfDualHaar c := by
  simp [characterHaar, characterScale, planarSelfDualHaar, hβ,
    Complex.norm_real, abs_of_pos hc]

theorem besselCoefficient_pos (c : ℝ) (hc : 0 < c) :
    0 < besselCoefficient c := by
  unfold besselCoefficient
  exact mul_pos (div_pos hc (Real.Gamma_pos_of_pos (by norm_num)))
    (Real.rpow_pos_of_pos (by linarith) _)

private theorem laplace_rpow (a : ℝ) (ha : 0 < a) :
    Real.rpow a (-(4 / 3 : ℝ)) =
      (Real.Gamma (4 / 3 : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.rpow t (1 / 3 : ℝ) * Real.exp (-(a * t)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (4 / 3 : ℝ)) (r := a) (by norm_num) ha
  have he : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  rw [he] at h
  change (∫ t in Set.Ioi (0 : ℝ), Real.rpow t (1 / 3 : ℝ) * Real.exp (-(a * t))) =
    Real.rpow (1 / a) (4 / 3 : ℝ) * Real.Gamma (4 / 3 : ℝ) at h
  simp only [Real.rpow_eq_pow]
  simp only [Real.rpow_eq_pow] at h
  rw [h, one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  have hg : Real.Gamma (4 / 3 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).ne'
  field_simp

private theorem oscillatory_gaussian (c t : ℝ) (ht : 0 < t) :
    (∫ x : ℂ, (Real.exp (-t * ‖x‖ ^ 2) : ℂ) *
      Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ))) =
    (Real.pi / t : ℂ) * Complex.exp (-(c : ℂ) ^ 2 / (4 * (t : ℂ))) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (t : ℂ)) (by simpa using ht) (-Complex.I * (c : ℂ)) (1 : ℂ)
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat, norm_one, one_pow,
    mul_one, show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one] at h
  calc
    _ = ∫ x : ℂ, Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2 +
        (-Complex.I * (c : ℂ)) * (inner ℝ (1 : ℂ) x : ℂ)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.exp_add]
      congr 2
      simp [Complex.inner]
    _ = _ := by
      rw [h]
      congr 2
      simp [mul_pow]

private theorem phase_norm (c : ℝ) (x : ℂ) :
    ‖Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem gaussian_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℂ => Real.exp (-t * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (t : ℂ)) (by simpa using ht) 0 (0 : ℂ)
  have h' := h.re
  convert h' using 1
  ext x
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]

private theorem gaussian_integral (t : ℝ) (ht : 0 < t) :
    (∫ x : ℂ, Real.exp (-t * ‖x‖ ^ 2)) = Real.pi / t := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm
    (V := ℂ) (b := (t : ℂ)) (by simpa using ht)
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat,
    show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one] at h
  have h' : (Complex.ofReal (∫ x : ℂ, Real.exp (-t * ‖x‖ ^ 2))) = (Real.pi / t : ℝ) := by
    rw [← integral_complex_ofReal]
    convert h using 1
    · congr 1; ext x
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    · simp
  exact Complex.ofReal_injective h'

noncomputable def laplaceGaussian (c ρ t : ℝ) (x : ℂ) : ℂ :=
  ((t ^ (1 / 3 : ℝ) * Real.exp (-(ρ ^ 2 * t)) : ℝ) : ℂ) *
    ((Real.exp (-t * ‖x‖ ^ 2) : ℂ) *
      Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ)))

private theorem laplaceGaussian_integrable (c ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (Function.uncurry (laplaceGaussian c ρ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℂ)) := by
  have hm : AEStronglyMeasurable (Function.uncurry (laplaceGaussian c ρ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℂ)) := by
    apply Continuous.aestronglyMeasurable
    unfold laplaceGaussian Function.uncurry
    fun_prop (disch := norm_num)
  apply (integrable_prod_iff hm).2
  constructor
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have h := (gaussian_integrable t ht).ofReal (𝕜 := ℂ)
    have hp := h.mul_bdd (c := 1)
      (by fun_prop : AEStronglyMeasurable
        (fun x : ℂ => Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ))))
      (Filter.Eventually.of_forall fun x => le_of_eq (phase_norm c x))
    exact hp.const_mul ((t ^ (1 / 3 : ℝ) * Real.exp (-(ρ ^ 2 * t)) : ℝ) : ℂ)
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (-(2 / 3 : ℝ))) (p := (1 : ℝ)) (b := ρ ^ 2)
      (by norm_num) (by norm_num) (sq_pos_of_pos hρ)
    have hi : IntegrableOn (fun t : ℝ => Real.pi *
        (t ^ (-(2 / 3 : ℝ)) * Real.exp (-(ρ ^ 2 * t)))) (Set.Ioi 0) := by
      change Integrable _ (volume.restrict (Set.Ioi 0))
      simpa only [Real.rpow_one, neg_mul] using h.const_mul Real.pi
    refine hi.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    simp only [Function.uncurry, laplaceGaussian, norm_mul, phase_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)),
      abs_of_pos (Real.exp_pos _)]
    rw [abs_of_pos (Real.rpow_pos_of_pos ht (1 / 3 : ℝ))]
    rw [integral_const_mul, gaussian_integral t ht]
    have hpow : t ^ (1 / 3 : ℝ) / t = t ^ (-(2 / 3 : ℝ)) := by
      calc
        _ = t ^ (1 / 3 : ℝ) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub ht]; norm_num
    rw [← hpow]
    ring

private theorem laplaceGaussian_integral_t (c ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) :
    (∫ t in Set.Ioi (0 : ℝ), laplaceGaussian c ρ t x) =
      (Real.Gamma (4 / 3 : ℝ) : ℂ) *
        (Real.rpow (ρ ^ 2 + ‖x‖ ^ 2) (-(4 / 3 : ℝ)) : ℂ) *
          Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ)) := by
  have ha : 0 < ρ ^ 2 + ‖x‖ ^ 2 := by positivity
  have hg : Real.Gamma (4 / 3 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).ne'
  have hl := laplace_rpow (ρ ^ 2 + ‖x‖ ^ 2) ha
  simp only [Real.rpow_eq_pow] at hl ⊢
  have he : (∫ t in Set.Ioi (0 : ℝ),
      t ^ (1 / 3 : ℝ) * Real.exp (-((ρ ^ 2 + ‖x‖ ^ 2) * t))) =
      Real.Gamma (4 / 3 : ℝ) * (ρ ^ 2 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) := by
    rw [hl]; field_simp
  calc
    _ = (∫ t in Set.Ioi (0 : ℝ),
        ((t ^ (1 / 3 : ℝ) * Real.exp (-((ρ ^ 2 + ‖x‖ ^ 2) * t)) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ)) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with t
      unfold laplaceGaussian
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring
    _ = _ := by rw [integral_complex_ofReal, he, Complex.ofReal_mul]

private theorem laplaceGaussian_integral_x (c ρ t : ℝ) (ht : 0 < t) :
    (∫ x : ℂ, laplaceGaussian c ρ t x) =
      ((Real.pi * (t ^ (-(2 / 3 : ℝ)) *
        Real.exp (-(ρ ^ 2 * t) - c ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  unfold laplaceGaussian
  rw [integral_const_mul, oscillatory_gaussian c t ht]
  have he : -(c : ℂ) ^ 2 / (4 * (t : ℂ)) = ((-(c ^ 2 / (4 * t)) : ℝ) : ℂ) := by push_cast; ring
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hpow : t ^ (1 / 3 : ℝ) / t = t ^ (-(2 / 3 : ℝ)) := by
    calc
      _ = t ^ (1 / 3 : ℝ) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub ht]; norm_num
  apply congrArg Complex.ofReal
  rw [sub_eq_add_neg, Real.exp_add, ← hpow]
  ring

private theorem schlafli_scaled_integral (c ρ : ℝ) (hρ : 0 < ρ) :
    (∫ t in Set.Ioi (0 : ℝ),
      t ^ (-(2 / 3 : ℝ)) * Real.exp (-(ρ ^ 2 * t) - c ^ 2 / (4 * t))) =
      ρ ^ (-(2 / 3 : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ), schlafliKernel (-(2 / 3 : ℝ)) (c * ρ) u := by
  have hp : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have h := integral_comp_mul_left_Ioi
    (schlafliKernel (-(2 / 3 : ℝ)) (c * ρ)) 0 hp
  simp only [mul_zero, smul_eq_mul] at h
  have he : (∫ t in Set.Ioi (0 : ℝ),
      schlafliKernel (-(2 / 3 : ℝ)) (c * ρ) (ρ ^ 2 * t)) =
      (ρ ^ 2) ^ (-(2 / 3 : ℝ)) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 / 3 : ℝ)) *
          Real.exp (-(ρ ^ 2 * t) - c ^ 2 / (4 * t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp [schlafliKernel]
    rw [Real.mul_rpow hp.le (le_of_lt ht)]
    have he : (c * ρ) ^ 2 / (4 * (ρ ^ 2 * t)) = c ^ 2 / (4 * t) := by
      field_simp
    rw [he]
    ring
  rw [he] at h
  have hpw : (ρ ^ 2) ^ (-(2 / 3 : ℝ)) = ρ ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  rw [hpw] at h
  have hpow : ρ ^ (-(4 / 3 : ℝ)) * ρ ^ (-(2 / 3 : ℝ)) = (ρ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hρ]
    norm_num
  have hn : ρ ^ (-(4 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  apply mul_left_cancel₀ hn
  rw [h, ← mul_assoc, hpow]

private theorem planar_laplace_transform (c ρ : ℝ) (hρ : 0 < ρ) :
    (∫ x : ℂ, planarFourierKernel c ρ x) =
      ((ρ ^ (4 / 3 : ℝ) * (Real.Gamma (4 / 3 : ℝ))⁻¹ * Real.pi *
        ρ ^ (-(2 / 3 : ℝ)) *
          ∫ u in Set.Ioi (0 : ℝ), schlafliKernel (-(2 / 3 : ℝ)) (c * ρ) u : ℝ) : ℂ) := by
  have hg : Real.Gamma (4 / 3 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).ne'
  have hswap := integral_integral_swap (laplaceGaussian_integrable c ρ hρ)
  calc
    _ = (ρ ^ (4 / 3 : ℝ) * (Real.Gamma (4 / 3 : ℝ))⁻¹ : ℝ) *
        ∫ x : ℂ, ∫ t in Set.Ioi (0 : ℝ), laplaceGaussian c ρ t x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [laplaceGaussian_integral_t c ρ hρ x]
      simp only [planarFourierKernel, Real.rpow_eq_pow, Complex.ofReal_mul,
        Complex.ofReal_inv]
      have hg' : (Real.Gamma (4 / 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
      field_simp
    _ = (ρ ^ (4 / 3 : ℝ) * (Real.Gamma (4 / 3 : ℝ))⁻¹ : ℝ) *
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℂ, laplaceGaussian c ρ t x := by
      rw [hswap]
    _ = (ρ ^ (4 / 3 : ℝ) * (Real.Gamma (4 / 3 : ℝ))⁻¹ : ℝ) *
        ∫ t in Set.Ioi (0 : ℝ),
          ((Real.pi * (t ^ (-(2 / 3 : ℝ)) *
            Real.exp (-(ρ ^ 2 * t) - c ^ 2 / (4 * t))) : ℝ) : ℂ) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact laplaceGaussian_integral_x c ρ t ht
    _ = _ := by
      rw [integral_complex_ofReal, integral_const_mul, schlafli_scaled_integral c ρ hρ]
      push_cast
      ring

theorem planar_fourier_bessel (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    (∫ x : ℂ,
      ((Real.rpow ρ (4 / 3 : ℝ) *
        Real.rpow (ρ ^ 2 + ‖x‖ ^ 2) (-(4 / 3 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ))
        ∂planarSelfDualHaar c) =
      ((besselCoefficient c * ρ * besselKThird (c * ρ) : ℝ) : ℂ) := by
  change (∫ x : ℂ, planarFourierKernel c ρ x ∂planarSelfDualHaar c) = _
  rw [planarSelfDualHaar, integral_smul_measure]
  change (ENNReal.ofReal (c / (2 * Real.pi))).toReal •
    (∫ x : ℂ, planarFourierKernel c ρ x) = _
  rw [ENNReal.toReal_ofReal (by positivity), planar_laplace_transform c ρ hρ]
  rw [besselCoefficient, besselKThird]
  simp only [Real.rpow_eq_pow]
  have hpow : ρ ^ (4 / 3 : ℝ) * ρ ^ (-(2 / 3 : ℝ)) = ρ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hρ]; norm_num
  have hcp : (c * ρ / 2) ^ (-(1 / 3 : ℝ)) =
      (c / 2) ^ (-(1 / 3 : ℝ)) * ρ ^ (-(1 / 3 : ℝ)) := by
    rw [show c * ρ / 2 = (c / 2) * ρ by ring]
    exact Real.mul_rpow (by positivity) hρ.le
  have hcancel : (c / 2) ^ (1 / 3 : ℝ) * (c / 2) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hrho : ρ * ρ ^ (-(1 / 3 : ℝ)) = ρ ^ (2 / 3 : ℝ) := by
    calc
      _ = ρ ^ (1 : ℝ) * ρ ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hρ]; norm_num
  have hreal : c / (2 * Real.pi) *
      (ρ ^ (4 / 3 : ℝ) * (Real.Gamma (4 / 3 : ℝ))⁻¹ * Real.pi *
        ρ ^ (-(2 / 3 : ℝ))) =
      c / Real.Gamma (4 / 3 : ℝ) * (c / 2) ^ (1 / 3 : ℝ) * ρ *
        (1 / 2 * (c * ρ / 2) ^ (-(1 / 3 : ℝ))) := by
    rw [hcp]
    calc
      _ = c / (2 * Real.Gamma (4 / 3 : ℝ)) * ρ ^ (2 / 3 : ℝ) := by
        rw [show ρ ^ (4 / 3 : ℝ) * (Real.Gamma (4 / 3 : ℝ))⁻¹ * Real.pi *
          ρ ^ (-(2 / 3 : ℝ)) =
          (ρ ^ (4 / 3 : ℝ) * ρ ^ (-(2 / 3 : ℝ))) *
            (Real.Gamma (4 / 3 : ℝ))⁻¹ * Real.pi by ring, hpow]
        field_simp
      _ = _ := by
        rw [show c / Real.Gamma (4 / 3 : ℝ) * (c / 2) ^ (1 / 3 : ℝ) * ρ *
            (1 / 2 * ((c / 2) ^ (-(1 / 3 : ℝ)) * ρ ^ (-(1 / 3 : ℝ)))) =
            c / (2 * Real.Gamma (4 / 3 : ℝ)) *
              ((c / 2) ^ (1 / 3 : ℝ) * (c / 2) ^ (-(1 / 3 : ℝ))) *
              (ρ * ρ ^ (-(1 / 3 : ℝ))) by ring, hcancel, hrho]
        ring
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← mul_assoc, hreal]
  ring

theorem jacquet_spherical_diagonal_eq_bessel (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (y : ℂˣ) :
    jacquetFunctional β
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal y))
          (sphericalSection positiveParameter)) =
      ((besselCoefficient c * ‖(y : ℂ)‖ * besselKThird (c * ‖(y : ℂ)‖) : ℝ) : ℂ) := by
  rw [jacquetFunctional_spherical_diagonal_positive c hc β hβ y,
    characterHaar_eq_planarSelfDualHaar c hc β hβ]
  exact planar_fourier_bessel c ‖(y : ℂ)‖ hc (norm_pos_iff.mpr y.ne_zero)

theorem jacquet_spherical_diagonal_positive (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (y : ℂˣ) :
    (jacquetFunctional β
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal y))
        (sphericalSection positiveParameter))).im = 0 ∧
      0 < (jacquetFunctional β
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal y))
          (sphericalSection positiveParameter))).re := by
  rw [jacquet_spherical_diagonal_eq_bessel c hc β hβ y]
  simp only [Complex.ofReal_im, Complex.ofReal_re]
  have hy : 0 < ‖(y : ℂ)‖ := norm_pos_iff.mpr y.ne_zero
  exact ⟨True.intro, mul_pos (mul_pos (besselCoefficient_pos c hc) hy)
    (besselKThird_pos (c * ‖(y : ℂ)‖) (mul_pos hc hy))⟩

end DedekindZetaZeroFree.KPCplxPlanarKernel

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ComplexRootDerivativeVectors
section








namespace DedekindZetaZeroFree.KPCplxRootDerivativeVectors

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPCplxJacquetFunctional KPCplxPlanarKernel KPCplxBessel

abbrev ComplexifiedUpperRoot := ℂ × ℂ

def E_R : ComplexifiedUpperRoot := (1, 0)

def E_I : ComplexifiedUpperRoot := (0, 1)

noncomputable def Z_plus : ComplexifiedUpperRoot :=
  (1 / 2 : ℂ) • (E_R - Complex.I • E_I)

noncomputable def Z_minus : ComplexifiedUpperRoot :=
  (1 / 2 : ℂ) • (E_R + Complex.I • E_I)

noncomputable def realUpperRootDerivativeFunction (β : ℂˣ) (z : ℂ)
    (h : Theta β) (g : ComplexGL2) : ℂ :=
  deriv (fun t : ℝ => (h : PrincipalSeries negativeParameter)
    (g * upperUnipotent ((t : ℂ) * z))) 0

open scoped Matrix.Norms.Elementwise ContDiff
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
private theorem unipotent_affine (z : ℂ) (t : ℝ) :
  (upperUnipotent ((t : ℂ) * z) : Mat) = (1 : Mat) + t • !![0,z;0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent, Matrix.one_apply, Complex.real_smul, Matrix.smul_apply]
private theorem invertible_open : IsOpen {p : Mat × ℂ | p.1.det ≠ 0} := by
  have hc : Continuous (fun p : Mat × ℂ => p.1.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  exact isOpen_ne_fun hc continuous_const
private theorem smooth_slice (F : Mat × ℂ → ℂ)
    (hF : ContDiffOn ℝ ∞ F {p | p.1.det ≠ 0}) (X : Mat) :
    ContDiff ℝ ∞ (fun x : ℂ => deriv (fun t : ℝ => F (1 + t • X, x)) 0) := by
  have hd := hF.fderiv_of_isOpen invertible_open (m := ∞) (by simp)
  have hi : ContDiff ℝ ∞ (fun x : ℂ => ((1 : Mat), x)) := contDiff_const.prodMk contDiff_id
  have hm : ∀ x : ℂ, ((1 : Mat), x) ∈ {p : Mat × ℂ | p.1.det ≠ 0} := by
    intro x; simp
  have hh : ContDiff ℝ ∞ (fun x : ℂ => fderiv ℝ F (1,x) (X,0)) :=
    (hd.comp_contDiff hi hm).clm_apply contDiff_const
  convert hh using 1
  funext x
  have hx : DifferentiableAt ℝ F ((1 : Mat), x) :=
    (hF.contDiffAt (invertible_open.mem_nhds (hm x))).differentiableAt (by simp)
  have ht : HasDerivAt (fun t : ℝ => ((1 : Mat) + t • X, x)) (X, 0) 0 := by
    apply HasDerivAt.prodMk
    · convert ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (1 : Mat) using 1 <;> simp
    · exact hasDerivAt_const (0 : ℝ) x
  exact (hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)).deriv

theorem realUpperRootDerivativeFunction_mem (β : ℂˣ) (z : ℂ) (h : Theta β) :
    realUpperRootDerivativeFunction β z h ∈ principalSeriesSubmodule negativeParameter := by
  change HasCovariance negativeParameter _ ∧ ContDiff ℝ ∞ (openCoordinate _) ∧ ContDiff ℝ ∞ (infinityCoordinate _)
  refine ⟨?_, ?_, ?_⟩
  · intro a d b g
    unfold realUpperRootDerivativeFunction
    have he : (fun t : ℝ => (h : PrincipalSeries negativeParameter)
        (upperTriangular a d b * g * upperUnipotent ((t : ℂ) * z))) =
        fun t : ℝ => (inductionWeight negativeParameter a d : ℂ) *
          (h : PrincipalSeries negativeParameter) (g * upperUnipotent ((t : ℂ) * z)) := by
      funext t
      rw [mul_assoc]
      exact h.val.property.1 a d b _
    rw [he, deriv_const_mul_field]
  · have hh := smooth_slice _ (image_smooth β h).1 !![0,z;0,0]
    convert hh using 1
    funext x
    unfold openCoordinate realUpperRootDerivativeFunction
    congr 1
    funext t
    unfold orbitOpenCoordinate
    rw [← unipotent_affine]
    rw [← Matrix.GeneralLinearGroup.coe_mul]
    unfold matrixFunction
    rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero _)]
    apply congrArg (h : PrincipalSeries negativeParameter)
    apply Units.ext
    rfl
  · have hh := smooth_slice _ (image_smooth β h).2 !![0,z;0,0]
    convert hh using 1
    funext x
    unfold infinityCoordinate realUpperRootDerivativeFunction
    congr 1
    funext t
    unfold orbitInfinityCoordinate
    rw [← unipotent_affine]
    rw [← Matrix.GeneralLinearGroup.coe_mul]
    unfold matrixFunction
    rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero _)]
    apply congrArg (h : PrincipalSeries negativeParameter)
    apply Units.ext
    rfl

noncomputable def ambientRealUpperRootDerivative (β : ℂˣ) (z : ℂ) (h : Theta β) :
    PrincipalSeries negativeParameter :=
  ⟨realUpperRootDerivativeFunction β z h, realUpperRootDerivativeFunction_mem β z h⟩

theorem ambientRealUpperRootDerivative_mem_image (β : ℂˣ) (z : ℂ) (h : Theta β) :
    ambientRealUpperRootDerivative β z h ∈ imageSubmodule β := by
  rw [imageSubmodule_eq_top]
  trivial

noncomputable def dPiRealUpperRoot (β : ℂˣ) (z : ℂ) (h : Theta β) : Theta β :=
  ⟨ambientRealUpperRootDerivative β z h,
    ambientRealUpperRootDerivative_mem_image β z h⟩

noncomputable def dPiComplexUpperRoot (β : ℂˣ) (X : ComplexifiedUpperRoot)
    (h : Theta β) : Theta β :=
  X.1 • dPiRealUpperRoot β 1 h + X.2 • dPiRealUpperRoot β Complex.I h

noncomputable def vZero (c : ℝ) (β : ℂˣ) : Theta β :=
  ((besselCoefficient c : ℂ)⁻¹) •
    intertwinerToImage β (sphericalSection positiveParameter)

noncomputable def vPlus (c : ℝ) (β : ℂˣ) : Theta β :=
  (2 / (Complex.I * (c : ℂ))) • dPiComplexUpperRoot β Z_plus (vZero c β)

noncomputable def vMinus (c : ℝ) (β : ℂˣ) : Theta β :=
  (2 / (Complex.I * (c : ℂ))) • dPiComplexUpperRoot β Z_minus (vZero c β)

noncomputable def whittakerValue (β : ℂˣ) (h : Theta β) (y : ℂˣ) : ℂ :=
  thetaJacquetFunctional β
    (imageAction β (Matrix.ProjGenLinGroup.mk (diagonal y)) h)

noncomputable def radius (y : ℂˣ) : ℝ := ‖(y : ℂ)‖

noncomputable def omegaPlus (y : ℂˣ) : ℂ := (y : ℂ) / (radius y : ℂ)

noncomputable def omegaMinus (y : ℂˣ) : ℂ := star (y : ℂ) / (radius y : ℂ)

theorem imageAction_smul (β : ℂˣ) (g : ComplexPGL2) (a : ℂ) (h : Theta β) :
    imageAction β g (a • h) = a • imageAction β g h := by
  induction g using Quotient.inductionOn with
  | _ g =>
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl

private theorem whittakerValue_smul (β : ℂˣ) (a : ℂ) (h : Theta β) (y : ℂˣ) :
    whittakerValue β (a • h) y = a * whittakerValue β h y := by
  simp [whittakerValue, imageAction_smul]

private theorem whittakerValue_add (β : ℂˣ) (h k : Theta β) (y : ℂˣ) :
    whittakerValue β (h + k) y = whittakerValue β h y + whittakerValue β k y := by
  have he : imageAction β (Matrix.ProjGenLinGroup.mk (diagonal y)) (h + k) =
      imageAction β (Matrix.ProjGenLinGroup.mk (diagonal y)) h +
      imageAction β (Matrix.ProjGenLinGroup.mk (diagonal y)) k := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl
  simp only [whittakerValue, he, map_add]

private theorem whittakerValue_zero (β : ℂˣ) (y : ℂˣ) :
    whittakerValue β 0 y = 0 := by
  simpa using whittakerValue_smul β 0 (0 : Theta β) y

private theorem diagonal_upper (y : ℂˣ) (x : ℂ) :
    diagonal y * upperUnipotent x = upperUnipotent ((y : ℂ) * x) * diagonal y := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal, upperUnipotent, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem whittakerValue_upperUnipotent (β : ℂˣ) (h : Theta β) (y : ℂˣ) (x : ℂ) :
    whittakerValue β (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent x)) h) y =
      (character (β : ℂ) ((y : ℂ) * x) : ℂ) * whittakerValue β h y := by
  unfold whittakerValue
  have he : imageAction β (Matrix.ProjGenLinGroup.mk (diagonal y))
      (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent x)) h) =
      imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((y : ℂ) * x)))
        (imageAction β (Matrix.ProjGenLinGroup.mk (diagonal y)) h) := by
    apply Subtype.ext
    simp only [imageAction_coe, ← pi_mul, ← map_mul, diagonal_upper]
  rw [he, thetaJacquetFunctional_covariance]

theorem whittaker_upperRootOrbit_hasDerivAt (c : ℝ) (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (z : ℂ) (h : Theta β) (y : ℂˣ) :
    HasDerivAt (fun t : ℝ =>
      whittakerValue β (imageAction β (Matrix.ProjGenLinGroup.mk
        (upperUnipotent ((t : ℂ) * z))) h) y)
      (Complex.I * (c : ℂ) * (((y : ℂ) * z).re : ℂ) * whittakerValue β h y) 0 := by
  simp_rw [whittakerValue_upperUnipotent]
  have he : (fun t : ℝ => (character (β : ℂ) ((y : ℂ) * ((t : ℂ) * z)) : ℂ)) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (Complex.I * (c : ℂ) * (((y : ℂ) * z).re : ℂ))) := by
    funext t
    change (Circle.exp _ : ℂ) = _
    rw [Circle.coe_exp, hβ]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have ht := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
    (Complex.I * (c : ℂ) * (((y : ℂ) * z).re : ℂ))).cexp
  have hmul := ht.mul_const (whittakerValue β h y)
  convert hmul using 1
  · funext t
    rw [congrFun he t]
    rfl
  · simp

noncomputable def whittakerCLM (β : ℂˣ) (y : ℂˣ) : Theta β →L[ℂ] ℂ := by
  let T : Theta β →ₗ[ℂ] Theta β :=
    { toFun := imageAction β (Matrix.ProjGenLinGroup.mk (diagonal y))
      map_add' := by
        intro h k
        apply Subtype.ext
        apply Subtype.ext
        rfl
      map_smul' := by
        intro a h
        exact imageAction_smul β _ a h }
  exact (thetaJacquetFunctional β).comp
    { toLinearMap := T
      cont := (imageAction_continuous β).comp
        (continuous_const.prodMk continuous_id) }

theorem whittaker_realUpperRootDerivative_of_tendsto (c : ℝ)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (z : ℂ) (h : Theta β) (y : ℂˣ)
    (hd : Filter.Tendsto (fun t : ℝ => (t⁻¹ : ℂ) •
      (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((t : ℂ) * z))) h - h))
      (nhdsWithin 0 {0}ᶜ) (nhds (dPiRealUpperRoot β z h))) :
    whittakerValue β (dPiRealUpperRoot β z h) y =
      Complex.I * (c : ℂ) * (((y : ℂ) * z).re : ℂ) * whittakerValue β h y := by
  let L := whittakerCLM β y
  have hl := (L.continuous.tendsto _).comp hd
  have hs := (whittaker_upperRootOrbit_hasDerivAt c β hβ z h y).tendsto_slope
  have he : (fun t : ℝ => L ((t⁻¹ : ℂ) •
      (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((t : ℂ) * z))) h - h))) =
      slope (fun t : ℝ => whittakerValue β
        (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((t : ℂ) * z))) h) y) 0 := by
    funext t
    rw [L.map_smul]
    have hsub : L (imageAction β (Matrix.ProjGenLinGroup.mk
        (upperUnipotent ((t : ℂ) * z))) h - h) =
        L (imageAction β (Matrix.ProjGenLinGroup.mk
          (upperUnipotent ((t : ℂ) * z))) h) - L h := map_sub L.toLinearMap _ _
    rw [hsub]
    change (t⁻¹ : ℂ) • (whittakerValue β
      (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((t : ℂ) * z))) h) y -
      whittakerValue β h y) = (t - 0)⁻¹ • (whittakerValue β
      (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((t : ℂ) * z))) h) y -
      whittakerValue β (imageAction β (Matrix.ProjGenLinGroup.mk
        (upperUnipotent ((0 : ℂ) * z))) h) y)
    simp only [sub_zero, Complex.real_smul, Complex.ofReal_inv]
    congr 2
    change whittakerValue β h y = whittakerValue β
      (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((0 : ℂ) * z))) h) y
    rw [whittakerValue_upperUnipotent]
    simp [character]
  change Filter.Tendsto (fun t : ℝ => L ((t⁻¹ : ℂ) •
    (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent ((t : ℂ) * z))) h - h)))
    (nhdsWithin 0 {0}ᶜ) (nhds (L (dPiRealUpperRoot β z h))) at hl
  rw [he] at hl
  exact tendsto_nhds_unique hl hs

private theorem realUpperRootDerivative_hasDerivAt (β : ℂˣ) (z : ℂ)
    (h : Theta β) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => (h : PrincipalSeries negativeParameter)
      (g * upperUnipotent ((t : ℂ) * z)))
      (ambientRealUpperRootDerivative β z h g) 0 := by
  have hf := ((principalSeries_mem_iff negativeParameter
    (h : PrincipalSeries negativeParameter)).mp h.val.property).2
  have hM : ContDiff ℝ ∞ (fun t : ℝ =>
      (g : Mat) * ((1 : Mat) + t • !![0,z;0,0])) := by
    change ContDiff ℝ ∞ (fun t : ℝ => (fun i j =>
      ((g : Mat) * ((1 : Mat) + t • !![0,z;0,0])) i j : Fin 2 → Fin 2 → ℂ))
    rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]
    fun_prop
  have hm : ∀ t : ℝ, ((g : Mat) * ((1 : Mat) + t • !![0,z;0,0])).det ≠ 0 := by
    intro t
    rw [← unipotent_affine, ← Matrix.GeneralLinearGroup.coe_mul]
    exact Matrix.GeneralLinearGroup.det_ne_zero _
  have hc := hf.comp_contDiff hM hm
  have he : (fun t : ℝ => matrixFunction (h : PrincipalSeries negativeParameter)
      ((g : Mat) * ((1 : Mat) + t • !![0,z;0,0]))) =
      fun t : ℝ => (h : PrincipalSeries negativeParameter)
        (g * upperUnipotent ((t : ℂ) * z)) := by
    funext t
    rw [← unipotent_affine, ← Matrix.GeneralLinearGroup.coe_mul]
    unfold matrixFunction
    rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero _)]
    apply congrArg (h : PrincipalSeries negativeParameter)
    apply Units.ext
    rfl
  change ContDiff ℝ ∞ (fun t : ℝ => matrixFunction (h : PrincipalSeries negativeParameter)
    ((g : Mat) * ((1 : Mat) + t • !![0,z;0,0]))) at hc
  rw [he] at hc
  have hc' : ContDiff ℝ ∞ (fun t : ℝ => (h : PrincipalSeries negativeParameter)
    (g * upperUnipotent ((t : ℂ) * z))) := hc
  exact (hc'.differentiable (by simp) (0 : ℝ)).hasDerivAt

theorem whittaker_realUpperRootDerivative (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (z : ℂ) (h : Theta β) (y : ℂˣ) :
    whittakerValue β (dPiRealUpperRoot β z h) y =
      Complex.I * (c : ℂ) * (((y : ℂ) * z).re : ℂ) * whittakerValue β h y := by
  apply whittaker_realUpperRootDerivative_of_tendsto c β hβ z h y
  apply ThetaArchAngularChartSeminorms.tendsto_submodule_of_chartSeminorm
    negativeParameter (imageSubmodule β)
  exact KPCplxUpperRootSeminormDifferentiation.upperRoot_differenceQuotient_chartSeminorm_of_pointwise
    β h z (ambientRealUpperRootDerivative β z h)
    (realUpperRootDerivative_hasDerivAt β z h)

theorem whittaker_complexUpperRootDerivatives (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (h : Theta β) (y : ℂˣ) :
    whittakerValue β (dPiComplexUpperRoot β Z_plus h) y =
        (Complex.I * (c : ℂ) / 2) * (y : ℂ) * whittakerValue β h y ∧
    whittakerValue β (dPiComplexUpperRoot β Z_minus h) y =
        (Complex.I * (c : ℂ) / 2) * star (y : ℂ) * whittakerValue β h y := by
  simp only [dPiComplexUpperRoot, whittakerValue_add, whittakerValue_smul]
  rw [whittaker_realUpperRootDerivative c hc β hβ 1,
    whittaker_realUpperRootDerivative c hc β hβ Complex.I]
  simp only [Z_plus, Z_minus, E_R, E_I, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
    Complex.mul_I_re]
  constructor <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

theorem whittaker_vZero (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (y : ℂˣ) :
    whittakerValue β (vZero c β) y =
      ((radius y * besselKThird (c * radius y) : ℝ) : ℂ) := by
  rw [vZero, whittakerValue_smul]
  unfold whittakerValue
  rw [← intertwinerToImage_equivariant, thetaJacquetFunctional_intertwiner,
    jacquet_spherical_diagonal_eq_bessel c hc β hβ y]
  have hb : (besselCoefficient c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (besselCoefficient_pos c hc))
  simp only [Complex.ofReal_mul, radius]
  field_simp

theorem whittaker_vPlus (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (y : ℂˣ) :
    whittakerValue β (vPlus c β) y =
      ((radius y ^ 2 : ℝ) : ℂ) * omegaPlus y *
        (besselKThird (c * radius y) : ℂ) := by
  rw [vPlus, whittakerValue_smul,
    (whittaker_complexUpperRootDerivatives c hc β hβ (vZero c β) y).1,
    whittaker_vZero c hc β hβ y]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hr : (radius y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (Units.ne_zero y))
  simp only [omegaPlus, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

theorem whittaker_vMinus (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (y : ℂˣ) :
    whittakerValue β (vMinus c β) y =
      ((radius y ^ 2 : ℝ) : ℂ) * omegaMinus y *
        (besselKThird (c * radius y) : ℂ) := by
  rw [vMinus, whittakerValue_smul,
    (whittaker_complexUpperRootDerivatives c hc β hβ (vZero c β) y).2,
    whittaker_vZero c hc β hβ y]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hr : (radius y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (Units.ne_zero y))
  simp only [omegaMinus, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

theorem first_root_vectors_nonzero (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) :
    vZero c β ≠ 0 ∧ vPlus c β ≠ 0 ∧ vMinus c β ≠ 0 ∧
      dPiComplexUpperRoot β Z_plus (vZero c β) ≠ 0 ∧
      dPiComplexUpperRoot β Z_minus (vZero c β) ≠ 0 := by
  have hK : (besselKThird c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (besselKThird_pos c hc))
  have h0 : vZero c β ≠ 0 := by
    intro he
    have hv := whittaker_vZero c hc β hβ 1
    rw [he, whittakerValue_zero] at hv
    simp [radius] at hv
    exact hK hv.symm
  have hp : vPlus c β ≠ 0 := by
    intro he
    have hv := whittaker_vPlus c hc β hβ 1
    rw [he, whittakerValue_zero] at hv
    simp [radius, omegaPlus] at hv
    exact hK hv.symm
  have hm : vMinus c β ≠ 0 := by
    intro he
    have hv := whittaker_vMinus c hc β hβ 1
    rw [he, whittakerValue_zero] at hv
    simp [radius, omegaMinus] at hv
    exact hK hv.symm
  refine ⟨h0, hp, hm, ?_, ?_⟩
  · intro he
    apply hp
    simp [vPlus, he]
  · intro he
    apply hm
    simp [vMinus, he]

end DedekindZetaZeroFree.KPCplxRootDerivativeVectors

section

namespace DedekindZetaZeroFree.KPCplxRootDerivativeVectors

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPCplxJacquetFunctional KPCplxPlanarKernel KPCplxBessel

open scoped Matrix.Norms.Elementwise ContDiff
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

theorem vZero_spherical (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (k : compactSubgroup) :
    imageAction β k (vZero c β) = vZero c β := by
  rw [vZero, imageAction_smul, (spherical_image β).2 k]

end DedekindZetaZeroFree.KPCplxRootDerivativeVectors

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.RankOne.SmallNormDecay
section








section

noncomputable section

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPInterface.ActualFiniteOutputSteps
open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalJacquetImage
open KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (RingOfIntegers F))
variable (S : CanonicalFiniteInducingData F ζ hζ v) (P : Polarization S.heisenberg)
variable (μ : Measure (LocalField F v)) [μ.IsAddHaarMeasure]
variable (hμ : μ ((valuation (LocalField F v)).integer : Set (LocalField F v)) = 1)

private theorem residue_card : residueCardinality (LocalField F v) = v.asIdeal.absNorm := by
  let e : v.adicCompletionIntegers F ≃+* (valuation (LocalField F v)).integer := by
    letI : (Valued.v : Valuation (LocalField F v) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    have he := (Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv (Valued.v : Valuation (LocalField F v)
        (WithZero (Multiplicative ℤ))) (valuation (LocalField F v)))
    exact RingEquiv.restrict (RingEquiv.refl _) _ _ (fun x => by
      change x ∈ (Valued.v : Valuation (LocalField F v) (WithZero (Multiplicative ℤ))).valuationSubring ↔
        x ∈ (valuation (LocalField F v)).valuationSubring
      rw [he])
  let er := (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField v).trans
    (IsLocalRing.ResidueField.mapEquiv e)
  unfold residueCardinality
  rw [← Nat.card_congr er.toEquiv, Ideal.absNorm_apply]
  rfl

private theorem normalized_valuation (x : LocalField F v) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F v)
      (valuation (LocalField F v) x) = Valued.v x := by
  let ν : Valuation (LocalField F v) (WithZero (Multiplicative ℤ)) := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation _
  let e := (ValuativeRel.ValueGroupWithZero.orderMonoidIso ν).trans
    (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt ν)
  have hsame : e = IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F v) := by
    let f := e.symm.trans (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F v))
    have hf : f = OrderMonoidIso.refl _ := by
      have h := Subsingleton.elim (OrderMonoidIso.withZero.symm f)
        (OrderMonoidIso.refl (Multiplicative ℤ))
      have hh := congrArg OrderMonoidIso.withZero h
      exact (show f = OrderMonoidIso.withZero (OrderMonoidIso.refl (Multiplicative ℤ)) by simpa using hh).trans
        (by ext x; cases x <;> rfl)
    ext a
    have h := congrArg (fun k => k (e a)) hf
    simpa [f] using h.symm
  rw [← hsame]
  change Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt ν
    (ValuativeRel.ValueGroupWithZero.orderMonoidIso ν (valuation (LocalField F v) x)) = _
  rw [ValuativeRel.ValueGroupWithZero.orderMonoidIso_valuation_eq_restrict₀]
  exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
    (v.valuedAdicCompletion_surjective F) x

set_option maxHeartbeats 8000000 in
private theorem actual_relation (π : (LocalField F v)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (φ : actualCanonicalImageModule F ζ hζ v S P μ hμ) :
    actualCanonicalImageRepresentation F ζ hζ v S P μ hμ
      (KPPGLLocalCover.A F ζ hζ (Sum.inr v) (π ^ 3)) φ -
      (v.asIdeal.absNorm : ℂ)⁻¹ • φ ∈
        jacquetRelations S.borel (actualCanonicalImageRepresentation F ζ hζ v S P μ hμ) := by
  obtain ⟨e⟩ := actual_forward_image_jacquet_factor F ζ hζ v S P μ hμ
  let ρ := actualCanonicalImageRepresentation F ζ hζ v S P μ hμ
  let q := Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root S.borel))
  apply (Representation.Coinvariants.mk_eq_zero _).mp
  have hweight := (KPJacquetExceptionalFactorSeparation.exceptional_cube_weights S.borel P π
    (by rw [normalized_valuation]; exact hπ)).2
  have h := congrArg (fun f => f (q φ)) (e.toIntertwiningMap.isIntertwining' (S.borel.cubeLift π))
  change e (q (ρ (S.borel.torus (S.borel.cubeLift π)) φ)) =
    KPJacquetExceptionalFactorSeparation.factorMinus S.borel P (S.borel.cubeLift π) (e (q φ)) at h
  have hv := hweight (e (q φ))
  have hc := residue_card (F := F) v
  simp only [hc, zpow_neg_one] at hv
  have ht : (S.borel.torus (S.borel.cubeLift π) : ActualCover F ζ hζ v) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr v) (π ^ 3) :=
    (S.torus_full _).trans (S.cube_actual π)
  have hq : q (ρ (KPPGLLocalCover.A F ζ hζ (Sum.inr v) (π ^ 3)) φ) =
      (v.asIdeal.absNorm : ℂ)⁻¹ • q φ := by
    apply e.injective
    simpa only [map_smul, Representation.Equiv.toLinearEquiv_apply,
      Representation.Equiv.coe_toIntertwiningMap, ht] using h.trans hv
  have hz : q (ρ (KPPGLLocalCover.A F ζ hζ (Sum.inr v) (π ^ 3)) φ -
      (v.asIdeal.absNorm : ℂ)⁻¹ • φ) = 0 := by
    simp only [map_sub, map_smul, hq, sub_self]
  exact hz

private theorem actual_differences_eq :
    KPFiniteLocal.ordinaryDifferences (actualCanonicalImageRepresentation F ζ hζ v S P μ hμ)
      (show AddChar (LocalField F v) (ActualCover F ζ hζ v) from
        { toFun := KPPGLLocalCover.N F ζ hζ (Sum.inr v)
          map_zero_eq_one' := by simp [KPPGLLocalCover.N, KPStandardLocalRootLifts.N_zero]
          map_add_eq_mul' := KPPGLLocalCover.N_add F ζ hζ (Sum.inr v) }) =
      jacquetRelations S.borel (actualCanonicalImageRepresentation F ζ hζ v S P μ hμ) := by
  unfold KPFiniteLocal.ordinaryDifferences jacquetRelations Representation.Coinvariants.ker
  congr 1
  ext z
  have hroot (x : Multiplicative (LocalField F v)) :
      KPLocalJacquetImage.root S.borel x = KPPGLLocalCover.N F ζ hζ (Sum.inr v) x.toAdd :=
    (S.openCell P).upper_eq x.toAdd
  constructor
  · rintro ⟨x, φ, rfl⟩
    refine ⟨(Multiplicative.ofAdd x, φ), ?_⟩
    simp only [MonoidHom.comp_apply, hroot]
    rfl
  · rintro ⟨⟨x, φ⟩, rfl⟩
    refine ⟨x.toAdd, φ, ?_⟩
    simp only [MonoidHom.comp_apply, hroot]
    rfl

 def actualN : AddChar (LocalField F v) (ActualCover F ζ hζ v) where
  toFun := KPPGLLocalCover.N F ζ hζ (Sum.inr v)
  map_zero_eq_one' := by simp [KPPGLLocalCover.N, KPStandardLocalRootLifts.N_zero]
  map_add_eq_mul' := KPPGLLocalCover.N_add F ζ hζ (Sum.inr v)

set_option maxHeartbeats 8000000 in

theorem actual_small_norm_decay_canonical
    (ψ : ContinuousAddChar (LocalField F v))
    (ell : CanonicalSmoothModule (actualCanonicalImageModule F ζ hζ v S P μ hμ) →L[ℂ] ℂ)
    (hell : ell ∈ localWhittakerSpace (Multiplicative (LocalField F v))
      (CanonicalSmoothModule (actualCanonicalImageModule F ζ hζ v S P μ hμ))
      ((canonicalSmoothRepresentation (actualCanonicalImageRepresentation F ζ hζ v S P μ hμ)).comp
        (KPLocalJacquetImage.root S.borel)) ψ.toAddChar.toMonoidHom)
    (φ : CanonicalSmoothModule (actualCanonicalImageModule F ζ hζ v S P μ hμ))
    (δ : ℝ) (hδ : 0 < δ) (hδthird : δ < (1 / 3 : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : (LocalField F v)ˣ, 0 < ‖y.val‖ → ‖y.val‖ ≤ 1 →
      ‖ell (canonicalSmoothRepresentation (actualCanonicalImageRepresentation F ζ hζ v S P μ hμ)
        (KPPGLLocalCover.A F ζ hζ (Sum.inr v) y) φ)‖ ≤ B * Real.rpow ‖y.val‖ δ := by
  let ρ := canonicalSmoothRepresentation (actualCanonicalImageRepresentation F ζ hζ v S P μ hμ)
  let n := actualN ζ hζ v
  let a := KPPGLLocalCover.A F ζ hζ (Sum.inr v)
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer F
  have hpne : p ≠ 0 := by
    intro he
    rw [he, map_zero] at hp
    exact WithZero.coe_ne_zero hp.symm
  let π : (LocalField F v)ˣ := Units.mk0 (algebraMap F (LocalField F v) p)
    ((algebraMap F (LocalField F v)).injective.ne hpne)
  have hπ : Valued.v π.val = WithZero.exp (-1 : ℤ) := by
    change Valued.v (algebraMap F (v.adicCompletion F) p) = _
    exact (v.valuedAdicCompletion_eq_valuation' p).trans hp
  have hπnorm : ‖π.val‖ = (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [FinitePlace.norm_def,
      WithZeroMulInt.toNNReal_neg_apply _ (by simpa only [ne_eq, Valuation.zero_iff] using π.ne_zero),
      NNReal.coe_zpow, hπ, WithZero.log_exp]
    simp
  have hJ : ∀ η : CanonicalSmoothModule (actualCanonicalImageModule F ζ hζ v S P μ hμ),
      ((ρ (a (π ^ 3)) - (v.asIdeal.absNorm : ℂ)⁻¹ • LinearMap.id) *
        (ρ (a (π ^ 3)) - ((v.asIdeal.absNorm : ℂ) ^ 2)⁻¹ • LinearMap.id) : Module.End ℂ _) η ∈
      KPFiniteLocal.ordinaryDifferences ρ n := by
    intro η
    have he := actual_differences_eq ζ hζ v S P μ hμ
    change KPFiniteLocal.ordinaryDifferences ρ n = _ at he
    rw [he]
    exact actual_relation ζ hζ v S P μ hμ π hπ _
  let χ : AddChar (LocalField F v) Circle :=
    { toFun x := ⟨ψ.toAddChar x, mem_sphere_zero_iff_norm.mpr (ψ.unitary x)⟩
      map_zero_eq_one' := by apply Subtype.ext; exact ψ.toAddChar.map_zero_eq_one
      map_add_eq_mul' := by intro x y; apply Subtype.ext; exact ψ.toAddChar.map_add_eq_mul x y }
  have hn : Continuous n := by
    exact (KPPGLLocalCover.finite_lifts_continuous F ζ hζ v
      (KPAdelicCoverRestrictedProduct.depth F ζ hζ v)
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ v)).1
  have ha : Continuous a := by
    exact (KPPGLLocalCover.finite_lifts_continuous F ζ hζ v
      (KPAdelicCoverRestrictedProduct.depth F ζ hζ v)
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ v)).2.2
  have hconj : ∀ (y : (LocalField F v)ˣ) (x : LocalField F v),
      a y * n x = n (y.val * x) * a y := by
    intro y x
    have hh := (KPCorrectedBruhatLifts.quotient_upper_diagonal F ζ hζ (Sum.inr v) (y.val * x) y).symm
    rw [mul_div_cancel_left₀ x y.ne_zero] at hh
    exact hh
  have hcube : ∀ y : (LocalField F v)ˣ, a (y * π ^ 3) = a y * a (π ^ 3) := by
    intro y
    have hs : KPHilbert.B3 F ζ hζ (Sum.inr v) y (π ^ 3) = 1 := by
      exact ((KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.1 y π).2
    have hh := KPPGLLocalCover.A_mul F ζ hζ (Sum.inr v) y (π ^ 3)
    simp only [hs, one_pow, map_one, one_mul] at hh
    exact hh.symm
  exact KPFiniteLocal.generic_fixed_vector_small_norm v ρ
    (smoothRepresentation_orbit_isLocallyConstant _
      (actualCanonicalImage_smooth F ζ hζ v S P μ hμ)) n hn a ha hconj π hπnorm hcube hJ χ
    (ψ.continuous_toFun.subtype_mk _) ell.toLinearMap
    (fun x η => by
      have h := hell (Multiplicative.ofAdd x) η
      have hr := (S.openCell P).upper_eq x
      change ell (ρ (S.borel.upperRoot (Multiplicative.ofAdd x)) η) = _ at h
      rw [hr] at h
      exact h) φ δ hδ hδthird

end ActualFiniteOutputSteps
end KPInterface
end DedekindZetaZeroFree
end
end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LocalFieldBallInversion
section






noncomputable section
open scoped Classical nonZeroDivisors WithZero Pointwise ENNReal NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.Covolume

attribute [local instance] completionMeasurable completionBorel

private theorem integral_character_subgroup_eq_zero
    {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant]
    (H : AddSubgroup G) (χ : G → ℂ)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    (h : G) (hh : h ∈ H) (hn : χ h ≠ 1) :
    (∫ x, (if x ∈ H then χ x else 0) ∂μ) = 0 := by
  let f : G → ℂ := fun x => if x ∈ H then χ x else 0
  have hm (x : G) : h + x ∈ H ↔ x ∈ H := by
    constructor
    · intro hx
      have : -h + (h+x) ∈ H := H.add_mem (H.neg_mem hh) hx
      simpa only [neg_add_cancel_left] using this
    · intro hx
      exact H.add_mem hh hx
  have he (x : G) : f (h + x) = χ h * f x := by
    simp only [f, hm x, hχ, mul_ite, mul_zero]
  have hv := integral_add_left_eq_self f h (μ := μ)
  simp_rw [he] at hv
  rw [integral_const_mul] at hv
  have hv' : (χ h - 1) * (∫ x, f x ∂μ) = 0 := by
    rw [sub_mul, hv, one_mul, sub_self]
  have hf : (∫ x, f x ∂μ) = 0 :=
    (mul_eq_zero.mp hv').resolve_left (sub_ne_zero.mpr hn)
  exact hf

theorem integral_character_subgroup
    {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant]
    (H : AddSubgroup G) (hH : MeasurableSet (H : Set G)) (χ : G → ℂ)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    (∫ x, (if x ∈ H then χ x else 0) ∂μ) =
      if ∀ x ∈ H, χ x = 1 then (μ H).toReal else 0 := by
  by_cases ht : ∀ x ∈ H, χ x = 1
  · rw [if_pos ht]
    have he (x : G) : (if x ∈ H then χ x else 0) =
        (H : Set G).indicator (fun _ => (1 : ℂ)) x := by
      by_cases hx : x ∈ H
      · simp [hx, ht x hx]
      · simp [hx]
    simp_rw [he]
    rw [integral_indicator hH]
    simp [Measure.real]
  · rw [if_neg ht]
    push Not at ht
    obtain ⟨x, hx, hn⟩ := ht
    exact integral_character_subgroup_eq_zero μ H χ hχ x hx hn

theorem finite_scaled_ball_conductor
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : AddChar (v.adicCompletion F) Circle)
    (hconductor : ∀ y, (∀ z : v.adicCompletion F, ‖z‖ ≤ 1 → e (z * y) = 1) ↔
      ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v)
    (a : v.adicCompletion F) (ha : a ≠ 0) (y : v.adicCompletion F) :
    (∀ z : v.adicCompletion F, ‖z‖ ≤ ‖a‖ → e (z * y) = 1) ↔
      ‖a‖ * ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v := by
  rw [← norm_mul, ← hconductor (a * y)]
  constructor
  · intro h z hz
    rw [← mul_assoc]
    exact h (z * a) (by rw [norm_mul]; nlinarith [norm_nonneg a])
  · intro h z hz
    have hza : ‖z / a‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr ha)).mpr hz
    have hh := h (z / a) hza
    simpa only [← mul_assoc, div_mul_cancel₀ z ha] using hh

theorem finite_scaled_ball_fourier
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : AddChar (v.adicCompletion F) Circle)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hconductor : ∀ y, (∀ z : v.adicCompletion F, ‖z‖ ≤ 1 → e (z * y) = 1) ↔
      ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v)
    (a : v.adicCompletion F) (ha : a ≠ 0) (y : v.adicCompletion F) :
    (∫ z, (if ‖z‖ ≤ ‖a‖ then (1 : ℂ) else 0) * (e (-z * y) : ℂ) ∂μ) =
      if ‖a‖ * ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v then
        ((μ {z | ‖z‖ ≤ ‖a‖}).toReal : ℂ) else 0 := by
  let H : AddSubgroup (v.adicCompletion F) :=
    { carrier := {z | ‖z‖ ≤ ‖a‖}
      zero_mem' := by simpa using norm_nonneg a
      add_mem' := fun hx hz => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hz)
      neg_mem' := fun hx => by simpa using hx }
  let χ : v.adicCompletion F → ℂ := fun z => (e (-z * y) : ℂ)
  have hχ (b c : v.adicCompletion F) : χ (b + c) = χ b * χ c := by
    dsimp [χ]
    rw [neg_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hH : MeasurableSet (H : Set (v.adicCompletion F)) :=
    isClosed_le continuous_norm continuous_const |>.measurableSet
  have hc : (∀ z ∈ H, χ z = 1) ↔
      ‖a‖ * ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v := by
    change (∀ z, ‖z‖ ≤ ‖a‖ → (e (-z * y) : ℂ) = 1) ↔ _
    simpa only [neg_mul, mul_neg, Circle.coe_eq_one, norm_neg] using
      finite_scaled_ball_conductor F v e hconductor a ha (-y)
  have hf (z : v.adicCompletion F) :
      (if ‖z‖ ≤ ‖a‖ then (1 : ℂ) else 0) * (e (-z * y) : ℂ) =
      if z ∈ H then χ z else 0 := by
    change _ = if ‖z‖ ≤ ‖a‖ then (e (-z * y) : ℂ) else 0
    simp only [ite_mul, one_mul, zero_mul]
  simp_rw [hf]
  rw [integral_character_subgroup μ H hH χ hχ, hc]
  split_ifs <;> simp [H]

theorem finite_translated_ball_fourier
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : AddChar (v.adicCompletion F) Circle)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hconductor : ∀ y, (∀ z : v.adicCompletion F, ‖z‖ ≤ 1 → e (z * y) = 1) ↔
      ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v)
    (a : v.adicCompletion F) (ha : a ≠ 0) (b y : v.adicCompletion F) :
    (∫ z, (if ‖z - b‖ ≤ ‖a‖ then (1 : ℂ) else 0) * (e (-z * y) : ℂ) ∂μ) =
      (e (-b * y) : ℂ) *
        (if ‖a‖ * ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v then
          ((μ {z | ‖z‖ ≤ ‖a‖}).toReal : ℂ) else 0) := by
  let f : v.adicCompletion F → ℂ := fun z =>
    (if ‖z - b‖ ≤ ‖a‖ then (1 : ℂ) else 0) * (e (-z * y) : ℂ)
  have hf (z : v.adicCompletion F) : f (b + z) =
      (e (-b * y) : ℂ) *
        ((if ‖z‖ ≤ ‖a‖ then (1 : ℂ) else 0) * (e (-z * y) : ℂ)) := by
    dsimp [f]
    rw [add_sub_cancel_left, neg_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hi := integral_add_left_eq_self f b (μ := μ)
  rw [← hi]
  simp_rw [hf]
  rw [integral_const_mul, finite_scaled_ball_fourier F v e μ hconductor a ha y]

end DedekindZetaZeroFree.PoissonS.Covolume

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.SIntegers.FundamentalDomainScaling
section







section

noncomputable section
open scoped Classical nonZeroDivisors ENNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.Covolume

attribute [local instance] completionMeasurable completionBorel

namespace DilationArch

variable (F : Type) [Field F] [NumberField F]

theorem fieldModule_eq (a : F) :
    PoissonArch.fieldModule F a = ∏ v : InfinitePlace F, v a ^ v.mult := by
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  unfold PoissonArch.fieldModule
  congr 1
  · apply Fintype.prod_congr
    intro v
    simp only [InfinitePlace.mult_isReal, pow_one]
    simpa only [mixedEmbedding.mixedEmbedding_apply_isReal, Real.norm_eq_abs] using
      InfinitePlace.norm_embedding_of_isReal v.property a
  · apply Fintype.prod_congr
    intro v
    simp only [InfinitePlace.mult_isComplex, mixedEmbedding.mixedEmbedding_apply_isComplex,
      Complex.normSq_eq_norm_sq, InfinitePlace.norm_embedding_eq]

end DilationArch

def fieldDilation (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (a : Fˣ) :
    Space F S ≃ₜ+ Space F S where
  toFun x := (PoissonArch.fieldMul F (a : F) x.1,
    fun v => FinitePlace.embedding v.val (a : F) * x.2 v)
  invFun x := (PoissonArch.fieldMul F ((a⁻¹ : Fˣ) : F) x.1,
    fun v => FinitePlace.embedding v.val ((a⁻¹ : Fˣ) : F) * x.2 v)
  left_inv x := by
    apply Prod.ext
    · simp only [PoissonArch.fieldMul, ContinuousLinearEquiv.apply_symm_apply,
        ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul,
        ContinuousLinearEquiv.symm_apply_apply]
    · funext v
      simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul,
        ContinuousLinearEquiv.symm_apply_apply]
  right_inv x := by
    apply Prod.ext
    · simp only [PoissonArch.fieldMul, ContinuousLinearEquiv.apply_symm_apply,
        ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul,
        ContinuousLinearEquiv.symm_apply_apply]
    · funext v
      simp only [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul,
        ContinuousLinearEquiv.symm_apply_apply]
  map_add' x y := by
    apply Prod.ext
    · simp [PoissonArch.fieldMul, mul_add]
    · funext v
      simp only [Prod.snd_add, Pi.add_apply, mul_add]
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (mixedEmbedding.euclidean.toMixed F).symm.continuous.comp
        (continuous_const.mul ((mixedEmbedding.euclidean.toMixed F).continuous.comp continuous_fst))
    · apply continuous_pi
      intro v
      exact continuous_const.mul ((continuous_apply v).comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (mixedEmbedding.euclidean.toMixed F).symm.continuous.comp
        (continuous_const.mul ((mixedEmbedding.euclidean.toMixed F).continuous.comp continuous_fst))
    · apply continuous_pi
      intro v
      exact continuous_const.mul ((continuous_apply v).comp continuous_snd)

theorem fieldDilation_diagonal (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (a : Fˣ) (x : F) :
    fieldDilation F S a (diagonalHom F S x) = diagonalHom F S ((a : F) * x) := by
  apply Prod.ext
  · simp [fieldDilation, diagonalHom, PoissonArch.fieldMul]
  · funext v
    simp [fieldDilation, diagonalHom, PoissonFinite.diagonal]

end DedekindZetaZeroFree.PoissonS.Covolume

end

end

section

noncomputable section
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.Covolume

attribute [local instance] completionMeasurable completionBorel

end DedekindZetaZeroFree.PoissonS.Covolume

end

end

section

noncomputable section
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.Covolume

attribute [local instance] completionMeasurable completionBorel

end DedekindZetaZeroFree.PoissonS.Covolume

end

end

section

noncomputable section
open scoped Classical nonZeroDivisors SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree
namespace PoissonS

variable (F : Type) [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

abbrev Space (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  PoissonArch.Space F × PoissonFinite.Space F S

def diagonalHom (S : Finset (HeightOneSpectrum (RingOfIntegers F))) : F →+ Space F S where
  toFun m := ((NumberField.mixedEmbedding.euclidean.toMixed F).symm
    (NumberField.mixedEmbedding F m), PoissonFinite.diagonal F S m)
  map_zero' := by
    apply Prod.ext
    · simp
    · funext v
      exact map_zero (NumberField.FinitePlace.embedding v.val)
  map_add' m n := by
    ext
    · simp
    · simp [PoissonFinite.diagonal]

def lattice (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (a : F) :
    AddSubgroup (Space F S) :=
  AddSubgroup.map ((diagonalHom F S).comp
    { toFun := fun m : F => a * m
      map_zero' := mul_zero a
      map_add' := fun m n => mul_add a m n })
    ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F).toSubring.toAddSubgroup

def differentExponent (v : HeightOneSpectrum (RingOfIntegers F)) : ℤ :=
  FractionalIdeal.count F v (FractionalIdeal.coeIdeal (differentIdeal ℤ (RingOfIntegers F)))

def integerVolume (v : HeightOneSpectrum (RingOfIntegers F)) : ℝ :=
  ((v.asIdeal.absNorm : ℝ) ^ differentExponent F v).sqrt⁻¹

def ContainsDifferent (S : Finset (HeightOneSpectrum (RingOfIntegers F))) : Prop :=
  ∀ v, v.asIdeal ∣ differentIdeal ℤ (RingOfIntegers F) → v ∈ S

def productModule (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (a : F) : ℝ :=
  (∏ v : InfinitePlace F, v a ^ v.mult) * ∏ v ∈ S, FinitePlace.mk v a

def productMeasure (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (μ : (v : S) → Measure (v.val.adicCompletion F)) : Measure (Space F S) :=
  (PoissonArch.traceMeasure F).prod (Measure.pi μ)

def LocalNormalization (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (μ : (v : S) → Measure (v.val.adicCompletion F)) : Prop :=
  ∀ v, μ v {x | ‖x‖ ≤ 1} = ENNReal.ofReal (integerVolume F v.val)

theorem localMeasure_sigmaFinite
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ)
    (v : S) : SigmaFinite (μ v) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let t : F → Set (v.val.adicCompletion F) :=
    fun a => {x | ‖x - algebraMap F _ a‖ ≤ 1}
  apply Measure.sigmaFinite_of_countable (Set.countable_range t)
  · rintro s ⟨a, rfl⟩
    have ht : t a = (fun x => -algebraMap F (v.val.adicCompletion F) a + x) ⁻¹'
        {x | ‖x‖ ≤ 1} := by
      ext x
      simp only [t, Set.mem_setOf_eq, Set.mem_preimage, sub_eq_neg_add]
    rw [ht, measure_preimage_add, hnorm v]
    exact ENNReal.ofReal_lt_top
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a, ha⟩ := (v.val.denseRange_algebraMap F).exists_dist_lt x
      (show (0 : ℝ) < 1 by norm_num)
    apply Set.mem_sUnion.mpr
    refine ⟨t a, Set.mem_range_self a, ?_⟩
    simpa only [t, Set.mem_setOf_eq, dist_eq_norm, norm_sub_rev] using ha.le

def fourierIntegral (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    (f : Space F S → ℂ) (y : Space F S) : ℂ :=
  ∫ x, f x *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
    ∏ v : S, (e v (-x.2 v * y.2 v) : ℂ) ∂productMeasure F S μ

theorem fourierIntegral_tensor_factorization
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ)
    (fArch : PoissonArch.Space F → ℂ)
    (φ : (v : S) → v.val.adicCompletion F → ℂ) (y : Space F S) :
    fourierIntegral F S e μ (fun z => fArch z.1 * ∏ v : S, φ v (z.2 v)) y =
      PoissonArch.traceFourier F fArch y.1 *
        ∏ v : S, ∫ z, φ v z * (e v (-z * y.2 v) : ℂ) ∂μ v := by
  letI : ∀ v : S, SigmaFinite (μ v) := localMeasure_sigmaFinite F S μ hnorm
  haveI : SFinite (PoissonArch.traceMeasure F) := by
    unfold PoissonArch.traceMeasure
    infer_instance
  unfold fourierIntegral productMeasure
  have hfun : (fun x : Space F S =>
      (fArch x.1 * ∏ v : S, φ v (x.2 v)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
        ∏ v : S, (e v (-x.2 v * y.2 v) : ℂ)) =
      fun x => (fArch x.1 *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F x.1 y.1 : ℂ))) *
        (∏ v : S, φ v (x.2 v) * (e v (-x.2 v * y.2 v) : ℂ)) := by
    funext x
    rw [Finset.prod_mul_distrib]
    ring
  rw [hfun]
  have hi := integral_prod_mul
    (μ := PoissonArch.traceMeasure F) (ν := Measure.pi μ)
    (fun z => fArch z * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F z y.1 : ℂ)))
    (fun z : PoissonFinite.Space F S => ∏ v : S, φ v (z v) * (e v (-z v * y.2 v) : ℂ))
  have hj := integral_fintype_prod_eq_prod (μ := μ)
    (fun (v : S) z => φ v z * (e v (-z * y.2 v) : ℂ))
  exact hi.trans (congrArg (fun c => PoissonArch.traceFourier F fArch y.1 * c) hj)

def TraceConductor (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle) : Prop :=
  ∀ v y, (∀ x : v.val.adicCompletion F, ‖x‖ ≤ 1 → e v (x * y) = 1) ↔
    ‖y‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ differentExponent F v.val

end PoissonS
end DedekindZetaZeroFree

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.DifferentDiscriminantNormalization
section






noncomputable section
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.BallMeasureBalance

theorem prod_sqrt_absNorm_pow_differentExponent (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (hS : PoissonS.ContainsDifferent F S) :
    ∏ v : S, ((v.val.asIdeal.absNorm : ℝ) ^ PoissonS.differentExponent F v.val).sqrt =
      Real.sqrt |(NumberField.discr F : ℝ)| := by
  have hD : differentIdeal ℤ (RingOfIntegers F) ≠ 0 := differentIdeal_ne_bot
  have hd : ∀ v, v ∉ S → differentExponent F v = 0 := by
    intro v hv
    rw [differentExponent, FractionalIdeal.count_coe F v hD]
    norm_cast
    by_contra hc
    exact hv (hS v ((Associates.count_ne_zero_iff_dvd hD v.irreducible).mp hc))
  have hfactor : (∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal) ^
      differentExponent F v.val) =
      (FractionalIdeal.coeIdeal (differentIdeal ℤ (RingOfIntegers F)) :
        FractionalIdeal (RingOfIntegers F)⁰ F) := by
    rw [show (∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal :
      FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v.val) =
      ∏ v ∈ S, (FractionalIdeal.coeIdeal v.asIdeal :
      FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v from
      Finset.prod_coe_sort S (fun v => (FractionalIdeal.coeIdeal v.asIdeal :
        FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v)]
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := F)
      (FractionalIdeal.coeIdeal_ne_zero.mpr hD)]
    symm
    apply finprod_eq_finsetProd_of_mulSupport_subset
    intro v hv
    by_contra h
    exact hv (by change (_ : FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v = 1; rw [hd v h, zpow_zero])
  have hnorm := congrArg (fun I : FractionalIdeal (RingOfIntegers F)⁰ F =>
    (FractionalIdeal.absNorm I : ℝ)) hfactor
  simp only [map_prod, map_zpow₀, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast] at hnorm
  rw [NumberField.absNorm_differentIdeal F, Nat.cast_natAbs, Int.cast_abs] at hnorm
  rw [← Real.sqrt_prod (s := Finset.univ)]
  · exact congrArg Real.sqrt hnorm
  · intro v hv
    exact le_of_lt (zpow_pos (by exact_mod_cast
      (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v.val))) _)

end DedekindZetaZeroFree.PoissonS.BallMeasureBalance

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LogarithmicLatticeDomainSymmetries
section






noncomputable section

open scoped NumberField Pointwise
open MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]

theorem topLogDomainIntegral_translation (ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥)
    (f : RayCoset.logHyperplane F → ℂ)
    (hperiodic : ∀ (γ : RayCoset.rayUnitLogLattice F ⊤)
      (h : RayCoset.logHyperplane F), f (h + (γ : RayCoset.logHyperplane F)) = f h) :
    ∀ d : RayCoset.logHyperplane F,
      (∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ ht, f (h + d)
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ ht, f h
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F := by
  intro d
  letI := RayCoset.isZLattice_rayUnitLogLattice F ⊤ ht
  letI : VAddInvariantMeasure (RayCoset.rayUnitLogLattice F ⊤)
      (RayCoset.logHyperplane F)
      (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) :=
    ⟨fun g s hs => (measurePreserving_add_left
      (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F)
      (g : RayCoset.logHyperplane F)).measure_preimage hs.nullMeasurableSet⟩
  have hf : ∀ (γ : RayCoset.rayUnitLogLattice F ⊤) h, f (γ +ᵥ h) = f h := by
    intro γ h
    change f ((γ : RayCoset.logHyperplane F) + h) = f h
    rw [add_comm]
    exact hperiodic γ h
  have hQ := RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain F ⊤ ht
  have hd := hQ.vadd_of_comm d
  have hi := (measurePreserving_add_left
    (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) d).setIntegral_image_emb
    (MeasurableEquiv.addLeft d).measurableEmbedding f (RayCoset.rayUnitHalfOpenDomain F ⊤ ht)
  have hi' : (∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ ht, f (h + d)
      ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) =
      ∫ h in d +ᵥ RayCoset.rayUnitHalfOpenDomain F ⊤ ht, f h
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F := by
    simpa only [← Set.image_vadd, vadd_eq_add, add_comm] using hi.symm
  exact hi'.trans (hd.setIntegral_eq hQ hf)

theorem topLogDomainIntegral_reflection (ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥)
    (f : RayCoset.logHyperplane F → ℂ)
    (hperiodic : ∀ (γ : RayCoset.rayUnitLogLattice F ⊤)
      (h : RayCoset.logHyperplane F), f (h + (γ : RayCoset.logHyperplane F)) = f h) :
    (∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ ht, f (-h)
      ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) =
    ∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ ht, f h
      ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F := by
  letI := RayCoset.isZLattice_rayUnitLogLattice F ⊤ ht
  letI : VAddInvariantMeasure (RayCoset.rayUnitLogLattice F ⊤)
      (RayCoset.logHyperplane F)
      (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) :=
    ⟨fun g s hs => (measurePreserving_add_left
      (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F)
      (g : RayCoset.logHyperplane F)).measure_preimage hs.nullMeasurableSet⟩
  have hf : ∀ (γ : RayCoset.rayUnitLogLattice F ⊤) h, f (γ +ᵥ h) = f h := by
    intro γ h
    change f ((γ : RayCoset.logHyperplane F) + h) = f h
    rw [add_comm]
    exact hperiodic γ h
  let e : RayCoset.logHyperplane F ≃ᵐ RayCoset.logHyperplane F :=
    MeasurableEquiv.neg _
  have he : MeasurePreserving e
      (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F)
      (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) :=
    Measure.measurePreserving_neg _
  have hQ := RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain F ⊤ ht
  have hN : IsAddFundamentalDomain (RayCoset.rayUnitLogLattice F ⊤)
      (e '' RayCoset.rayUnitHalfOpenDomain F ⊤ ht)
      (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) := by
    apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.neg _) ?_
    · exact (Measure.measurePreserving_neg
        (DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F)).quasiMeasurePreserving
    · intro γ h
      change -(-(γ : RayCoset.logHyperplane F) + h) =
        (γ : RayCoset.logHyperplane F) + -h
      simp [add_comm]
  calc
    _ = ∫ h in e '' RayCoset.rayUnitHalfOpenDomain F ⊤ ht, f h
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F :=
      (he.setIntegral_image_emb e.measurableEmbedding f
        (RayCoset.rayUnitHalfOpenDomain F ⊤ ht)).symm
    _ = _ := hN.setIntegral_eq hQ hf

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FractionalIdealComplexLattice
section






noncomputable section
open scoped Classical Matrix
namespace DedekindZetaZeroFree.FiniteAdelicParabolicExtension

 def mixedChart (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) :
    NumberField.mixedEmbedding.mixedSpace F ≃ₗ[ℝ] KPCuspChart.Horizontal F := by
  letI : IsEmpty {w : NumberField.InfinitePlace F // w.IsReal} :=
    Fintype.card_eq_zero_iff.mp hF
  let e := Fintype.equivFin {w : NumberField.InfinitePlace F // w.IsComplex}
  exact
    { toFun := fun x i => x.2 (e.symm i)
      invFun := fun x => (0, fun w => x (e w))
      left_inv := by
        intro x
        apply Prod.ext
        · ext w; exact isEmptyElim w
        · ext w; simp
      right_inv := by intro x; ext i; simp
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }

private theorem mixedChart_embedding (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (x : F) :
    mixedChart F hF (NumberField.mixedEmbedding F x) = KPCuspChart.embedding F x := by
  ext i
  simp [mixedChart, KPCuspChart.embedding, KPCusp.complexPlace]

theorem fractionalIdeal_complexPlace_lattice
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
    (hJ : J ≠ 0) :
    ∃ hd : DiscreteTopology
      (KPCuspChart.translationLattice F
        (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup).toIntSubmodule,
      letI := hd
      IsZLattice ℝ
        (KPCuspChart.translationLattice F
          (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup).toIntSubmodule := by
  let u : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)ˣ :=
    Units.mk0 J hJ
  let e := (mixedChart F hF).toContinuousLinearEquiv
  have heq : (KPCuspChart.translationLattice F
        (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup).toIntSubmodule =
      ZLattice.comap ℝ (NumberField.mixedEmbedding.idealLattice F u)
        e.symm.toLinearMap := by
    ext x
    change x ∈ (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup.map
        (KPCuspChart.embedding F) ↔
      e.symm x ∈ NumberField.mixedEmbedding.idealLattice F u
    rw [NumberField.mixedEmbedding.mem_idealLattice]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      apply e.injective
      simpa [e] using mixedChart_embedding F hF y
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      have hh := congrArg e he
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (mixedChart_embedding F hF y).symm.trans hh
  rw [heq]
  exact ⟨inferInstance, inferInstance⟩

end DedekindZetaZeroFree.FiniteAdelicParabolicExtension

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.IdealCuspTranslations
section







noncomputable section
open scoped Matrix Pointwise
namespace DedekindZetaZeroFree.FiniteAdelicParabolicExtension.TranslationRaw
noncomputable section
variable (F : Type*) [Field F] [NumberField F]
local notation "R" => NumberField.RingOfIntegers F
local notation "FI" => FractionalIdeal (nonZeroDivisors R) F
theorem preserves_iff (I : FI) (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    A ∈ MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F)
      (KPFiniteAdelicLatticeStabilizers.idealVectors F I) ↔
    ∀ V : Matrix (Fin 2) (Fin 1) F, V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I ↔
      A • V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I := by
  rw [MulAction.mem_stabilizer_iff, Set.ext_iff]
  simp only [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h V
    simpa using (h (A • V))
  · intro h V
    simpa using (h (A⁻¹ • V))
theorem entries_of_preserves (I : FI) (hI : I ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ∀ V : Matrix (Fin 2) (Fin 1) F, V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I →
      A • V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I) :
    A 0 0 ∈ (1 : FI) ∧ A 0 1 ∈ I⁻¹ ∧ A 1 0 ∈ I ∧ A 1 1 ∈ (1 : FI) := by
  have h1 := hA !![1; 0] (by simp [KPFiniteAdelicLatticeStabilizers.idealVectors, FractionalIdeal.zero_mem])
  change (∃ r : R, algebraMap R F r = (A • !![1; 0]) 0 0) ∧
    (A • !![1; 0]) 1 0 ∈ I at h1
  simp [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply, Fin.sum_univ_two] at h1
  refine ⟨(FractionalIdeal.mem_one_iff _).mpr h1.1, ?_, h1.2, ?_⟩
  · rw [FractionalIdeal.mem_inv_iff hI]
    intro y hy
    have h := hA !![0; y] (by simp [KPFiniteAdelicLatticeStabilizers.idealVectors, hy])
    change (∃ r : R, algebraMap R F r = (A • !![0; y]) 0 0) ∧ _ at h
    apply (FractionalIdeal.mem_one_iff _).mpr
    simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply, Fin.sum_univ_two] using h.1
  · have hd : A 1 1 ∈ I / I := by
      rw [FractionalIdeal.mem_div_iff_of_ne_zero hI]
      intro y hy
      have h := hA !![0; y] (by simp [KPFiniteAdelicLatticeStabilizers.idealVectors, hy])
      change _ ∧ (A • !![0; y]) 1 0 ∈ I at h
      simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply, Fin.sum_univ_two] using h.2
    simpa [div_self hI] using hd
private theorem det_mem_one_of_preserves (I : FI) (hI : I ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ∀ V : Matrix (Fin 2) (Fin 1) F, V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I →
      A • V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I) :
    ((A : Matrix (Fin 2) (Fin 2) F).det) ∈ (1 : FI) := by
  obtain ⟨ha, hb, hc, hd⟩ := entries_of_preserves F I hI A hA
  rw [Matrix.det_fin_two]
  exact (1 : FI).val.sub_mem (by simpa using FractionalIdeal.mul_mem_mul ha hd)
    ((FractionalIdeal.mem_inv_iff hI).mp hb _ hc)
theorem scalar_unit_of_square_integral (u : Fˣ)
    (hu : (u : F)^2 ∈ (1 : FI)) (hui : ((u⁻¹ : Fˣ) : F)^2 ∈ (1 : FI)) :
    ∃ v : Rˣ, Units.map (algebraMap R F).toMonoidHom v = u := by
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff _).mp hui
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by norm_num : 0 < 2) (hr ▸ isIntegral_algebraMap)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by norm_num : 0 < 2) (hs ▸ isIntegral_algebraMap)
  have hxy : x * y = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul, map_one, hx, hy, Units.mul_inv]
  refine ⟨⟨x, y, hxy, by simpa [mul_comm] using hxy⟩, ?_⟩
  apply Units.ext
  exact hx
private theorem scalar_preserves (I : FI) (v : Rˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (algebraMap R F).toMonoidHom v) ∈
      MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F)
        (KPFiniteAdelicLatticeStabilizers.idealVectors F I) := by
  let scalar (w : Rˣ) := Matrix.GeneralLinearGroup.scalar (Fin 2)
    (Units.map (algebraMap R F).toMonoidHom w)
  have hf : ∀ (w : Rˣ) (V : Matrix (Fin 2) (Fin 1) F),
      V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I →
      scalar w • V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I := by
    intro w V hV
    obtain ⟨⟨r, hr⟩, hV⟩ := hV
    change (∃ r : R, algebraMap R F r = (scalar w • V) 0 0) ∧
      (scalar w • V) 1 0 ∈ I
    have he : ∀ i, (scalar w • V) i 0 = algebraMap R F (w : R) * V i 0 := by
      intro i
      simp [scalar, Matrix.GeneralLinearGroup.smul_def, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
    rw [he 0, he 1]
    refine ⟨⟨(w : R) * r, by rw [map_mul, hr]⟩, ?_⟩
    exact I.val.smul_mem (w : R) hV
  apply (preserves_iff F I _).mpr
  intro V
  constructor
  · exact hf v V
  · intro h
    have hh := hf v⁻¹ (scalar v • V) h
    have he : scalar v⁻¹ = (scalar v)⁻¹ := by simp [scalar]
    simpa [he] using hh

theorem determinant_one_projective_iff (I : FI) (hI : I ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hd : (A : Matrix (Fin 2) (Fin 2) F).det = 1) :
    Matrix.ProjGenLinGroup.mk A ∈ KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I ↔
      A ∈ MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F)
        (KPFiniteAdelicLatticeStabilizers.idealVectors F I) := by
  constructor
  · intro h
    obtain ⟨C, hC, he⟩ := Subgroup.mem_map.mp h
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he.symm
    have hdet := det_mem_one_of_preserves F I hI C
      (fun V hV => ((preserves_iff F I C).mp hC V).mp hV)
    have hdeti := det_mem_one_of_preserves F I hI C⁻¹
      (fun V hV => ((preserves_iff F I C⁻¹).mp
        ((MulAction.stabilizer _ _).inv_mem hC) V).mp hV)
    have hdC : (C : Matrix (Fin 2) (Fin 2) F).det = (u : F)^2 := by
      rw [← hu]
      simp [Matrix.det_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.det_fin_two, hd]
    have hdCi : (↑(C⁻¹) : Matrix (Fin 2) (Fin 2) F).det = ((u⁻¹ : Fˣ) : F)^2 := by
      have hh := congrArg (fun X : Matrix.GeneralLinearGroup (Fin 2) F =>
        ((Matrix.GeneralLinearGroup.det X) : F)) (congrArg Inv.inv hu)
      simpa [map_mul, map_inv, Matrix.GeneralLinearGroup.det_scalar,
        Matrix.GeneralLinearGroup.val_det_apply, hd, Fintype.card_fin] using hh.symm
    obtain ⟨v, hv⟩ := scalar_unit_of_square_integral F u
      (hdC ▸ hdet) (hdCi ▸ (show (↑(C⁻¹) : Matrix (Fin 2) (Fin 2) F).det ∈ (1 : FI) from hdeti))
    have hs := scalar_preserves F I v
    rw [hv] at hs
    have ha := (MulAction.stabilizer _ _).mul_mem hC
      ((MulAction.stabilizer _ _).inv_mem hs)
    simpa [← hu] using ha
  · intro h
    exact Subgroup.mem_map.mpr ⟨A, h, rfl⟩
theorem preserves_of_entries (I : FI) (hI : I ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) F)
    (ha : A 0 0 ∈ (1 : FI)) (hb : A 0 1 ∈ I⁻¹)
    (hc : A 1 0 ∈ I) (hd : A 1 1 ∈ (1 : FI)) :
    ∀ V : Matrix (Fin 2) (Fin 1) F, V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I →
      A * V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I := by
  intro V hV
  obtain ⟨⟨r, hr⟩, hV⟩ := hV
  change (∃ s : R, algebraMap R F s = (A * V) 0 0) ∧ (A * V) 1 0 ∈ I
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · apply (FractionalIdeal.mem_one_iff _).mp
    apply (1 : FI).val.add_mem
    · rw [← hr, mul_comm, ← Algebra.smul_def]
      exact (1 : FI).val.smul_mem r ha
    · exact (FractionalIdeal.mem_inv_iff hI).mp hb _ hV
  · apply I.val.add_mem
    · rw [← hr, mul_comm, ← Algebra.smul_def]
      exact I.val.smul_mem r hc
    · obtain ⟨d, hdm⟩ := (FractionalIdeal.mem_one_iff _).mp hd
      rw [← hdm, ← Algebra.smul_def]
      exact I.val.smul_mem d hV
theorem determinant_one_stabilizer_iff_entries (I : FI) (hI : I ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hdet : (A : Matrix (Fin 2) (Fin 2) F).det = 1) :
    A ∈ MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F)
      (KPFiniteAdelicLatticeStabilizers.idealVectors F I) ↔
    A 0 0 ∈ (1 : FI) ∧ A 0 1 ∈ I⁻¹ ∧ A 1 0 ∈ I ∧ A 1 1 ∈ (1 : FI) := by
  constructor
  · intro h
    exact entries_of_preserves F I hI A
      (fun V hV => ((preserves_iff F I A).mp h V).mp hV)
  · rintro ⟨ha, hb, hc, hd⟩
    have hf := preserves_of_entries F I hI (A : Matrix (Fin 2) (Fin 2) F) ha hb hc hd
    have hinv : (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) F) =
        !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      rw [Matrix.inv_def, hdet]
      rw [Matrix.adjugate_fin_two]
      simp
    have hi : ∀ V : Matrix (Fin 2) (Fin 1) F,
        V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I →
          A⁻¹ • V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I := by
      change ∀ V, V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I →
        (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) F) * V ∈ KPFiniteAdelicLatticeStabilizers.idealVectors F I
      apply preserves_of_entries F I hI
      · simpa [hinv] using hd
      · rw [hinv]; exact I⁻¹.val.neg_mem hb
      · rw [hinv]; exact I.val.neg_mem hc
      · simpa [hinv] using ha
    apply (preserves_iff F I A).mpr
    intro V
    constructor
    · exact hf V
    · intro h
      simpa only [inv_smul_smul] using hi (A • V) h
 def constraints (K : Fin 4 → FI) (c : Fin 4 → F) : Submodule R F where
  carrier := {x | ∀ i, x * c i ∈ K i}
  zero_mem' := by intro i; simpa using (K i).zero_mem
  add_mem' := by intro x y hx hy i; simpa [add_mul] using (K i).val.add_mem (hx i) (hy i)
  smul_mem' := by intro r x hx i; simpa [Algebra.smul_def, mul_assoc] using (K i).val.smul_mem r (hx i)
 def coeffModule (K : FI) (c : F) : Submodule R F where
  carrier := {x : F | x*c ∈ K}
  zero_mem' := by simpa using K.zero_mem
  add_mem' := by intro x y hx hy; simpa [add_mul] using K.val.add_mem hx hy
  smul_mem' := by intro r x hx; simpa [Algebra.smul_def, mul_assoc] using K.val.smul_mem r hx
private theorem coeff_fractional (K : FI) (c : F) (hc : c ≠ 0) :
    IsFractional (nonZeroDivisors R) (coeffModule F K c) := by
  apply FractionalIdeal.isFractional_of_le (J := FractionalIdeal.spanSingleton (nonZeroDivisors R) c⁻¹ * K)
  intro x hx
  apply FractionalIdeal.mem_singleton_mul.mpr
  refine ⟨x*c, hx, ?_⟩
  field_simp
private theorem coeff_integer (K : FI) (hK : K ≠ 0) (c : F) :
    ∃ r : R, r ≠ 0 ∧ algebraMap R F r * c ∈ K := by
  obtain ⟨y, hy, hyK⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hK
  obtain ⟨d, r, hr⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors R) (c / algebraMap R F y)
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
  have hyF : algebraMap R F y ≠ 0 := NumberField.RingOfIntegers.coe_injective.ne (by simpa using hy)
  have he : algebraMap R F (d : R) * c = algebraMap R F r * algebraMap R F y := by
    rw [hr, Algebra.smul_def]
    field_simp
  rw [he, ← Algebra.smul_def]
  exact K.val.smul_mem r hyK
private theorem constraints_fractional (K : Fin 4 → FI) (c : Fin 4 → F)
    (hc : ∃ i, c i ≠ 0) : IsFractional (nonZeroDivisors R) (constraints F K c) := by
  obtain ⟨i, hi⟩ := hc
  apply FractionalIdeal.isFractional_of_le (J := ⟨coeffModule F (K i) (c i), coeff_fractional F (K i) (c i) hi⟩)
  intro x hx
  exact hx i
private theorem constraints_nonzero (K : Fin 4 → FI) (hK : ∀ i, K i ≠ 0) (c : Fin 4 → F) :
    constraints F K c ≠ ⊥ := by
  classical
  choose r hr hm using fun i => coeff_integer F (K i) (hK i) (c i)
  let p : R := ∏ i : Fin 4, r i
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)
  have hpm : algebraMap R F p ∈ constraints F K c := by
    intro i
    have he : p = (∏ j ∈ Finset.univ.erase i, r j) * r i := by
      exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [he, map_mul, mul_assoc, ← Algebra.smul_def]
    exact (K i).val.smul_mem _ (hm i)
  intro hb
  rw [hb] at hpm
  have hz : algebraMap R F p = 0 := hpm
  exact hp (NumberField.RingOfIntegers.coe_injective (by simpa using hz))
 def unipotent (x : F) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [Matrix.det_fin_two])
private theorem unipotent_fixes (x : F) :
    Matrix.ProjGenLinGroup.mk (unipotent F x) • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F := by
  unfold KPCuspArithmetic.infinity
  rw [Projectivization.PGL.mk_smul_mk]
  congr 1
  simp [unipotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem conjugated_membership (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) (x : F) :
    Matrix.ProjGenLinGroup.mk (unipotent F x) ∈ KPCuspArithmetic.conjugatedStabilizer F Γ q σ ↔
    σ * Matrix.ProjGenLinGroup.mk (unipotent F x) * σ⁻¹ ∈ Γ := by
  rw [KPCuspArithmetic.conjugatedStabilizer, Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, inv_inv, MulAut.conj_apply, Subgroup.mem_inf]
  have hf : σ * Matrix.ProjGenLinGroup.mk (unipotent F x) * σ⁻¹ ∈
      MulAction.stabilizer (KPCuspArithmetic.PGL2 F) q := by
    rw [MulAction.mem_stabilizer_iff]
    rw [mul_smul, mul_smul, ← hσ, inv_smul_smul, unipotent_fixes]
  exact and_iff_left hf
 def rootMatrix : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
 def coefficient (B : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  (B : Matrix (Fin 2) (Fin 2) F) * rootMatrix F * (↑(B⁻¹) : Matrix (Fin 2) (Fin 2) F)
private theorem coefficient_ne (B : Matrix.GeneralLinearGroup (Fin 2) F) : coefficient F B ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) F =>
    (↑(B⁻¹) : Matrix (Fin 2) (Fin 2) F) * M * (↑B : Matrix (Fin 2) (Fin 2) F)) h
  have hb : (↑(B⁻¹) : Matrix (Fin 2) (Fin 2) F) * (↑B : Matrix (Fin 2) (Fin 2) F) = 1 := by
    exact B.inv_val
  have hbi : (↑B : Matrix (Fin 2) (Fin 2) F) * (↑(B⁻¹) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    exact B.val_inv
  simp only [coefficient, ← Matrix.mul_assoc, hb, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] at he
  rw [Matrix.mul_assoc, hb, Matrix.mul_one] at he
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) he
  simpa [rootMatrix] using this
private theorem conjugate_formula (B : Matrix.GeneralLinearGroup (Fin 2) F) (x : F) :
    (↑(B * unipotent F x * B⁻¹) : Matrix (Fin 2) (Fin 2) F) =
      1 + x • coefficient F B := by
  have hn : (↑(unipotent F x) : Matrix (Fin 2) (Fin 2) F) = 1 + x • rootMatrix F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent, rootMatrix]
  rw [Units.val_mul, Units.val_mul, hn, Matrix.mul_add, Matrix.add_mul]
  simp [coefficient, Matrix.mul_smul, Matrix.smul_mul]
private theorem one_add_mem (z : F) : 1 + z ∈ (1 : FI) ↔ z ∈ (1 : FI) := by
  constructor
  · intro h
    simpa using (1 : FI).val.sub_mem h (FractionalIdeal.one_mem_one (S := nonZeroDivisors R) (P := F))
  · intro h
    exact (1 : FI).val.add_mem (FractionalIdeal.one_mem_one (S := nonZeroDivisors R) (P := F)) h
private theorem conjugate_membership (I : FI) (hI : I ≠ 0)
    (B : Matrix.GeneralLinearGroup (Fin 2) F) (x : F) :
    Matrix.ProjGenLinGroup.mk (B * unipotent F x * B⁻¹) ∈ KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I ↔
    x ∈ constraints F ![1, I⁻¹, I, 1]
      ![coefficient F B 0 0, coefficient F B 0 1, coefficient F B 1 0, coefficient F B 1 1] := by
  have hd : (↑(B * unipotent F x * B⁻¹) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    simp [Matrix.det_mul, unipotent, Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
  rw [determinant_one_projective_iff F I hI _ hd, determinant_one_stabilizer_iff_entries F I hI _ hd]
  rw [conjugate_formula]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_add]
  rw [one_add_mem, one_add_mem]
  change _ ↔ ∀ i : Fin 4, _
  simp [Fin.forall_fin_succ]
private theorem exists_translation_ideal (I : FI) (hI : I ≠ 0)
    (B : Matrix.GeneralLinearGroup (Fin 2) F) :
    ∃ J : FI, J ≠ 0 ∧ ∀ x : F,
      Matrix.ProjGenLinGroup.mk (B * unipotent F x * B⁻¹) ∈ KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I ↔ x ∈ J := by
  let K : Fin 4 → FI := ![1, I⁻¹, I, 1]
  let c : Fin 4 → F := ![coefficient F B 0 0, coefficient F B 0 1, coefficient F B 1 0, coefficient F B 1 1]
  have hc : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    apply coefficient_ne F B
    ext i j
    fin_cases i <;> fin_cases j
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
  have hK : ∀ i, K i ≠ 0 := by
    intro i
    fin_cases i <;> simp [K, hI]
  refine ⟨⟨constraints F K c, constraints_fractional F K c hc⟩, ?_, ?_⟩
  · intro hz
    apply constraints_nonzero F K hK c
    simpa using congrArg Subtype.val hz
  · intro x
    exact conjugate_membership F I hI B x
end
end DedekindZetaZeroFree.FiniteAdelicParabolicExtension.TranslationRaw

namespace DedekindZetaZeroFree.FiniteAdelicParabolicExtension

open TranslationRaw

open KPCuspArithmetic in

theorem mem_conjugatedStabilizer_iff
    (F : Type*) [Field F] [NumberField F]
    (Γ : Subgroup (PGL2 F)) (q : Cusp F) (σ : PGL2 F)
    (hσ : σ • infinity F = q) (g : PGL2 F) (hg : g • infinity F = infinity F) :
    g ∈ conjugatedStabilizer F Γ q σ ↔ σ * g * σ⁻¹ ∈ Γ := by
  have hstab : σ * g * σ⁻¹ ∈ MulAction.stabilizer (PGL2 F) q := by
    rw [MulAction.mem_stabilizer_iff]
    calc (σ * g * σ⁻¹) • q = (σ * g * σ⁻¹) • (σ • infinity F) := by rw [hσ]
      _ = σ • (g • (σ⁻¹ • (σ • infinity F))) := by simp only [mul_smul]
      _ = σ • (g • infinity F) := by rw [inv_smul_smul]
      _ = σ • infinity F := by rw [hg]
      _ = q := hσ
  constructor
  · intro h
    rw [conjugatedStabilizer, Subgroup.mem_map] at h
    obtain ⟨k, hk, hk'⟩ := h
    have : σ * g * σ⁻¹ = k := by
      rw [← hk']
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]
      group
    rw [this]
    exact hk.1
  · intro h
    rw [conjugatedStabilizer, Subgroup.mem_map]
    refine ⟨σ * g * σ⁻¹, ⟨h, hstab⟩, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]
    group

theorem ideal_cusp_translation_fractionalIdeal
    (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
    (hI : I ≠ 0) (a : KPFiniteAdelicLatticeStabilizers.RationalPG F)
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) :
    ∃ J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F,
      J ≠ 0 ∧ ∀ x : F,
        Matrix.ProjGenLinGroup.mk
          (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1]
            (by simp [Matrix.det_fin_two])) ∈
          KPCuspArithmetic.conjugatedStabilizer F
            ((KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I).map
              (MulAut.conj a).toMonoidHom) q σ ↔ x ∈ J := by
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective (a⁻¹ * σ)
  obtain ⟨J, hJ, hm⟩ := exists_translation_ideal F I hI B
  refine ⟨J, hJ, fun x => ?_⟩
  change Matrix.ProjGenLinGroup.mk (unipotent F x) ∈
    KPCuspArithmetic.conjugatedStabilizer F
      ((KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I).map
        (MulAut.conj a).toMonoidHom) q σ ↔ x ∈ J
  rw [conjugated_membership F _ q σ hσ x, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have he : a⁻¹ * (σ * Matrix.ProjGenLinGroup.mk (unipotent F x) * σ⁻¹) * a =
      Matrix.ProjGenLinGroup.mk (B * unipotent F x * B⁻¹) := by
    simp [map_mul, map_inv, hB, mul_assoc]
  rw [he]
  exact hm x

end DedekindZetaZeroFree.FiniteAdelicParabolicExtension

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.IdealCuspRatios
section







noncomputable section
open scoped Matrix Pointwise
namespace DedekindZetaZeroFree.FiniteAdelicParabolicExtension

 def ratioIdealModule (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    Submodule (NumberField.RingOfIntegers F) (Fin 2 → F) :=
  ((1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) : Submodule _ F).comap (LinearMap.proj 0) ⊓
  (I : Submodule _ F).comap (LinearMap.proj 1)
private theorem ratioIdealModule_mem (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) (v : Fin 2 → F) :
    v ∈ ratioIdealModule F I ↔ (∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = v 0) ∧ v 1 ∈ I := by
  simp [ratioIdealModule, FractionalIdeal.mem_one_iff]
 def pairVec (F : Type*) [Field F] [NumberField F] :
    (F × F) ≃ₗ[NumberField.RingOfIntegers F] (Fin 2 → F) where
  toFun x := ![x.1,x.2]
  invFun x := (x 0,x 1)
  left_inv x := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
private theorem ratioIdealModule_full (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) (hI : I ≠ 0) :
    KPCuspArithmetic.IsRankTwoLattice F (ratioIdealModule F I) := by
  have hfg : (ratioIdealModule F I).FG := by
    have hmap : ratioIdealModule F I = (coordinateLattice (NumberField.RingOfIntegers F) F 1 I).map (pairVec F).toLinearMap := by
      ext v
      constructor
      · intro hv
        exact ⟨(v 0, v 1), hv, by ext i; fin_cases i <;> rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    rw [hmap]
    exact ((FractionalIdeal.fg_of_isNoetherianRing le_rfl (1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)).prod
      (FractionalIdeal.fg_of_isNoetherianRing le_rfl I)).map _
  refine ⟨Module.Finite.of_fg hfg, ?_⟩
  obtain ⟨b, hb, hb0⟩ := (I : Submodule (NumberField.RingOfIntegers F) F).ne_bot_iff.mp
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr hI)
  apply top_unique
  intro x _
  have h1 : ![1,0] ∈ ratioIdealModule F I := by simp [ratioIdealModule]
  have h2 : ![0,b] ∈ ratioIdealModule F I := by simp [ratioIdealModule, hb]
  have hh := (Submodule.span F (ratioIdealModule F I : Set (Fin 2 → F))).add_mem
    (Submodule.smul_mem _ (x 0) (Submodule.subset_span h1))
    (Submodule.smul_mem _ (x 1 / b) (Submodule.subset_span h2))
  convert hh using 1
  ext i
  fin_cases i <;> simp [div_mul_cancel₀, hb0]
private theorem ideal_stabilizer_iff (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    A ∈ MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F) (KPFiniteAdelicLatticeStabilizers.idealVectors F I) ↔
    ∀ v : Fin 2 → F, v ∈ ratioIdealModule F I ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ ratioIdealModule F I := by
  rw [MulAction.mem_stabilizer_iff, Set.ext_iff]
  simp only [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h v
    let V : Matrix (Fin 2) (Fin 1) F := fun i _ => v i
    have hh := h (A • V)
    simp only [inv_smul_smul] at hh
    change (∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = v 0) ∧ v 1 ∈ I ↔ _ at hh
    rw [ratioIdealModule_mem, ratioIdealModule_mem]
    change ((∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = v 0) ∧ v 1 ∈ I ↔
      (∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = ((A : Matrix (Fin 2) (Fin 2) F) * V) 0 0) ∧
        ((A : Matrix (Fin 2) (Fin 2) F) * V) 1 0 ∈ I) at hh
    have he : ∀ i : Fin 2, ((A : Matrix (Fin 2) (Fin 2) F) * V) i 0 =
        ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ v) i := by
      intro i
      change (∑ j : Fin 2, A i j * V j 0) = ∑ j : Fin 2, A i j * v j
      rfl
    rw [he 0, he 1] at hh
    exact hh
  · intro h V
    have hh := (h (fun i => (A⁻¹ • V) i 0)).symm
    rw [ratioIdealModule_mem, ratioIdealModule_mem] at hh
    have he : (A : Matrix (Fin 2) (Fin 2) F) *ᵥ (fun i => (A⁻¹ • V) i 0) = fun i => V i 0 := by
      have hx := congrArg (fun M : Matrix (Fin 2) (Fin 1) F => fun i => M i 0) (smul_inv_smul A V)
      ext i
      simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hx i
    rw [he] at hh
    exact hh.symm
private theorem ratioIdealAut_eq (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I = KPCuspArithmetic.projectiveAutomorphisms F (ratioIdealModule F I) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hg
    apply Subgroup.subset_closure
    exact ⟨A, rfl, (ideal_stabilizer_iff F I A).mp hA⟩
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨A, hA, hp⟩
    exact ⟨A, (ideal_stabilizer_iff F I A).mpr hp, hA⟩

theorem ideal_cusp_ratio_commensurable
    (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
    (hI : I ≠ 0) (a : KPFiniteAdelicLatticeStabilizers.RationalPG F)
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q)
    (ρ : KPCuspArithmetic.conjugatedStabilizer F
      ((KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I).map
        (MulAut.conj a).toMonoidHom) q σ →* Fˣ)
    (hρ : ∀ (g : KPCuspArithmetic.conjugatedStabilizer F
        ((KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I).map
          (MulAut.conj a).toMonoidHom) q σ)
      (A : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
      A 1 0 = 0 → A 0 0 = (ρ g : F) * A 1 1) :
    ρ.range.Commensurable (KPCuspArithmetic.rationalUnits F) := by
  classical
  let Δ := KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I
  let Γ := Δ.map (MulAut.conj a).toMonoidHom
  let q' := a⁻¹ • q
  let τ := a⁻¹ * σ
  have hτ : τ • KPCuspArithmetic.infinity F = q' := by
    dsimp [τ, q']
    rw [mul_smul, hσ]
  have heq : KPCuspArithmetic.conjugatedStabilizer F Γ q σ =
      KPCuspArithmetic.conjugatedStabilizer F Δ q' τ := by
    ext g
    simp only [KPCuspArithmetic.conjugatedStabilizer, Subgroup.mem_map,
      Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨k, ⟨hk, hkq⟩, hg⟩
      obtain ⟨l, hl, rfl⟩ := Subgroup.mem_map.mp hk
      refine ⟨l, ⟨hl, ?_⟩, ?_⟩
      · change l • (a⁻¹ • q) = a⁻¹ • q
        apply (MulAction.injective a).eq_iff.mp
        simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
          MulAut.conj_apply, mul_smul, smul_inv_smul] using hkq
      · simpa [τ, MulAut.conj_apply, mul_assoc] using hg
    · rintro ⟨l, ⟨hl, hlq⟩, hg⟩
      refine ⟨a * l * a⁻¹, ⟨?_, ?_⟩, ?_⟩
      · exact Subgroup.mem_map.mpr ⟨l, hl, rfl⟩
      · change (a * l * a⁻¹) • q = q
        rw [mul_smul, mul_smul, hlq, smul_inv_smul]
      · simpa [τ, MulAut.conj_apply, mul_assoc] using hg
  have hΔ : ∀ g ∈ Δ,
      KPCuspArithmetic.PreservesUpToHomothety F (ratioIdealModule F I) g := by
    intro g hg
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hg
    refine ⟨A, 1, rfl, ?_⟩
    simp only [Units.val_one, one_smul, Set.image_id']
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (ideal_stabilizer_iff F I A).mp hA w |>.mp hw
    · intro hv
      refine ⟨(A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) *ᵥ v, ?_, ?_⟩
      · have hi : (A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) ∈
            MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F)
              (KPFiniteAdelicLatticeStabilizers.idealVectors F I) := inv_mem hA
        exact ((ideal_stabilizer_iff F I A⁻¹).mp hi v).mp hv
      · change (A : Matrix (Fin 2) (Fin 2) F) *ᵥ ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul]
        simp only [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  obtain ⟨hu, J, L, E, ι, r, hJ, hL, hLi, hdisc, hE, hEi,
      hι, hr, hex, hιf, hrf⟩ :=
    DedekindZetaZeroFree.kp_cusp_arithmetic_parabolic_stabilizers F
      (ratioIdealModule F I) (ratioIdealModule_full F I hI) Δ hΔ
      (by rw [← ratioIdealAut_eq]) q' τ hτ
  let e := MulEquiv.subgroupCongr heq
  have hagree : ∀ g, ρ g = (r (e g) : Fˣ) := by
    intro g
    obtain ⟨A, hA, hAu⟩ := hu (e g) (e g).property
    apply Units.ext
    have hf := hρ g A hA hAu
    have hf' := hrf (e g) A hA hAu
    have hA11 : A 1 1 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, hz, hAu])
    exact mul_right_cancel₀ hA11 (hf.symm.trans hf')
  have hrange : ρ.range = E := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩
      rw [hagree]
      exact (r (e g)).property
    · intro huE
      obtain ⟨g, hg⟩ := hr ⟨u, huE⟩
      refine ⟨e.symm g, ?_⟩
      rw [hagree, e.apply_symm_apply, hg]
  rw [hrange]
  have hi : E.IsFiniteRelIndex (KPCuspArithmetic.rationalUnits F) :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hEi
  have hi' : (KPCuspArithmetic.rationalUnits F).IsFiniteRelIndex E := by
    exact Subgroup.isFiniteRelIndex_of_le_left E hE
  exact ⟨hi, hi'⟩

end DedekindZetaZeroFree.FiniteAdelicParabolicExtension

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralRepresentatives
section








noncomputable section

open scoped NumberField Classical

open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

theorem exists_integral_inverse_rayIdealClass
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (c : RayIdealClass K m hm) :
    ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ a ⊔ m = ⊤ ∧
      rayIdealClass K m hm a = some (c⁻¹) := by
  let μ := narrowIdealModulus K m hm
  let V := {v : HeightOneSpectrum (𝓞 K) // v ∉ μ.finitePart.support}
  let : Finite (RayIdealClass K m hm) := ClassFieldTheory.rayClassGroup_finite K μ
  obtain ⟨s, e, he⟩ := rayClassFinitePrimeFactorization K μ c⁻¹
  have key : ∀ v : V, ∃ n : ℕ,
      (ClassFieldTheory.rayClassOfFinitePrime μ v.val v.property) ^ n =
        (ClassFieldTheory.rayClassOfFinitePrime μ v.val v.property) ^ e v := by
    intro v
    have hmem : (ClassFieldTheory.rayClassOfFinitePrime μ v.val v.property) ^ e v ∈
        Submonoid.powers (ClassFieldTheory.rayClassOfFinitePrime μ v.val v.property) := by
      rw [mem_powers_iff_mem_zpowers]
      exact ⟨e v, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, hn⟩
  choose n hn using key
  obtain ⟨hne, hcop, hcls⟩ := rayPositivePrimeProduct K m hm s n
  refine ⟨∏ v ∈ s, v.val.asIdeal ^ n v, hne, hcop, ?_⟩
  rw [hcls, he]
  congr 1
  exact Finset.prod_congr rfl fun v _ => hn v

theorem exists_ray_congruence_basepoint
    (K : Type) [Field K] [NumberField K]
    (m a : Ideal (𝓞 K)) (hcoprime : a ⊔ m = ⊤) :
    ∃ b : 𝓞 K, b ∈ a ∧ b - 1 ∈ m := by
  obtain ⟨b, hb, d, hd, hbd⟩ := (Ideal.isCoprime_iff_sup_eq.mpr hcoprime).exists
  refine ⟨b, hb, ?_⟩
  have h : b - 1 = -d := by rw [← hbd]; ring
  rw [h]
  exact m.neg_mem hd

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.CosetIdealCorrespondence
section








noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable {K : Type} [Field K] [NumberField K]

private theorem elementIdeal_mul (D : Data K) (α : Cx D) :
    elementIdeal D α * D.a = Ideal.span {α.val} := by
  apply FractionalIdeal.coeIdeal_injective (K := K)
  change ((elementIdeal D α * D.a : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = _
  rw [FractionalIdeal.coeIdeal_mul, elementIdeal_fractionalImage]
  rw [mul_assoc, inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr D.ideal_ne_bot), mul_one]

theorem elementIdeal_ne_bot (D : Data K) (α : Cx D) :
    elementIdeal D α ≠ ⊥ := by
  intro h
  have he := elementIdeal_mul D α
  rw [h, Ideal.bot_mul] at he
  have hz : α.val = 0 := by simpa using he.symm
  exact (mem_Cnonzero_iff D α.val).mp α.property |>.2 hz

theorem elementIdeal_coprime (D : Data K) (α : Cx D) :
    elementIdeal D α ⊔ D.m = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hα : α.val ∈ elementIdeal D α := by
    have hle : Ideal.span {α.val} ≤ elementIdeal D α := by
      rw [← elementIdeal_mul D α]
      exact Ideal.mul_le_left
    exact hle (Ideal.subset_span (Set.mem_singleton α.val))
  have hm := ((mem_C_iff D α.val).mp ((mem_Cnonzero_iff D α.val).mp α.property).1).2
  have h := (elementIdeal D α ⊔ D.m).sub_mem
    (show α.val ∈ elementIdeal D α ⊔ D.m from Ideal.mem_sup_left hα)
    (show α.val - 1 ∈ elementIdeal D α ⊔ D.m from Ideal.mem_sup_right hm)
  simpa using h

theorem elementIdeal_absNorm (D : Data K) (α : Cx D) :
    (Ideal.absNorm (elementIdeal D α) : ℝ) =
      |(Algebra.norm ℚ (α.val : K) : ℝ)| / (Ideal.absNorm D.a : ℝ) := by
  have ha : (Ideal.absNorm D.a : ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr D.ideal_ne_bot)
  apply (eq_div_iff ha).mpr
  rw [← Nat.cast_mul, ← map_mul, elementIdeal_mul, Ideal.absNorm_span_singleton]
  rw [← Algebra.coe_norm_int]
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  push_cast
  rfl

theorem elementIdeal_smul (D : Data K) (u : U K D.m) (α : Cx D) :
    elementIdeal D (u • α) = elementIdeal D α := by
  unfold elementIdeal
  rw [smul_val, Ideal.span_singleton_mul_left_unit u.val.isUnit]

def orbitIdeal (D : Data K) : X D → Ideal (𝓞 K) :=
  Quotient.lift (elementIdeal D) (by
    intro α β h
    obtain ⟨u, hu⟩ := h
    exact hu ▸ elementIdeal_smul D u β)

@[simp] theorem orbitIdeal_orbitMk (D : Data K) (α : Cx D) :
    orbitIdeal D (orbitMk D α) = elementIdeal D α := rfl

theorem orbitIdeal_absNorm (D : Data K) (x : X D) :
    (Ideal.absNorm (orbitIdeal D x) : ℝ) = normWeight D x := by
  induction x using Quotient.inductionOn with
  | h α => exact elementIdeal_absNorm D α

theorem orbitIdeal_rayIdealClass (D : Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some (c⁻¹))
    (x : Xpos D) :
    rayIdealClass K D.m D.modulus_ne_bot (orbitIdeal D x.val) = some c := by
  obtain ⟨x, hx⟩ := x
  induction x using Quotient.inductionOn with
  | h α =>
    change rayIdealClass K D.m D.modulus_ne_bot (elementIdeal D α) = some c
    have hpos : TotallyPositive K α.val := hx
    have hmem := (mem_Cnonzero_iff D α.val).mp α.property
    have hcong := ((mem_C_iff D α.val).mp hmem.1).2
    have hmul := rayIdealClass_mul K D.m D.modulus_ne_bot (elementIdeal D α) D.a
    rw [elementIdeal_mul, rayIdealClass_span K D.m D.modulus_ne_bot α.val hmem.2 hcong hpos,
      hc] at hmul
    rw [rayIdealClass_eq_some K D.m D.modulus_ne_bot (elementIdeal D α)
      (elementIdeal_ne_bot D α) (elementIdeal_coprime D α)] at hmul ⊢
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hmul
    apply congrArg some
    exact (mul_inv_eq_iff_eq_mul.mp hmul.symm).trans (one_mul c)

def positiveIdealMap (D : Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some (c⁻¹)) :
    Xpos D → {I : Ideal (𝓞 K) | rayIdealClass K D.m D.modulus_ne_bot I = some c} :=
  fun x => ⟨orbitIdeal D x.val, orbitIdeal_rayIdealClass D c hc x⟩

private theorem positiveIdealMap_surjective (D : Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some c⁻¹) :
    Function.Surjective (positiveIdealMap D c hc) := by
  intro I
  have hIa : rayIdealClass K D.m D.modulus_ne_bot (I.val * D.a) = some 1 := by
    rw [rayIdealClass_mul, I.property, hc]
    simp
  have hn : I.val * D.a ≠ ⊥ := by
    intro h
    have hh := rayIdealClass_eq_none K D.m D.modulus_ne_bot (I.val * D.a) (Or.inl h)
    rw [hIa] at hh
    contradiction
  have hcop : I.val * D.a ⊔ D.m = ⊤ := by
    by_contra h
    have hh := rayIdealClass_eq_none K D.m D.modulus_ne_bot (I.val * D.a) (Or.inr h)
    rw [hIa] at hh
    contradiction
  rw [rayIdealClass_eq_some K D.m D.modulus_ne_bot (I.val * D.a) hn hcop] at hIa
  have hp := (QuotientGroup.eq_one_iff _).mp (Option.some.inj hIa)
  change rayIdealFractionalIdeal K (I.val * D.a) hn ∈
    ClassFieldTheory.rayPrincipalIdealSubgroup (narrowIdealModulus K D.m D.modulus_ne_bot) at hp
  obtain ⟨x, hx, hxI⟩ := (ClassFieldTheory.mem_rayPrincipalIdealSubgroup_iff _ _).mp hp
  have he : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (x : K) =
      ((I.val * D.a : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    simpa [coe_toPrincipalIdeal] using congrArg Units.val hxI
  have hxm : (x : K) ∈ ((I.val * D.a : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [← he]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨α, hα, hαx⟩ := (FractionalIdeal.mem_coeIdeal _).mp hxm
  change (α : K) = (x : K) at hαx
  have hαK : (α : K) ≠ 0 := by
    rw [hαx]
    exact x.ne_zero
  have hux : Units.mk0 (α : K) hαK = x := by
    apply Units.ext
    exact hαx
  have hray := (integralNarrowRayCongruence K D.m D.modulus_ne_bot α hαK).mp (hux ▸ hx)
  have hαa : α ∈ D.a := Ideal.mul_le_right hα
  have hαC : α ∈ C D := (mem_C_iff D α).mpr ⟨hαa, hray.1⟩
  let a : Cx D := ⟨α, (mem_Cnonzero_iff D α).mpr ⟨hαC, NumberField.RingOfIntegers.coe_ne_zero_iff.mp hαK⟩⟩
  let y : Xpos D := ⟨orbitMk D a, hray.2⟩
  refine ⟨y, ?_⟩
  apply Subtype.ext
  change elementIdeal D a = I.val
  apply FractionalIdeal.coeIdeal_injective (K := K)
  change (elementIdeal D a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = _
  rw [elementIdeal_fractionalImage, FractionalIdeal.coeIdeal_span_singleton]
  change FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (α : K) *
    (D.a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)⁻¹ = _
  rw [hαx, he, FractionalIdeal.coeIdeal_mul, mul_assoc,
    mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr D.ideal_ne_bot), mul_one]

abbrev RealSignVector (K : Type) [Field K] := RealPlaces K → Bool

def representativeSignVector (α : 𝓞 K) : RealSignVector K :=
  fun v => decide (0 < realEmbedding K v (α : K))

theorem representativeSignVector_smul (D : Data K) (u : U K D.m) (α : Cx D) :
    representativeSignVector (u • α).val = representativeSignVector α.val := by
  funext v
  unfold representativeSignVector
  congr 1
  rw [smul_val]
  push_cast
  rw [map_mul]
  exact propext (mul_pos_iff_of_pos_left (u.property.2 (realEmbedding K v)))

def signVector (D : Data K) : X D → RealSignVector K :=
  Quotient.lift (fun α : Cx D => representativeSignVector α.val) (by
    intro α β h
    obtain ⟨u, hu⟩ := h
    exact hu ▸ representativeSignVector_smul D u β)

@[simp] theorem signVector_orbitMk (D : Data K) (α : Cx D) :
    signVector D (orbitMk D α) = representativeSignVector α.val := rfl

private theorem realEmbedding_exists (φ : K →+* ℝ) :
    ∃ v : RealPlaces K, realEmbedding K v = φ := by
  let ψ : K →+* ℂ := Complex.ofRealHom.comp φ
  have hp : NumberField.ComplexEmbedding.IsReal ψ := by
    ext x
    simp [ψ, NumberField.ComplexEmbedding.conjugate]
  let v : RealPlaces K := ⟨NumberField.InfinitePlace.mk ψ, ⟨ψ, hp, rfl⟩⟩
  refine ⟨v, ?_⟩
  ext x
  apply Complex.ofReal_injective
  change ((NumberField.InfinitePlace.embedding_of_isReal v.property) x : ℂ) = _
  rw [NumberField.InfinitePlace.embedding_of_isReal_apply]
  change NumberField.InfinitePlace.embedding (NumberField.InfinitePlace.mk ψ) x = _
  rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal hp]
  rfl

private theorem associated_rayUnit (D : Data K) (α β : Cx D)
    (hi : Ideal.span {α.val} = Ideal.span {β.val})
    (hs : representativeSignVector α.val = representativeSignVector β.val) :
    ∃ u : U K D.m, u • β = α := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hi.symm
  have hαm := ((mem_C_iff D α.val).mp ((mem_Cnonzero_iff D α.val).mp α.property).1).2
  have hβm := ((mem_C_iff D β.val).mp ((mem_Cnonzero_iff D β.val).mp β.property).1).2
  have hum : (u : 𝓞 K) - 1 ∈ D.m := by
    have h := D.m.sub_mem hαm (D.m.mul_mem_left (u : 𝓞 K) hβm)
    rw [← hu] at h
    convert h using 1 <;> ring
  have hup : TotallyPositive K (u : 𝓞 K) := by
    intro φ
    obtain ⟨v, rfl⟩ := realEmbedding_exists φ
    have hv : (0 < realEmbedding K v (α.val : K)) ↔ (0 < realEmbedding K v (β.val : K)) := by
      have h := congrFun hs v
      simpa only [representativeSignVector, decide_eq_decide] using h
    have hn : realEmbedding K v (β.val : K) ≠ 0 := by
      apply (map_ne_zero (realEmbedding K v)).mpr
      exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ((mem_Cnonzero_iff D β.val).mp β.property).2
    have he : realEmbedding K v (β.val : K) * realEmbedding K v ((u : 𝓞 K) : K) =
        realEmbedding K v (α.val : K) := by
      rw [← map_mul, ← map_mul, hu]
    rcases lt_or_gt_of_ne hn with hb | hb
    · have ha := not_lt.mp (mt hv.mp (not_lt.mpr hb.le))
      have hun : realEmbedding K v ((u : 𝓞 K) : K) ≠ 0 := by
        apply (map_ne_zero (realEmbedding K v)).mpr
        exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
      by_contra h
      have hneg : realEmbedding K v ((u : 𝓞 K) : K) < 0 := lt_of_le_of_ne (not_lt.mp h) hun
      have hpos := mul_pos_of_neg_of_neg hb hneg
      rw [he] at hpos
      exact (not_lt.mpr ha) hpos
    · have ha := hv.mpr hb
      nlinarith
  refine ⟨⟨u, hum, hup⟩, ?_⟩
  apply Subtype.ext
  change (u : 𝓞 K) * β.val = α.val
  rw [mul_comm, hu]

theorem signVector_injective_on_fibre (D : Data K) (I : Ideal (𝓞 K)) :
    Function.Injective
      (fun x : {x : X D | orbitIdeal D x = I} => signVector D x.val) := by
  intro x y hs
  apply Subtype.ext
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  change x = y
  revert hx hy hs
  induction x using Quotient.inductionOn with
  | h α =>
    induction y using Quotient.inductionOn with
    | h β =>
      intro hx hy hs
      have hi : elementIdeal D α = elementIdeal D β := hx.trans hy.symm
      have hspan : Ideal.span {α.val} = Ideal.span {β.val} := by
        rw [← elementIdeal_mul D α, ← elementIdeal_mul D β, hi]
      obtain ⟨u, hu⟩ := associated_rayUnit D α β hspan hs
      apply Quotient.sound
      exact ⟨u, hu⟩

private theorem positive_signVector (D : Data K) (x : Xpos D) :
    signVector D x.val = fun _ => true := by
  obtain ⟨x, hx⟩ := x
  induction x using Quotient.inductionOn with
  | h α =>
    have hp : TotallyPositive K α.val := hx
    funext v
    change decide (0 < realEmbedding K v (α.val : K)) = true
    exact decide_eq_true (hp (realEmbedding K v))

theorem positiveIdealMap_bijective (D : Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some (c⁻¹)) :
    Function.Bijective (positiveIdealMap D c hc) := by
  refine ⟨?_, positiveIdealMap_surjective D c hc⟩
  intro x y h
  have hi : orbitIdeal D x.val = orbitIdeal D y.val := congrArg Subtype.val h
  have hs : signVector D x.val = signVector D y.val :=
    (positive_signVector D x).trans (positive_signVector D y).symm
  have he := signVector_injective_on_fibre D (orbitIdeal D y.val)
    (a₁ := ⟨x.val, hi⟩) (a₂ := ⟨y.val, rfl⟩) hs
  exact Subtype.ext (congrArg (fun z : {z : X D | orbitIdeal D z = orbitIdeal D y.val} => z.val) he)

def positiveIdealEquiv (D : Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some (c⁻¹)) :
    Xpos D ≃ {I : Ideal (𝓞 K) | rayIdealClass K D.m D.modulus_ne_bot I = some c} :=
  Equiv.ofBijective (positiveIdealMap D c hc) (positiveIdealMap_bijective D c hc)

@[simp] theorem positiveIdealEquiv_apply_val (D : Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some (c⁻¹)) (x : Xpos D) :
    (positiveIdealEquiv D c hc x).val = orbitIdeal D x.val := rfl

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.NormalizedCharacterAggregates
section








noncomputable section

open scoped NumberField
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]
variable (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)

structure RayThetaRepresentatives where
  coset : RayIdealClass F m hm → RayCoset.Data F
  modulus_eq : ∀ c, (coset c).m = m
  inverse_class : ∀ c, rayIdealClass F m hm (coset c).a = some (c⁻¹)

def chooseRayThetaRepresentatives : RayThetaRepresentatives F m hm := by
  classical
  let a := fun c : RayIdealClass F m hm =>
    Classical.choose (exists_integral_inverse_rayIdealClass F m hm c)
  have ha : ∀ c, a c ≠ ⊥ ∧ a c ⊔ m = ⊤ ∧
      rayIdealClass F m hm (a c) = some (c⁻¹) :=
    fun c => Classical.choose_spec (exists_integral_inverse_rayIdealClass F m hm c)
  let b := fun c : RayIdealClass F m hm =>
    Classical.choose (exists_ray_congruence_basepoint F m (a c) (ha c).2.1)
  have hb : ∀ c, b c ∈ a c ∧ b c - 1 ∈ m :=
    fun c => Classical.choose_spec
      (exists_ray_congruence_basepoint F m (a c) (ha c).2.1)
  exact
    { coset := fun c =>
        { m := m
          modulus_ne_bot := hm
          a := a c
          ideal_ne_bot := (ha c).1
          coprime := (ha c).2.1
          b := b c
          basepoint_mem := (hb c).1
          basepoint_congruent_one := (hb c).2 }
      modulus_eq := fun _ => rfl
      inverse_class := fun c => (ha c).2.2 }

structure RayCharacterData (η : DedekindZetaZeroFree.RayClassCharacter F m) where
  ψ : RayIdealClass F m hm →* ℂ
  descent : ∀ I : Ideal (𝓞 F), η I =
    match rayIdealClass F m hm I with
    | none => 0
    | some c => ψ c
  principal_iff : η.IsPrincipal ↔ ψ = 1

variable {F m hm}

def chooseRayCharacterData (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    RayCharacterData F m hm η :=
  { ψ := Classical.choose (rayCharacterDescent F m hm η)
    descent := (Classical.choose_spec (rayCharacterDescent F m hm η)).1
    principal_iff := (Classical.choose_spec (rayCharacterDescent F m hm η)).2 }

def conductorNorm (F : Type) [Field F] [NumberField F] (m : Ideal (𝓞 F)) : ℝ :=
  (|NumberField.discr F| : ℝ) * (Ideal.absNorm m : ℝ)

def conductorScale (F : Type) [Field F] [NumberField F] (m : Ideal (𝓞 F)) : ℝ :=
  Real.sqrt (conductorNorm F m)

theorem conductorNorm_pos (hm : m ≠ ⊥) : 0 < conductorNorm F m := by
  unfold conductorNorm
  apply mul_pos
  · exact_mod_cast (abs_pos.mpr (NumberField.discr_ne_zero F))
  · exact_mod_cast (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hm))

theorem conductorScale_pos (hm : m ≠ ⊥) : 0 < conductorScale F m := by
  exact Real.sqrt_pos.mpr (conductorNorm_pos hm)

theorem conductorScale_sq (hm : m ≠ ⊥) :
    conductorScale F m ^ 2 = conductorNorm F m := by
  exact Real.sq_sqrt (le_of_lt (conductorNorm_pos hm))

def normalizedRayTheta (D : RayThetaRepresentatives F m hm)
    (ψ : RayIdealClass F m hm →* ℂ) (t : ℝ) : ℂ := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  exact (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
    ∑ c : RayIdealClass F m hm,
      ψ c * RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m)

def normalizedRayDualTheta (D : RayThetaRepresentatives F m hm)
    (ψ : RayIdealClass F m hm →* ℂ) (t : ℝ) : ℂ := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  exact (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
    (conductorScale F m : ℂ) *
    ∑ c : RayIdealClass F m hm,
      ψ c * RayTheta.gδDual (D.coset c) ∅ (conductorScale F m * t)

def normalizedRayConjugateTheta (D : RayThetaRepresentatives F m hm)
    (ψ : RayIdealClass F m hm →* ℂ) (t : ℝ) : ℂ := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  exact (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
    ∑ c : RayIdealClass F m hm,
      (starRingEnd ℂ) (ψ c) * RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m)

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.UnitModulusClassGroupEquivalence
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]

 theorem topNarrowModulus_eq_ordinary (hF : NumberField.IsTotallyComplex F)
    (ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥) :
    narrowIdealModulus F ⊤ ht = ClassFieldTheory.ordinaryRayClassModulus F := by
  classical
  apply ClassFieldTheory.RayClassModulus.ext
  · ext v
    rw [narrowIdealModulus_finitePart, ← Ideal.one_eq_top]
    simp only [UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero,
      ClassFieldTheory.ordinaryRayClassModulus, Finsupp.zero_apply]
  · ext v
    exact False.elim ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (hF.isComplex v.1)) v.2)

 def ordinaryComparison (m : ClassFieldTheory.RayClassModulus F)
    (h : m = ClassFieldTheory.ordinaryRayClassModulus F) :
    ClassFieldTheory.RayClassGroup m ≃* ClassGroup (𝓞 F) := by
  subst m
  exact ClassFieldTheory.ordinaryRayClassGroupEquivClassGroup

private theorem ordinaryComparison_apply (m : ClassFieldTheory.RayClassModulus F)
    (h : m = ClassFieldTheory.ordinaryRayClassModulus F)
    (J : ClassFieldTheory.rayClassPrimeToIdeals m) :
    ordinaryComparison F m h
        (QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo m) J) =
      ClassGroup.mk F J.1 := by
  subst m
  apply (ClassGroup.equiv F).injective
  simp only [ordinaryComparison, ClassFieldTheory.ordinaryRayClassGroupEquivClassGroup,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply, ClassGroup.equiv_mk]
  rw [QuotientGroup.congr_mk']
  simp only [FractionalIdeal.canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl]
  rfl

def topRayClassEquivClassGroup (hF : NumberField.IsTotallyComplex F)
    (ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥) :
    RayIdealClass F ⊤ ht ≃* ClassGroup (𝓞 F) :=
  ordinaryComparison F (narrowIdealModulus F ⊤ ht)
    (topNarrowModulus_eq_ordinary F hF ht)

theorem topRayClassEquivClassGroup_rayIdealClass (hF : NumberField.IsTotallyComplex F)
    (ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (c : RayIdealClass F ⊤ ht)
    (hc : rayIdealClass F ⊤ ht I = some c) :
    topRayClassEquivClassGroup F hF ht c =
      ClassGroup.mk F (rayIdealFractionalIdeal F I hI) := by
  have hcoprime : I ⊔ (⊤ : Ideal (𝓞 F)) = ⊤ := sup_top_eq _
  rw [rayIdealClass_eq_some F ⊤ ht I hI hcoprime] at hc
  have heq := Option.some.inj hc
  rw [← heq]
  exact ordinaryComparison_apply F (narrowIdealModulus F ⊤ ht)
    (topNarrowModulus_eq_ordinary F hF ht)
    (rayIdealClassRepresentative F ⊤ ht I hI hcoprime)

theorem topRayClassEquivClassGroup_representatives (hF : NumberField.IsTotallyComplex F)
    (ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥) (D : RayThetaRepresentatives F ⊤ ht)
    (c : RayIdealClass F ⊤ ht) :
    ClassGroup.mk F
      (rayIdealFractionalIdeal F (D.coset c).a (D.coset c).ideal_ne_bot) =
        (topRayClassEquivClassGroup F hF ht c)⁻¹ := by
  rw [← topRayClassEquivClassGroup_rayIdealClass F hF ht (D.coset c).a
    (D.coset c).ideal_ne_bot (c⁻¹) (D.inverse_class c)]
  exact map_inv (topRayClassEquivClassGroup F hF ht) c

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.WeightedIdealBlocks
section










noncomputable section

open scoped NumberField nonZeroDivisors
open MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

theorem existsUnique_integralElementIdeal
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    ∃! a : Ideal (𝓞 F), (a : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val *
        (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val *
      (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ 1 := by
    simpa using mul_le_mul (FractionalIdeal.spanSingleton_le_iff_mem.mpr x.property)
      (le_refl ((I : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
  obtain ⟨a, ha⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact FractionalIdeal.coeIdeal_injective (hb.trans ha.symm)

def integralElementIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) : Ideal (𝓞 F) :=
  Classical.choose (existsUnique_integralElementIdeal I x)

theorem integralElementIdeal_coe (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    (integralElementIdeal I x : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val *
        (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  exact (Classical.choose_spec (existsUnique_integralElementIdeal I x)).1

theorem integralElementIdeal_integral_coe (a : Ideal (𝓞 F)) (ha : a ≠ ⊥)
    (x : 𝓞 F) (hx : x ∈ a) :
    ∀ hmem : (algebraMap (𝓞 F) F) x ∈
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F),
    (integralElementIdeal (rayIdealFractionalIdeal F a ha)
      ⟨(algebraMap (𝓞 F) F) x, hmem⟩ : FractionalIdeal (𝓞 F)⁰ F) =
      (Ideal.span {x} : FractionalIdeal (𝓞 F)⁰ F) *
        (a : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  intro hmem
  simpa only [rayIdealFractionalIdeal_coe, FractionalIdeal.coeIdeal_span_singleton]
    using integralElementIdeal_coe (rayIdealFractionalIdeal F a ha)
      ⟨(algebraMap (𝓞 F) F) x, hmem⟩

def residueUnitImage (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) : Subgroup (𝓞 F ⧸ m)ˣ :=
  (Units.map (Ideal.Quotient.mk m).toMonoidHom).range

def residueUnitImageCard (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) : ℕ :=
  Nat.card (residueUnitImage F m)

theorem residueUnitImageCard_pos {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) :
    0 < residueUnitImageCard F m := by
  letI : Finite (𝓞 F ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
  exact Nat.card_pos

def weightedIdealBlock (hF : NumberField.IsTotallyComplex F)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : ℝ) : ℂ :=
  if 0 < u then
    ((residueUnitImageCard F m * RayCoset.rayUnitTorsionCard F m : ℕ) : ℂ)⁻¹ *
      ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        ∑' x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)},
          η (integralElementIdeal I x) *
            RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
              ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
                (-1 / (Module.finrank ℚ F : ℝ)) •
                  DedekindZetaZeroFree.AbelianQuotient.Theta.traceEmbedding F x.val))
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F
  else 0

def weightedIdealBlockNeg (hF : NumberField.IsTotallyComplex F)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : ℝ) : ℂ :=
  if 0 < u then
    ((residueUnitImageCard F m * RayCoset.rayUnitTorsionCard F m : ℕ) : ℂ)⁻¹ *
      ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        ∑' x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)},
          η (integralElementIdeal I x) *
            RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
              ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
                (-1 / (Module.finrank ℚ F : ℝ)) •
                  DedekindZetaZeroFree.AbelianQuotient.Theta.traceEmbedding F x.val))
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F
  else 0

def rayToOrdinary (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    RayIdealClass F m hm →* ClassGroup (𝓞 F) :=
  ClassFieldTheory.ordinaryRayClassGroupEquivClassGroup.toMonoidHom.comp
    (ClassFieldTheory.rayClassIdealModulusProjection F
      (ClassFieldTheory.ordinaryRayClassModulus_le F (narrowIdealModulus F m hm)))

theorem rayToOrdinary_rayIdealClass {m : Ideal (𝓞 F)} (hm : m ≠ ⊥)
    (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hcop : a ⊔ m = ⊤)
    (c : RayIdealClass F m hm) (hc : rayIdealClass F m hm a = some c) :
    rayToOrdinary F m hm c = ClassGroup.mk F (rayIdealFractionalIdeal F a ha) := by
  rw [rayIdealClass_eq_some F m hm a ha hcop] at hc
  rw [← Option.some.inj hc]
  apply (ClassGroup.equiv F).injective
  simp only [rayToOrdinary, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ClassFieldTheory.ordinaryRayClassGroupEquivClassGroup,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply, ClassGroup.equiv_mk,
    ClassFieldTheory.rayClassIdealModulusProjection]
  rw [QuotientGroup.map_mk']
  rw [QuotientGroup.congr_mk]
  simp only [FractionalIdeal.canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl]
  rfl

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.ZeroModeCancellation
section






noncomputable section

open scoped NumberField
open DedekindZetaZeroFree.AbelianQuotient
open NumberField NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]
variable {m : Ideal (𝓞 F)} {hm : m ≠ ⊥}
variable {η : DedekindZetaZeroFree.RayClassCharacter F m}

 noncomputable instance zeroCancellationRayClassFintype :
    Fintype (RayIdealClass F m hm) := Fintype.ofFinite _

private theorem embedding_injective (D : RayCoset.Data F) :
    Function.Injective (RayCoset.normalizedEmbedding D) := by
  intro x y h
  have ht : Theta.traceEmbedding F (x : F) = Theta.traceEmbedding F (y : F) :=
    (smul_right_injective _ (RayCoset.normalizationScale_pos D).ne').eq_iff.mp h
  apply RingOfIntegers.coe_injective
  apply mixedEmbedding_injective F
  simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed F) ht
private theorem origin_iff (D : RayCoset.Data F) :
    (0 : euclidean.mixedSpace F) ∈ RayCoset.normalizedAffineCoset D ↔ D.m = ⊤ := by
  constructor
  · intro h
    obtain ⟨α, hα, he⟩ := (RayCoset.normalizedEmbedding_bijOn D).2.2 h
    have hz : α = 0 := (embedding_injective D) (he.trans (map_zero (RayCoset.normalizedEmbedding D)).symm)
    subst α
    have hn := ((RayCoset.mem_C_iff D 0).mp hα).2
    apply (Ideal.eq_top_iff_one _).mpr
    simpa using D.m.neg_mem hn
  · intro hm
    have hzero : (0 : 𝓞 F) ∈ RayCoset.C D := by
      rw [RayCoset.mem_C_iff]
      simp [hm]
    simpa only [map_zero] using (RayCoset.normalizedEmbedding_bijOn D).1 hzero
private theorem primal_common (D : RayThetaRepresentatives F m hm)
    (c : RayIdealClass F m hm) :
    RayTheta.f0δ (D.coset c) ∅ =
      if m = ⊤ then (RayCoset.rayUnitDomainVolume F m hm : ℂ) /
        (RayCoset.rayUnitTorsionCard F m : ℂ) else 0 := by
  simp [RayTheta.f0δ, origin_iff, D.modulus_eq]

private theorem dual_common (D : RayThetaRepresentatives F m hm)
    (c : RayIdealClass F m hm) :
    RayTheta.g0δ (D.coset c) ∅ =
      (RayCoset.rayUnitDomainVolume F m hm : ℂ) /
        ((RayCoset.rayUnitTorsionCard F m : ℂ) *
          (RayCoset.modulusCovolume F m : ℂ)) := by
  simp [RayTheta.g0δ, D.modulus_eq]

private theorem sum_coeff (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) : ∑ c : RayIdealClass F m hm, χ.ψ c = 0 := by
  classical
  exact sum_hom_units_eq_zero χ.ψ (fun h => hη (χ.principal_iff.mpr h))

private theorem sum_conj_coeff (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) :
    ∑ c : RayIdealClass F m hm, (starRingEnd ℂ) (χ.ψ c) = 0 := by
  classical
  rw [← map_sum, sum_coeff χ hη, map_zero]

theorem sum_rayTheta_f0_eq_zero
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) :
    ∑ c : RayIdealClass F m hm, χ.ψ c * RayTheta.f0δ (D.coset c) ∅ = 0 := by
  classical
  simp_rw [primal_common D]
  rw [← Finset.sum_mul, sum_coeff χ hη, zero_mul]

theorem sum_rayTheta_g0_eq_zero
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) :
    ∑ c : RayIdealClass F m hm, χ.ψ c * RayTheta.g0δ (D.coset c) ∅ = 0 := by
  classical
  simp_rw [dual_common D]
  rw [← Finset.sum_mul, sum_coeff χ hη, zero_mul]

theorem sum_conjugate_rayTheta_f0_eq_zero
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) :
    ∑ c : RayIdealClass F m hm,
      (starRingEnd ℂ) (χ.ψ c) * RayTheta.f0δ (D.coset c) ∅ = 0 := by
  classical
  simp_rw [primal_common D]
  rw [← Finset.sum_mul, sum_conj_coeff χ hη, zero_mul]

theorem normalizedRayTheta_eq_sub_zero_modes
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) (t : ℝ) (ht : 0 < t) :
    normalizedRayTheta D χ.ψ t =
      (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        ∑ c : RayIdealClass F m hm, χ.ψ c *
          (RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m) -
            RayTheta.f0δ (D.coset c) ∅) := by
  classical
  simp only [normalizedRayTheta, mul_sub, Finset.sum_sub_distrib,
    sum_rayTheta_f0_eq_zero D χ hη, sub_zero]

theorem normalizedRayDualTheta_eq_sub_zero_modes
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) (t : ℝ) (ht : 0 < t) :
    normalizedRayDualTheta D χ.ψ t =
      (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        (conductorScale F m : ℂ) *
        ∑ c : RayIdealClass F m hm, χ.ψ c *
          (RayTheta.gδDual (D.coset c) ∅ (conductorScale F m * t) -
            RayTheta.g0δ (D.coset c) ∅) := by
  classical
  simp only [normalizedRayDualTheta, mul_sub, Finset.sum_sub_distrib,
    sum_rayTheta_g0_eq_zero D χ hη, sub_zero]

theorem normalizedRayConjugateTheta_eq_sub_zero_modes
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) (t : ℝ) (ht : 0 < t) :
    normalizedRayConjugateTheta D χ.ψ t =
      (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        ∑ c : RayIdealClass F m hm, (starRingEnd ℂ) (χ.ψ c) *
          (RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m) -
            RayTheta.f0δ (D.coset c) ∅) := by
  classical
  simp only [normalizedRayConjugateTheta, mul_sub, Finset.sum_sub_distrib,
    sum_conjugate_rayTheta_f0_eq_zero D χ hη, sub_zero]

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.CoprimeResidues.ReductionAndUnitAction
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

abbrev coprimeIdealResidue (F : Type) [Field F] [NumberField F]
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥) :=
  fractionalIdealQuotient
    (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
    ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F)

theorem coprimeIdealResidue_mem (a : Ideal (𝓞 F)) (ha : a ≠ ⊥)
    (x : 𝓞 F) (hx : x ∈ a) :
    (algebraMap (𝓞 F) F) x ∈
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F) := by
  exact FractionalIdeal.mem_coeIdeal_of_mem _ hx

 def integralToFractional (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) :
    a →ₗ[𝓞 F] (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule where
  toFun x := ⟨algebraMap (𝓞 F) F x.val, coprimeIdealResidue_mem a ha x.val x.property⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (by simp [Algebra.smul_def])

 def integralFractionalEquiv (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) :
    a ≃ₗ[𝓞 F] (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule :=
  LinearEquiv.ofBijective (integralToFractional a ha) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply IsFractionRing.injective (𝓞 F) F
      exact congrArg (fun z : (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule => z.val) h
    · intro x
      obtain ⟨y, hy, hxy⟩ := (FractionalIdeal.mem_coeIdeal _).mp x.property
      exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩)

 def integralReduction (m a : Ideal (𝓞 F)) : a →ₗ[𝓞 F] (𝓞 F ⧸ m) :=
  (Ideal.Quotient.mkₐ (𝓞 F) m).toLinearMap.comp a.subtype

 theorem integralReduction_surjective (m a : Ideal (𝓞 F)) (hcop : a ⊔ m = ⊤) :
    Function.Surjective (integralReduction m a) := by
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hx : x ∈ a ⊔ m := by rw [hcop]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
  refine ⟨⟨y, hy⟩, ?_⟩
  change Ideal.Quotient.mk m y = Ideal.Quotient.mk m x
  rw [← hyz, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]

 def fractionalReduction (m a : Ideal (𝓞 F)) (ha : a ≠ ⊥) :=
  (integralReduction m a).comp (integralFractionalEquiv a ha).symm.toLinearMap

 theorem fractionalReduction_kernel (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ha : a ≠ ⊥) (hcop : a ⊔ m = ⊤) :
    (((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.comap
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.subtype) =
      (fractionalReduction m a ha).ker := by
  ext x
  let y := (integralFractionalEquiv a ha).symm x
  have hy : algebraMap (𝓞 F) F y.val = x.val :=
    congrArg Subtype.val ((integralFractionalEquiv a ha).apply_symm_apply x)
  change (x.val ∈ ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F)) ↔ Ideal.Quotient.mk m y.val = 0
  change (x.val ∈ ((a : FractionalIdeal (𝓞 F)⁰ F) * (m : FractionalIdeal (𝓞 F)⁰ F))) ↔ _
  rw [← FractionalIdeal.coeIdeal_mul, ← hy, FractionalIdeal.mem_coeIdeal,
    Ideal.mul_eq_inf_of_coprime hcop, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨z, hz, he⟩
    have : z = y.val := (IsFractionRing.injective (𝓞 F) F) he
    simpa [this] using hz.2
  · intro h
    exact ⟨y.val, ⟨y.property, h⟩, rfl⟩

def coprimeIdealResidueReduction (F : Type) [Field F] [NumberField F]
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) :
    coprimeIdealResidue F m a hm ha ≃ₗ[𝓞 F] (𝓞 F ⧸ m) := by
  exact (Submodule.quotEquivOfEq _ _ (fractionalReduction_kernel m a hm ha hcop)).trans
    ((fractionalReduction m a ha).quotKerEquivOfSurjective
      ((integralReduction_surjective m a hcop).comp
        (integralFractionalEquiv a ha).symm.surjective))

@[simp] theorem coprimeIdealResidueReduction_mk
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (x : 𝓞 F) (hx : x ∈ a) :
    coprimeIdealResidueReduction F m a hm ha hcop
      (fractionalIdealQuotientMk
        (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
        ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F)
        ⟨(algebraMap (𝓞 F) F) x, coprimeIdealResidue_mem a ha x hx⟩) =
      Ideal.Quotient.mk m x := by
  change (fractionalReduction m a ha)
    ⟨algebraMap (𝓞 F) F x, coprimeIdealResidue_mem a ha x hx⟩ = _
  have he : (integralFractionalEquiv a ha).symm
      ⟨algebraMap (𝓞 F) F x, coprimeIdealResidue_mem a ha x hx⟩ = ⟨x, hx⟩ :=
    (integralFractionalEquiv a ha).symm_apply_apply ⟨x, hx⟩
  change Ideal.Quotient.mk m ((integralFractionalEquiv a ha).symm _).val = _
  rw [he]

theorem coprimeIdealResidue_quotientMap_surjective
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) :
    Function.Surjective (fun x : a =>
      fractionalIdealQuotientMk
        (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
        ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F)
        ⟨(algebraMap (𝓞 F) F) x.val,
          coprimeIdealResidue_mem a ha x.val x.property⟩) := by
  exact (fractionalIdealQuotientMk_surjective _ _).comp
    (integralFractionalEquiv a ha).surjective

theorem coprimeIdealResidue_finite
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) : Finite (coprimeIdealResidue F m a hm ha) := by
  letI := Ring.HasFiniteQuotients.finiteQuotient hm
  exact Finite.of_equiv (𝓞 F ⧸ m) (coprimeIdealResidueReduction F m a hm ha hcop).symm.toEquiv

def coprimeIdealResidueUnits (F : Type) [Field F] [NumberField F]
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :=
  {q : coprimeIdealResidue F m a hm ha //
    IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q)}

def coprimeIdealResidueUnitsEquiv (F : Type) [Field F] [NumberField F]
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    coprimeIdealResidueUnits F m a hm ha hcop hmt ≃ (𝓞 F ⧸ m)ˣ := by
  let e := coprimeIdealResidueReduction F m a hm ha hcop
  refine
    { toFun := fun q => q.property.unit
      invFun := fun u => ⟨e.symm (u : 𝓞 F ⧸ m), by simpa only [← show e = coprimeIdealResidueReduction F m a hm ha hcop from rfl, e.apply_symm_apply] using u.isUnit⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    apply Subtype.ext
    apply e.injective
    simp [e, IsUnit.unit_spec]
  · intro u
    apply Units.ext
    simp [IsUnit.unit_spec, ← show e = coprimeIdealResidueReduction F m a hm ha hcop from rfl]

@[simp] theorem coprimeIdealResidueUnitsEquiv_coe
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (q : coprimeIdealResidueUnits F m a hm ha hcop hmt) :
    (coprimeIdealResidueUnitsEquiv F m a hm ha hcop hmt q : 𝓞 F ⧸ m) =
      coprimeIdealResidueReduction F m a hm ha hcop q.val := by
  exact IsUnit.unit_spec q.property

@[instance_reducible] def coprimeIdealResidueUnitAction (F : Type) [Field F] [NumberField F]
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    MulAction (residueUnitImage F m)
      (coprimeIdealResidueUnits F m a hm ha hcop hmt) := by
  exact (coprimeIdealResidueUnitsEquiv F m a hm ha hcop hmt).mulAction
    (residueUnitImage F m)

theorem coprimeIdealResidueUnitAction_apply
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
    ∀ (g : residueUnitImage F m)
      (q : coprimeIdealResidueUnits F m a hm ha hcop hmt),
      coprimeIdealResidueUnitsEquiv F m a hm ha hcop hmt (g • q) =
        g.val * coprimeIdealResidueUnitsEquiv F m a hm ha hcop hmt q := by
  intro g q
  exact (coprimeIdealResidueUnitsEquiv F m a hm ha hcop hmt).apply_symm_apply _

theorem coprimeIdealResidueUnitAction_free
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
    ∀ q : coprimeIdealResidueUnits F m a hm ha hcop hmt,
      Function.Injective (fun g : residueUnitImage F m => g • q) := by
  intro q g h he
  have he' := congrArg (coprimeIdealResidueUnitsEquiv F m a hm ha hcop hmt) he
  rw [coprimeIdealResidueUnitAction_apply, coprimeIdealResidueUnitAction_apply] at he'
  exact Subtype.ext (mul_right_cancel he')

theorem coprimeIdealResidueUnitAction_orbit_card
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
    ∀ q : coprimeIdealResidueUnits F m a hm ha hcop hmt,
      Nat.card (MulAction.orbit (residueUnitImage F m) q) =
        residueUnitImageCard F m ∧ 0 < residueUnitImageCard F m := by
  letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
  intro q
  constructor
  · exact (Nat.card_congr (Equiv.ofInjective (fun g : residueUnitImage F m => g • q)
      (coprimeIdealResidueUnitAction_free m a hm ha hcop hmt q))).symm
  · exact residueUnitImageCard_pos hm

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RamifiedTraceDualClassPermutation
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke

variable (F : Type) [Field F] [instNF : NumberField F]
variable (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)

include instNF hm

def ramifiedTraceDualClassEquiv : ClassGroup (𝓞 F) ≃ ClassGroup (𝓞 F) where
  toFun C := (principalTraceDualClass F)⁻¹ *
    ClassGroup.mk F (rayIdealFractionalIdeal F m hm) * C⁻¹
  invFun C := (principalTraceDualClass F)⁻¹ *
    ClassGroup.mk F (rayIdealFractionalIdeal F m hm) * C⁻¹
  left_inv := by
    intro C
    simp [mul_inv_rev, mul_comm, mul_left_comm]
  right_inv := by
    intro C
    simp [mul_inv_rev, mul_comm, mul_left_comm]

@[simp] theorem ramifiedTraceDualClassEquiv_apply (C : ClassGroup (𝓞 F)) :
    ramifiedTraceDualClassEquiv F m hm C = (principalTraceDualClass F)⁻¹ *
      ClassGroup.mk F (rayIdealFractionalIdeal F m hm) * C⁻¹ := rfl

@[simp] theorem ramifiedTraceDualClassEquiv_symm_apply (C : ClassGroup (𝓞 F)) :
    (ramifiedTraceDualClassEquiv F m hm).symm C = (principalTraceDualClass F)⁻¹ *
      ClassGroup.mk F (rayIdealFractionalIdeal F m hm) * C⁻¹ := rfl

theorem mk_traceDual_mul_modulus (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm)) =
      (ramifiedTraceDualClassEquiv F m hm ((ClassGroup.mk F I)⁻¹))⁻¹ := by
  rw [mk_traceDualIdealUnit, map_mul]
  simp [mul_inv_rev, mul_comm, mul_left_comm]

theorem mk_traceDual_mul_modulus_of_inverse_class
    (C : ClassGroup (𝓞 F)) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hI : ClassGroup.mk F I = C⁻¹) :
    ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm)) =
      (ramifiedTraceDualClassEquiv F m hm C)⁻¹ := by
  rw [mk_traceDual_mul_modulus, hI, inv_inv]

namespace Theta

theorem rayToOrdinary_surjective : Function.Surjective (rayToOrdinary F m hm) := by
  exact ClassFieldTheory.ordinaryRayClassGroupEquivClassGroup.surjective.comp
      (ClassFieldTheory.rayClassIdealModulusProjection_surjective F
        (ClassFieldTheory.ordinaryRayClassModulus_le F (narrowIdealModulus F m hm)))

theorem exists_integral_inverse_ordinaryClass_coprime (C : ClassGroup (𝓞 F)) :
    ∃ a : Ideal (𝓞 F), ∃ ha : a ≠ ⊥,
      a ⊔ m = ⊤ ∧ ClassGroup.mk F (rayIdealFractionalIdeal F a ha) = C⁻¹ := by
  obtain ⟨c, hc⟩ := rayToOrdinary_surjective F m hm C
  obtain ⟨a, ha, hcop, hcls⟩ := exists_integral_inverse_rayIdealClass F m hm c
  refine ⟨a, ha, hcop, ?_⟩
  rw [← rayToOrdinary_rayIdealClass hm a ha hcop c⁻¹ hcls, map_inv, hc]

def inverseOrdinaryClassCoprimeRepresentative (C : ClassGroup (𝓞 F)) :
    (Ideal (𝓞 F))⁰ :=
  ⟨Classical.choose (exists_integral_inverse_ordinaryClass_coprime F m hm C),
    mem_nonZeroDivisors_of_ne_zero
      (Classical.choose (Classical.choose_spec
        (exists_integral_inverse_ordinaryClass_coprime F m hm C)))⟩

theorem inverseOrdinaryClassCoprimeRepresentative_coprime (C : ClassGroup (𝓞 F)) :
    (inverseOrdinaryClassCoprimeRepresentative F m hm C : Ideal (𝓞 F)) ⊔ m = ⊤ := by
  exact (Classical.choose_spec (Classical.choose_spec
      (exists_integral_inverse_ordinaryClass_coprime F m hm C))).1

theorem mk_inverseOrdinaryClassCoprimeRepresentative (C : ClassGroup (𝓞 F)) :
    ClassGroup.mk F
      (FractionalIdeal.mk0 F (inverseOrdinaryClassCoprimeRepresentative F m hm C)) =
      C⁻¹ := by
  exact (Classical.choose_spec (Classical.choose_spec
      (exists_integral_inverse_ordinaryClass_coprime F m hm C))).2

theorem mk_traceDual_mul_modulus_inverseOrdinaryClassCoprimeRepresentative
    (C : ClassGroup (𝓞 F)) :
    ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
      (FractionalIdeal.mk0 F (inverseOrdinaryClassCoprimeRepresentative F m hm C) *
        rayIdealFractionalIdeal F m hm)) =
      ClassGroup.mk F (FractionalIdeal.mk0 F
        (inverseOrdinaryClassCoprimeRepresentative F m hm
          (ramifiedTraceDualClassEquiv F m hm C))) := by
  rw [mk_inverseOrdinaryClassCoprimeRepresentative]
  exact mk_traceDual_mul_modulus_of_inverse_class F m hm C _
      (mk_inverseOrdinaryClassCoprimeRepresentative F m hm C)

end Theta
end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.RayResidueIdealCoefficients
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

namespace ResidueCoefficientAux

theorem integral_lift (a : Ideal (𝓞 F)) (ha : a ≠ ⊥)
    (x : {x : F // x ∈ (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)}) :
    ∃ α : 𝓞 F, α ∈ a ∧ (algebraMap (𝓞 F) F) α = x.val := by
  exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp x.property

theorem coefficient_mul (a : Ideal (𝓞 F)) (ha : a ≠ ⊥)
    (x : {x : F // x ∈ (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)})
    (α : 𝓞 F) (hαx : (algebraMap (𝓞 F) F) α = x.val) :
    integralElementIdeal (rayIdealFractionalIdeal F a ha) x * a = Ideal.span {α} := by
  apply FractionalIdeal.coeIdeal_injective (K := F)
  change ((integralElementIdeal (rayIdealFractionalIdeal F a ha) x * a : Ideal (𝓞 F)) :
    FractionalIdeal (𝓞 F)⁰ F) = (Ideal.span {α} : FractionalIdeal (𝓞 F)⁰ F)
  rw [FractionalIdeal.coeIdeal_mul, integralElementIdeal_coe, ← hαx,
    ← FractionalIdeal.coeIdeal_span_singleton]
  change ((Ideal.span {α} : FractionalIdeal (𝓞 F)⁰ F) *
    (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
      rayIdealFractionalIdeal F a ha = _
  rw [mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, mul_one]

theorem quotient_unit_iff (m : Ideal (𝓞 F)) (α : 𝓞 F) :
    IsUnit (Ideal.Quotient.mk m α) ↔ Ideal.span {α} ⊔ m = ⊤ := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : 𝓞 F ⧸ m)
    have hab : α * β - 1 ∈ m := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_one, ← hu, hβ]
      simp
    apply (Ideal.eq_top_iff_one _).mpr
    have hαβ : α * β ∈ Ideal.span {α} ⊔ m :=
      Ideal.mem_sup_left (Ideal.mul_mem_right β _ (Ideal.subset_span (by simp)))
    have hd : α * β - 1 ∈ Ideal.span {α} ⊔ m := Ideal.mem_sup_right hab
    simpa using (Ideal.span {α} ⊔ m).sub_mem hαβ hd
  · intro h
    obtain ⟨β, γ, hγ, heq⟩ := Ideal.mem_span_singleton_sup.mp
      (show (1 : 𝓞 F) ∈ Ideal.span {α} ⊔ m by rw [h]; trivial)
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk m β, ?_⟩
    have ht := congrArg (Ideal.Quotient.mk m) heq
    rw [map_add, map_mul, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hγ,
      add_zero] at ht
    simpa [mul_comm] using ht

end ResidueCoefficientAux
private theorem span_coprime_of_unit (m : Ideal (𝓞 F)) (α : 𝓞 F)
    (hu : IsUnit (Ideal.Quotient.mk m α)) : Ideal.span {α} ⊔ m = ⊤ := by
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hc : α * z - 1 ∈ m := Ideal.Quotient.eq.mp (by simpa using hz)
  apply (Ideal.eq_top_iff_one _).mpr
  have h1 : α * z ∈ Ideal.span {α} ⊔ m :=
    Ideal.mem_sup_left (Ideal.mul_mem_right z _ (Ideal.subset_span (by simp)))
  have h2 := (Ideal.span {α} ⊔ m).sub_mem h1 (Ideal.mem_sup_right hc)
  simpa using h2
private theorem positive_empty (hF : NumberField.IsTotallyComplex F) (x : F) :
    ∀ φ : F →+* ℝ, 0 < φ x := by
  letI := hF
  intro φ
  exfalso
  apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal
    (Complex.ofRealHom.comp φ)
  ext y
  simp
private theorem principal_ray_compatible (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (α β : 𝓞 F) (hu : IsUnit (Ideal.Quotient.mk m α))
    (hres : Ideal.Quotient.mk m α = Ideal.Quotient.mk m β) :
    rayIdealClass F m hm (Ideal.span {α}) = rayIdealClass F m hm (Ideal.span {β}) := by
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hzα : Ideal.Quotient.mk m (α * z) = 1 := by simpa using hz
  have hzβ : Ideal.Quotient.mk m (β * z) = 1 := by simpa [← hres] using hz
  have hαz : α * z ≠ 0 := by
    intro he
    have : (1 : 𝓞 F ⧸ m) = 0 := by simpa [he] using hzα.symm
    exact hmt (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using this) |> (Ideal.eq_top_iff_one _).mpr)
  have hβz : β * z ≠ 0 := by
    intro he
    have : (1 : 𝓞 F ⧸ m) = 0 := by simpa [he] using hzβ.symm
    exact hmt (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using this) |> (Ideal.eq_top_iff_one _).mpr)
  have hzc : Ideal.span {z} ⊔ m = ⊤ := span_coprime_of_unit m z
    (⟨⟨Ideal.Quotient.mk m z, Ideal.Quotient.mk m α, by simpa [mul_comm] using hz, hz⟩, rfl⟩)
  have hzn : Ideal.span {z} ≠ ⊥ := by
    intro he
    exact hαz (by simp [Ideal.span_singleton_eq_bot.mp he])
  have hA := rayIdealClass_span F m hm (α*z) hαz (Ideal.Quotient.eq.mp (by simpa using hzα)) (positive_empty hF _)
  have hB := rayIdealClass_span F m hm (β*z) hβz (Ideal.Quotient.eq.mp (by simpa using hzβ)) (positive_empty hF _)
  rw [← Ideal.span_singleton_mul_span_singleton, rayIdealClass_mul,
    rayIdealClass_eq_some F m hm _ hzn hzc] at hA hB
  cases hca : rayIdealClass F m hm (Ideal.span {α}) with
  | none => simp [hca] at hA
  | some ca =>
    cases hcb : rayIdealClass F m hm (Ideal.span {β}) with
    | none => simp [hcb] at hB
    | some cb =>
      apply congrArg some
      have hAa : ca * (QuotientGroup.mk' _ (rayIdealClassRepresentative F m hm _ hzn hzc) : RayIdealClass F m hm) = 1 := Option.some.inj (by simpa [hca] using hA)
      have hBb : cb * (QuotientGroup.mk' _ (rayIdealClassRepresentative F m hm _ hzn hzc) : RayIdealClass F m hm) = 1 := Option.some.inj (by simpa [hcb] using hB)
      have hh := congrArg (fun c : RayIdealClass F m hm => c * (QuotientGroup.mk' _ (rayIdealClassRepresentative F m hm _ hzn hzc) : RayIdealClass F m hm)⁻¹) (hAa.trans hBb.symm)
      simpa only [mul_inv_cancel_right] using hh

variable (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η)

local notation "Iₐ" => rayIdealFractionalIdeal F a ha
local notation "M" => rayIdealFractionalIdeal F m hm
local notation "Rₐ" => coprimeIdealResidue F m a hm ha
local notation "Rₐˣ" => coprimeIdealResidueUnits F m a hm ha hcop hmt
local notation "πₐ" => fractionalIdealQuotientMk
  (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F)
include hF hcop hmt E

theorem coprimeIdealResidueUnits_lift_ne_zero
    (q : Rₐˣ) (x : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : πₐ x = q.val) : x.val ≠ 0 := by
  letI : Nontrivial (𝓞 F ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hmt
  intro hzero
  have hπzero : πₐ x = 0 :=
    (fractionalIdealQuotientMk_eq_zero_iff _ _ x).mpr (hzero ▸ (Iₐ * M).val.zero_mem)
  have hqzero : q.val = 0 := hx.symm.trans hπzero
  have hunit := q.property
  rw [hqzero, map_zero] at hunit
  exact not_isUnit_zero hunit

theorem coprimeIdealResidueUnits_integralElementIdeal_ne_bot
    (q : Rₐˣ) (x : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : πₐ x = q.val) : integralElementIdeal Iₐ x ≠ ⊥ := by
  have hxne := coprimeIdealResidueUnits_lift_ne_zero hF m a hm ha hcop hmt η E q x hx
  intro hbot
  have hz : FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val *
      (Iₐ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ = 0 := by
    rw [← integralElementIdeal_coe, hbot, FractionalIdeal.coeIdeal_bot]
  have hspan : FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val = 0 := by
    calc
      _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val *
          (Iₐ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * Iₐ := by
        rw [mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, mul_one]
      _ = 0 := by rw [hz, zero_mul]
  exact hxne (FractionalIdeal.spanSingleton_eq_zero_iff.mp hspan)

theorem coprimeIdealResidueUnits_integralElementIdeal_coprime
    (q : Rₐˣ) (x : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : πₐ x = q.val) : integralElementIdeal Iₐ x ⊔ m = ⊤ := by
  classical
  obtain ⟨α, hα, hαx⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp x.property
  have hxα : x = ⟨(algebraMap (𝓞 F) F) α, coprimeIdealResidue_mem a ha α hα⟩ :=
    Subtype.ext hαx.symm
  have hu : IsUnit (Ideal.Quotient.mk m α) := by
    have h := q.property
    rw [← hx, hxα, coprimeIdealResidueReduction_mk m a hm ha hcop α hα] at h
    exact h
  obtain ⟨u, hu⟩ := hu
  obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : 𝓞 F ⧸ m)
  have hab : α * β - 1 ∈ m := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, map_one, ← hu, hβ]
    simp
  have hprincipal : Ideal.span {α} ⊔ m = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hαβ : α * β ∈ Ideal.span {α} ⊔ m :=
      Ideal.mem_sup_left (Ideal.mul_mem_right β _ (Ideal.subset_span (by simp)))
    have hd : α * β - 1 ∈ Ideal.span {α} ⊔ m := Ideal.mem_sup_right hab
    simpa using (Ideal.span {α} ⊔ m).sub_mem hαβ hd
  have hproduct : integralElementIdeal Iₐ x * a = Ideal.span {α} := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    change ((integralElementIdeal Iₐ x * a : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) = (Ideal.span {α} : FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.coeIdeal_mul, integralElementIdeal_coe, ← hαx,
      ← FractionalIdeal.coeIdeal_span_singleton]
    change ((Ideal.span {α} : FractionalIdeal (𝓞 F)⁰ F) *
      (Iₐ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * Iₐ = _
    rw [mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, mul_one]
  apply top_unique
  rw [← hprincipal, ← hproduct]
  exact sup_le_sup_right Ideal.mul_le_left m

theorem ResidueCoefficientAux.unit_iff_support
    (x : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)}) :
    IsUnit (coprimeIdealResidueReduction F m a hm ha hcop (πₐ x)) ↔
      integralElementIdeal Iₐ x ≠ ⊥ ∧ integralElementIdeal Iₐ x ⊔ m = ⊤ := by
  constructor
  · intro hu
    let q : Rₐˣ := ⟨πₐ x, hu⟩
    exact ⟨coprimeIdealResidueUnits_integralElementIdeal_ne_bot
      hF m a hm ha hcop hmt η E q x rfl,
      coprimeIdealResidueUnits_integralElementIdeal_coprime
      hF m a hm ha hcop hmt η E q x rfl⟩
  · rintro ⟨_, hc⟩
    obtain ⟨α, hα, hαx⟩ := ResidueCoefficientAux.integral_lift a ha x
    have hxα : x = ⟨(algebraMap (𝓞 F) F) α, coprimeIdealResidue_mem a ha α hα⟩ :=
      Subtype.ext hαx.symm
    rw [hxα, coprimeIdealResidueReduction_mk m a hm ha hcop α hα]
    apply (ResidueCoefficientAux.quotient_unit_iff m α).mpr
    rw [← ResidueCoefficientAux.coefficient_mul a ha x α hαx,
      Ideal.mul_sup_eq_of_coprime_left hc]
    exact hcop

theorem ResidueCoefficientAux.ordinary_fiber
    (x : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
    (hn : integralElementIdeal Iₐ x ≠ ⊥) :
    ClassGroup.mk F (rayIdealFractionalIdeal F (integralElementIdeal Iₐ x) hn) =
      (ClassGroup.mk F Iₐ)⁻¹ := by
  have hp : ClassGroup.mk F
      (rayIdealFractionalIdeal F (integralElementIdeal Iₐ x) hn * Iₐ) = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    apply (FractionalIdeal.isPrincipal_iff _).mpr
    refine ⟨x.val, ?_⟩
    change (integralElementIdeal Iₐ x : FractionalIdeal (𝓞 F)⁰ F) *
      (Iₐ : FractionalIdeal (𝓞 F)⁰ F) = _
    rw [integralElementIdeal_coe, mul_assoc, ← Units.val_inv_eq_inv_val,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  rw [map_mul] at hp
  exact eq_inv_of_mul_eq_one_left hp

theorem coprimeIdealResidueUnits_rayIdealClass_lift_independent
    (q : Rₐˣ)
    (x y : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : πₐ x = q.val) (hy : πₐ y = q.val) :
    rayIdealClass F m hm (integralElementIdeal Iₐ x) =
      rayIdealClass F m hm (integralElementIdeal Iₐ y) := by
  obtain ⟨α, hα, hαx⟩ := ResidueCoefficientAux.integral_lift a ha x
  obtain ⟨β, hβ, hβy⟩ := ResidueCoefficientAux.integral_lift a ha y
  have hxα : x = ⟨algebraMap (𝓞 F) F α, coprimeIdealResidue_mem a ha α hα⟩ :=
    Subtype.ext hαx.symm
  have hyβ : y = ⟨algebraMap (𝓞 F) F β, coprimeIdealResidue_mem a ha β hβ⟩ :=
    Subtype.ext hβy.symm
  have hres : Ideal.Quotient.mk m α = Ideal.Quotient.mk m β := by
    have hh := congrArg (coprimeIdealResidueReduction F m a hm ha hcop) (hx.trans hy.symm)
    rw [hxα, hyβ, coprimeIdealResidueReduction_mk m a hm ha hcop α hα,
      coprimeIdealResidueReduction_mk m a hm ha hcop β hβ] at hh
    exact hh
  have hu : IsUnit (Ideal.Quotient.mk m α) := by
    have hh := q.property
    rw [← hx, hxα, coprimeIdealResidueReduction_mk m a hm ha hcop α hα] at hh
    exact hh
  have hp := principal_ray_compatible hF m hm hmt α β hu hres
  rw [← ResidueCoefficientAux.coefficient_mul a ha x α hαx,
    ← ResidueCoefficientAux.coefficient_mul a ha y β hβy,
    rayIdealClass_mul, rayIdealClass_mul,
    rayIdealClass_eq_some F m hm a ha hcop] at hp
  have hxn := coprimeIdealResidueUnits_integralElementIdeal_ne_bot hF m a hm ha hcop hmt η E q x hx
  have hxc := coprimeIdealResidueUnits_integralElementIdeal_coprime hF m a hm ha hcop hmt η E q x hx
  have hyn := coprimeIdealResidueUnits_integralElementIdeal_ne_bot hF m a hm ha hcop hmt η E q y hy
  have hyc := coprimeIdealResidueUnits_integralElementIdeal_coprime hF m a hm ha hcop hmt η E q y hy
  rw [rayIdealClass_eq_some F m hm _ hxn hxc,
    rayIdealClass_eq_some F m hm _ hyn hyc] at hp ⊢
  apply congrArg some
  have hh := congrArg (fun c : RayIdealClass F m hm => c *
    (QuotientGroup.mk' _ (rayIdealClassRepresentative F m hm a ha hcop) : RayIdealClass F m hm)⁻¹)
    (Option.some.inj hp)
  simpa only [mul_inv_cancel_right] using hh

theorem integralElementIdeal_coefficient_congr
    (x y : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
    (hxy : x.val - y.val ∈ ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F)) :
    η (integralElementIdeal Iₐ x) = η (integralElementIdeal Iₐ y) := by
  classical
  have heq : πₐ x = πₐ y := by
    apply sub_eq_zero.mp
    rw [← map_sub, fractionalIdealQuotientMk_eq_zero_iff]
    exact hxy
  by_cases hu : IsUnit (coprimeIdealResidueReduction F m a hm ha hcop (πₐ x))
  · let q : Rₐˣ := ⟨πₐ x, hu⟩
    rw [E.descent, E.descent,
      coprimeIdealResidueUnits_rayIdealClass_lift_independent
        hF m a hm ha hcop hmt η E q x y rfl heq.symm]
  · have hv : ¬ IsUnit (coprimeIdealResidueReduction F m a hm ha hcop (πₐ y)) := by
      simpa only [heq] using hu
    have hn (z : {z : F // z ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
        (hz : ¬ IsUnit (coprimeIdealResidueReduction F m a hm ha hcop (πₐ z))) :
        rayIdealClass F m hm (integralElementIdeal Iₐ z) = none := by
      apply rayIdealClass_eq_none
      have hs := (ResidueCoefficientAux.unit_iff_support hF m a hm ha hcop hmt η E z).not.mp hz
      tauto
    rw [E.descent, E.descent, hn x hu, hn y hv]

omit hF hcop hmt E

def coprimeIdealResidueCoefficient (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η) : coprimeIdealResidue F m a hm ha → ℂ := by
  exact fun q => η (integralElementIdeal (rayIdealFractionalIdeal F a ha)
    (Classical.choose (fractionalIdealQuotientMk_surjective
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
      ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) q)))

def coprimeIdealResidueRayClass (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    coprimeIdealResidueUnits F m a hm ha hcop hmt →
      {c : RayIdealClass F m hm //
        rayToOrdinary F m hm c = (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹} := by
  intro q
  let η₀ := rayCharacterOfGroupCharacter F m hm 1
  let E₀ := chooseRayCharacterData (hm := hm) η₀
  let x := Classical.choose (fractionalIdealQuotientMk_surjective
    (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
    ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F) q.val)
  have hx := Classical.choose_spec (fractionalIdealQuotientMk_surjective
    (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
    ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F) q.val)
  have hn := coprimeIdealResidueUnits_integralElementIdeal_ne_bot
    hF m a hm ha hcop hmt η₀ E₀ q x hx
  have hc := coprimeIdealResidueUnits_integralElementIdeal_coprime
    hF m a hm ha hcop hmt η₀ E₀ q x hx
  refine ⟨QuotientGroup.mk' _ (rayIdealClassRepresentative F m hm _ hn hc), ?_⟩
  rw [rayToOrdinary_rayIdealClass hm _ hn hc _
    (rayIdealClass_eq_some F m hm _ hn hc)]
  exact ResidueCoefficientAux.ordinary_fiber hF m a hm ha hcop hmt η₀ E₀ x hn

include hF hcop hmt E

local notation "κₐ" => coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E
local notation "rₐ" => coprimeIdealResidueRayClass hF m a hm ha hcop hmt

@[simp] theorem coprimeIdealResidueCoefficient_mk
    (x : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)}) :
    κₐ (πₐ x) = η (integralElementIdeal Iₐ x) := by
  classical
  let y := Classical.choose (fractionalIdealQuotientMk_surjective
    (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F) (πₐ x))
  have hy : πₐ y = πₐ x := Classical.choose_spec (fractionalIdealQuotientMk_surjective
    (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F) (πₐ x))
  apply integralElementIdeal_coefficient_congr hF m a hm ha hcop hmt η E y x
  exact (fractionalIdealQuotientMk_eq_zero_iff _ _ (y-x)).mp (by
    rw [map_sub, hy, sub_self])

theorem coprimeIdealResidueCoefficient_eq_zero_of_not_isUnit
    (q : Rₐ) (hq : ¬ IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q)) :
    κₐ q = 0 := by
  classical
  obtain ⟨x, hx⟩ := fractionalIdealQuotientMk_surjective
    (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F) q
  have hs : ¬ (integralElementIdeal Iₐ x ≠ ⊥ ∧ integralElementIdeal Iₐ x ⊔ m = ⊤) := by
    intro h
    apply hq
    rw [← hx]
    exact (ResidueCoefficientAux.unit_iff_support hF m a hm ha hcop hmt η E x).mpr h
  have he : integralElementIdeal Iₐ x = ⊥ ∨ integralElementIdeal Iₐ x ⊔ m ≠ ⊤ := by
    tauto
  rw [← hx, coprimeIdealResidueCoefficient_mk, E.descent,
    rayIdealClass_eq_none F m hm _ he]

theorem coprimeIdealResidueRayClass_lift
    (q : Rₐˣ) (x : {x : F // x ∈ (Iₐ : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : πₐ x = q.val) :
    rayIdealClass F m hm (integralElementIdeal Iₐ x) = some (rₐ q).val := by
  classical
  let y := Classical.choose (fractionalIdealQuotientMk_surjective
    (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F) q.val)
  have hy : πₐ y = q.val := Classical.choose_spec (fractionalIdealQuotientMk_surjective
    (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F) q.val)
  rw [coprimeIdealResidueUnits_rayIdealClass_lift_independent hF m a hm ha hcop hmt η E q x y hx hy]
  exact rayIdealClass_eq_some F m hm _ _ _

theorem coprimeIdealResidueCoefficient_eq_character (q : Rₐˣ) :
    κₐ q.val = E.ψ (rₐ q).val := by
  obtain ⟨x, hx⟩ := fractionalIdealQuotientMk_surjective
    (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F) q.val
  rw [← hx, coprimeIdealResidueCoefficient_mk, E.descent,
    coprimeIdealResidueRayClass_lift hF m a hm ha hcop hmt η E q x hx]

theorem coprimeIdealResidueRayClass_unit_invariant :
    letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
    ∀ (ε : residueUnitImage F m) (q : Rₐˣ), rₐ (ε • q) = rₐ q := by
  letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
  intro ε q
  obtain ⟨u, hu⟩ := ε.property
  obtain ⟨x, hx⟩ := fractionalIdealQuotientMk_surjective
    (Iₐ : FractionalIdeal (𝓞 F)⁰ F) ((Iₐ * M) : FractionalIdeal (𝓞 F)⁰ F) q.val
  let y := (u : 𝓞 F) • x
  have hy : πₐ y = (ε • q).val := by
    apply (coprimeIdealResidueReduction F m a hm ha hcop).injective
    have hact := coprimeIdealResidueUnitAction_apply m a hm ha hcop hmt ε q
    have hb := congrArg (fun v : (𝓞 F ⧸ m)ˣ => (v : 𝓞 F ⧸ m)) hact
    simp only [coprimeIdealResidueUnitsEquiv_coe, Units.val_mul] at hb
    rw [hb, ← hu]
    change coprimeIdealResidueReduction F m a hm ha hcop (πₐ ((u : 𝓞 F) • x)) = _
    rw [map_smul, map_smul, hx]
    rfl
  have hi : integralElementIdeal Iₐ y = integralElementIdeal Iₐ x := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    change (integralElementIdeal Iₐ y : FractionalIdeal (𝓞 F)⁰ F) =
      (integralElementIdeal Iₐ x : FractionalIdeal (𝓞 F)⁰ F)
    rw [integralElementIdeal_coe, integralElementIdeal_coe]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ ((algebraMap (𝓞 F) F) u.val * x.val) * _ = _
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
      ← FractionalIdeal.coeIdeal_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top, one_mul]
  apply Subtype.ext
  apply Option.some.inj
  rw [← coprimeIdealResidueRayClass_lift hF m a hm ha hcop hmt η E (ε • q) y hy,
    ← coprimeIdealResidueRayClass_lift hF m a hm ha hcop hmt η E q x hx, hi]

end DedekindZetaZeroFree.Hecke.Theta

end

end
