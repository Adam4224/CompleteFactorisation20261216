-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0352
public import DZ436.P0354

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteHeisenberg.PolarizationsAndInducedDescent
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TorusFinitePolarizations
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open KPGlobalTorusFiniteStages TorusFiniteCenterQuotient

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : CompatibleModelData F ζ hζ) (L : Level F ζ hζ C)

local instance : Fintype (symplecticQuotient F ζ hζ C L) :=
  @Fintype.ofFinite _ (quotient_finite F ζ hζ C L)

private theorem root_four (ε : rootsOfUnity 3 F) : ε ^ 4 = ε := by
  have hp : ε ^ 3 = 1 := by apply Subtype.ext; exact ε.property
  rw [pow_succ, hp, one_mul]
private theorem maximal_transfer
    (T : FinitePolarization.HeisenbergData (H F ζ hζ C L) (symplecticQuotient F ζ hζ C L))
    (hp : ∀ x y, T.pairing x y = ordinaryRoots F ζ hζ (stagePairing F ζ hζ C L x y ^ 4))
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hA : KPGlobalProductPolarizationCharacter.IsMaximalIsotropic F (stagePairing F ζ hζ C L) A) :
    FinitePolarization.IsMaximalIsotropic T.pairing A := by
  have he (x y) : T.pairing x y = 1 ↔ stagePairing F ζ hζ C L x y = 1 := by
    rw [hp, root_four]
    constructor
    · intro hh; apply ordinaryRoots_injective F ζ hζ; simpa using hh
    · intro hh; rw [hh, map_one]
  exact ⟨fun x hx y hy => (he x y).mpr (hA.1 x hx y hy),
    fun N hN hi => hA.2 N hN (fun x hx y hy => (he x y).mp (hi x hx y hy))⟩

private theorem projection_mk (x : stageDomain F ζ hζ C L) :
    projection F ζ hζ C L (QuotientGroup.mk x) = domainProjection F ζ hζ C L x := rfl

private theorem rational_factor (x : stageDomain F ζ hζ C L)
    (hx : domainProjection F ζ hζ C L x ∈ rationalPolarization F ζ hζ C L) :
    ∃ (r : (R F ζ hζ).comap (stageDomain F ζ hζ C L).subtype)
      (k : phaseGroup F ζ hζ C L), x = r.val * phaseElement F ζ hζ C L k := by
  obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp hx
  obtain ⟨t, ht⟩ := KPGlobalTorusFiniteStagesCofinality.finiteTorusClassProjection_surjective F ζ hζ a.val
  have ht' : pD F ζ hζ t.val = a.val := ht
  have hr : t.val ∈ R F ζ hζ := by
    change t.val ∈ KPGlobalCenterRationalCharacter.R F ζ hζ
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage]
    change pD F ζ hζ t.val ∈ A F
    rw [ht']; exact ha.1
  let r : (R F ζ hζ).comap (stageDomain F ζ hζ C L).subtype :=
    ⟨⟨t.val, by change pD F ζ hζ t.val ∈ annihilator F ζ hζ L.K; rw [ht']; exact a.property⟩, hr⟩
  have hk : pD F ζ hζ (r.val⁻¹ * x).val ∈ L.K := by
    have hh : QuotientGroup.mk a = QuotientGroup.mk (⟨pD F ζ hζ x.val, x.property⟩ : annihilator F ζ hζ L.K) := he
    have hh' := QuotientGroup.eq.mp hh
    change a.val⁻¹ * pD F ζ hζ x.val ∈ L.K at hh'
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    change (pD F ζ hζ t.val)⁻¹ * pD F ζ hζ x.val ∈ L.K
    rwa [ht']
  exact ⟨r, ⟨(r.val⁻¹ * x).val, hk⟩, by apply Subtype.ext; simp [phaseElement, r]⟩

private theorem product_mem (x : stageDomain F ζ hζ C L) :
    domainProjection F ζ hζ C L x ∈ productPolarization F ζ hζ C L ↔ x.val ∈ B F ζ hζ C := by
  constructor
  · intro hx
    obtain ⟨m, hm, he⟩ := Subgroup.mem_map.mp hx
    have hh : QuotientGroup.mk m = QuotientGroup.mk (⟨pD F ζ hζ x.val, x.property⟩ : annihilator F ζ hζ L.K) := he
    have hk' := QuotientGroup.eq.mp hh
    have hk : m.val⁻¹ * pD F ζ hζ x.val ∈ L.K := hk'
    change pD F ζ hζ x.val ∈ M F ζ hζ C
    have hh' := (M F ζ hζ C).mul_mem hm (L.inside hk)
    simpa only [Subgroup.subtype_apply, mul_inv_cancel_left] using hh'
  · intro hx
    exact Subgroup.mem_map.mpr ⟨⟨pD F ζ hζ x.val, x.property⟩, hx, rfl⟩

 abbrev QR (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :=
  Q.H.comap (stageDomain F ζ hζ C L).subtype
 abbrev qChar (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) : QR F ζ hζ C L Q →* ℂˣ :=
  Q.character.toMonoidHom.comp ((stageDomain F ζ hζ C L).subtype.restrict (fun _ hx => hx))

private theorem qchar_phase (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ C)
    (u : QR F ζ hζ C L Q) (k : phaseGroup F ζ hζ C L)
    (he : u.val = phaseElement F ζ hζ C L k) :
    qChar F ζ hζ C L Q u = phaseCharacter F ζ hζ C L k := by
  rcases hQ with rfl | rfl
  · exact (compatibleAdjustment_agrees F ζ hζ C
      ⟨k.val, phase_inside_product F ζ hζ C L k.property⟩
      ⟨u.val.val, u.property⟩ (congrArg Subtype.val he).symm).symm
  · apply congrArg (productUnitCharacter F ζ hζ C C.adjustment)
    apply Subtype.ext
    change u.val.val = k.val
    exact congrArg Subtype.val he

 theorem q_project (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L))
    (u : QR F ζ hζ C L Q) : domainProjection F ζ hζ C L u.val ∈ A := by
  rcases hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Subgroup.mem_map.mpr ⟨⟨pD F ζ hζ u.val.val, u.val.property⟩,
      ⟨by
        have hu := u.property
        change u.val.val ∈ KPGlobalCenterRationalCharacter.R F ζ hζ at hu
        rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage] at hu
        exact hu, u.val.property⟩, rfl⟩
  · exact (product_mem F ζ hζ C L u.val).mpr u.property

private theorem q_factor (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L))
    (x : stageDomain F ζ hζ C L) (hx : domainProjection F ζ hζ C L x ∈ A) :
    ∃ (u : QR F ζ hζ C L Q) (k : phaseGroup F ζ hζ C L),
      x = u.val * phaseElement F ζ hζ C L k := by
  rcases hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rational_factor F ζ hζ C L x hx
  · exact ⟨⟨x, (product_mem F ζ hζ C L x).mp hx⟩, 1, by simp [phaseElement]⟩

private theorem phase_kernel_char (x : stageDomain F ζ hζ C L)
    (hx : x ∈ phaseKernel F ζ hζ C L) :
    ∃ k : phaseGroup F ζ hζ C L, x = phaseElement F ζ hζ C L k ∧
      phaseCharacter F ζ hζ C L k = 1 := by
  obtain ⟨k, hk, he⟩ := hx
  exact ⟨k, he.symm, hk⟩

 def combined (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    QR F ζ hζ C L Q × phaseGroup F ζ hζ C L →* stageDomain F ζ hζ C L :=
  (QR F ζ hζ C L Q).subtype.noncommCoprod (phaseInclusion F ζ hζ C L)
    (fun u k => (phaseInclusion_central F ζ hζ C L k u.val).symm)

 def combinedChar (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    QR F ζ hζ C L Q × phaseGroup F ζ hζ C L →* ℂˣ :=
  (qChar F ζ hζ C L Q).noncommCoprod (phaseCharacter F ζ hζ C L) (fun _ _ => Commute.all _ _)

 theorem combined_kernel (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ C)
    (v : QR F ζ hζ C L Q × phaseGroup F ζ hζ C L)
    (hv : combined F ζ hζ C L Q v ∈ phaseKernel F ζ hζ C L) :
    combinedChar F ζ hζ C L Q v = 1 := by
  obtain ⟨k, hk, hχ⟩ := phase_kernel_char F ζ hζ C L _ hv
  have hu : v.1.val = phaseElement F ζ hζ C L (k * v.2⁻¹) := by
    change v.1.val * phaseElement F ζ hζ C L v.2 = phaseElement F ζ hζ C L k at hk
    apply Subtype.ext
    have hh := congrArg (fun x : stageDomain F ζ hζ C L => x * (phaseElement F ζ hζ C L v.2)⁻¹) hk
    have hh' := congrArg Subtype.val hh
    simpa [phaseElement, mul_assoc] using hh'
  change qChar F ζ hζ C L Q v.1 * phaseCharacter F ζ hζ C L v.2 = 1
  rw [qchar_phase F ζ hζ C L Q hQ _ _ hu, map_mul, map_inv, hχ, one_mul, inv_mul_cancel]

 def combinedQuotient (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L)) :
    QR F ζ hζ C L Q × phaseGroup F ζ hζ C L →* A.comap (projection F ζ hζ C L) :=
  (((QuotientGroup.mk' _).comp (combined F ζ hζ C L Q))).codRestrict _ (by
    intro v
    change domainProjection F ζ hζ C L (v.1.val * phaseElement F ζ hζ C L v.2) ∈ A
    rw [map_mul]
    have hk : domainProjection F ζ hζ C L (phaseElement F ζ hζ C L v.2) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [domainProjection_kernel]
      exact v.2.property
    rw [hk, mul_one]
    exact q_project F ζ hζ C L Q A hQ v.1)

 theorem combinedQuotient_surj (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L)) :
    Function.Surjective (combinedQuotient F ζ hζ C L Q A hQ) := by
  intro a
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.val
  have hxa : domainProjection F ζ hζ C L x ∈ A := by
    rw [← projection_mk, hx]; exact a.property
  obtain ⟨u, k, he⟩ := q_factor F ζ hζ C L Q A hQ x hxa
  exact ⟨(u,k), Subtype.ext (by change QuotientGroup.mk (u.val * phaseElement F ζ hζ C L k) = a.val; rw [← he, hx])⟩

 def descendedChar (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L)) :
    A.comap (projection F ζ hζ C L) →* ℂˣ :=
  (combinedQuotient F ζ hζ C L Q A hQ).liftOfSurjective
    (combinedQuotient_surj F ζ hζ C L Q A hQ) ⟨combinedChar F ζ hζ C L Q, by
      intro v hv
      apply combined_kernel F ζ hζ C L Q (hQ.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      apply (QuotientGroup.eq_one_iff _).mp
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hv)⟩

private theorem descendedChar_formula (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L))
    (v : QR F ζ hζ C L Q × phaseGroup F ζ hζ C L) :
    descendedChar F ζ hζ C L Q A hQ (combinedQuotient F ζ hζ C L Q A hQ v) =
      qChar F ζ hζ C L Q v.1 * phaseCharacter F ζ hζ C L v.2 :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

private theorem char_q (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L))
    (u : QR F ζ hζ C L Q) :
    descendedChar F ζ hζ C L Q A hQ
      ⟨QuotientGroup.mk u.val, q_project F ζ hζ C L Q A hQ u⟩ = qChar F ζ hζ C L Q u := by
  have hh := descendedChar_formula F ζ hζ C L Q A hQ (u,1)
  have he : combinedQuotient F ζ hζ C L Q A hQ (u,1) = ⟨QuotientGroup.mk u.val, q_project F ζ hζ C L Q A hQ u⟩ := by
    apply Subtype.ext
    change QuotientGroup.mk (u.val * phaseElement F ζ hζ C L 1) = QuotientGroup.mk u.val
    have hh : phaseElement F ζ hζ C L (1 : phaseGroup F ζ hζ C L) = 1 := Subtype.ext rfl
    rw [hh, mul_one]
  rw [he, map_one, mul_one] at hh
  exact hh

private theorem char_phase (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L))
    (k : phaseGroup F ζ hζ C L) (hk : projection F ζ hζ C L (QuotientGroup.mk (phaseElement F ζ hζ C L k)) ∈ A) :
    descendedChar F ζ hζ C L Q A hQ ⟨QuotientGroup.mk (phaseElement F ζ hζ C L k), hk⟩ = phaseCharacter F ζ hζ C L k := by
  have hh := descendedChar_formula F ζ hζ C L Q A hQ (1,k)
  have he : combinedQuotient F ζ hζ C L Q A hQ (1,k) = ⟨QuotientGroup.mk (phaseElement F ζ hζ C L k), hk⟩ := by
    apply Subtype.ext
    change QuotientGroup.mk (1 * phaseElement F ζ hζ C L k) = QuotientGroup.mk (phaseElement F ζ hζ C L k)
    rw [one_mul]
  rw [he, map_one, one_mul] at hh
  exact hh

 theorem sections_congr (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : RestrictedSections F ζ hζ C L Q) (x y : stageDomain F ζ hζ C L)
    (hxy : (QuotientGroup.mk x : H F ζ hζ C L) = QuotientGroup.mk y) : f.val x = f.val y := by
  have hk := QuotientGroup.eq.mp hxy
  obtain ⟨k, he, hχ⟩ := phase_kernel_char F ζ hζ C L _ hk
  have hy : y = x * phaseElement F ζ hζ C L k := by rw [← he]; simp
  rw [hy, f.property.2, hχ, Units.val_one, one_mul]

 def sectionLift (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : RestrictedSections F ζ hζ C L Q) : H F ζ hζ C L → ℂ :=
  Quotient.lift f.val (by
    intro x y hxy
    apply sections_congr F ζ hζ C L Q f x y
    exact Quotient.sound hxy)

private theorem sectionLift_mk (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : RestrictedSections F ζ hζ C L Q) (x : stageDomain F ζ hζ C L) :
    sectionLift F ζ hζ C L Q f (QuotientGroup.mk x) = f.val x := rfl

 theorem sectionLift_covariance (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L))
    (f : RestrictedSections F ζ hζ C L Q) :
    sectionLift F ζ hζ C L Q f ∈ FinitePolarization.inducedSpace
      (A.comap (projection F ζ hζ C L)) (descendedChar F ζ hζ C L Q A hQ) := by
    intro a g
    obtain ⟨v, rfl⟩ := combinedQuotient_surj F ζ hζ C L Q A hQ a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    change sectionLift F ζ hζ C L Q f (QuotientGroup.mk (v.1.val * phaseElement F ζ hζ C L v.2) * QuotientGroup.mk x) = _
    rw [← QuotientGroup.mk_mul, sectionLift_mk, descendedChar_formula, sectionLift_mk]
    have he : (v.1.val * phaseElement F ζ hζ C L v.2) * x =
        (v.1.val * x) * phaseElement F ζ hζ C L v.2 := by
      have hc : phaseElement F ζ hζ C L v.2 * x = x * phaseElement F ζ hζ C L v.2 := (phaseInclusion_central F ζ hζ C L v.2 x).eq
      rw [mul_assoc, hc, ← mul_assoc]
    rw [he, f.property.2, f.property.1, Units.val_mul]
    change (phaseCharacter F ζ hζ C L v.2 : ℂ) * ((qChar F ζ hζ C L Q v.1 : ℂ) * f.val x) = _
    ring

 def descentMap (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L)) :
    RestrictedSections F ζ hζ C L Q →ₗ[ℂ]
      FinitePolarization.inducedSpace (A.comap (projection F ζ hζ C L)) (descendedChar F ζ hζ C L Q A hQ) where
  toFun f := ⟨sectionLift F ζ hζ C L Q f, sectionLift_covariance F ζ hζ C L Q A hQ f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

 theorem descent_bijective (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L)) :
    Function.Bijective (descentMap F ζ hζ C L Q A hQ) := by
  constructor
  · intro f g he
    apply Subtype.ext
    funext x
    exact congrArg (fun f => f.val (QuotientGroup.mk x)) he
  · intro f
    let g : RestrictedSections F ζ hζ C L Q := ⟨fun x => f.val (QuotientGroup.mk x), by
      constructor
      · intro u x
        change f.val (QuotientGroup.mk (u.val * x)) = _
        rw [QuotientGroup.mk_mul]
        rw [f.property ⟨QuotientGroup.mk u.val, q_project F ζ hζ C L Q A hQ u⟩, char_q]
        rfl
      · intro k x
        have hk : projection F ζ hζ C L (QuotientGroup.mk (phaseElement F ζ hζ C L k)) ∈ A := by
          change domainProjection F ζ hζ C L (phaseElement F ζ hζ C L k) ∈ A
          have hh : domainProjection F ζ hζ C L (phaseElement F ζ hζ C L k) = 1 := by
            apply MonoidHom.mem_ker.mp
            rw [domainProjection_kernel]; exact k.property
          rw [hh]; exact A.one_mem
        have hc : x * phaseElement F ζ hζ C L k = phaseElement F ζ hζ C L k * x := (phaseInclusion_central F ζ hζ C L k x).symm.eq
        change f.val (QuotientGroup.mk (x * phaseElement F ζ hζ C L k)) = _
        rw [hc, QuotientGroup.mk_mul]
        rw [f.property ⟨QuotientGroup.mk (phaseElement F ζ hζ C L k), hk⟩, char_phase]⟩
    refine ⟨g, ?_⟩
    apply Subtype.ext
    funext x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

 def descentEquiv (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L)) :=
  LinearEquiv.ofBijective (descentMap F ζ hζ C L Q A hQ) (descent_bijective F ζ hζ C L Q A hQ)

private theorem descended_central (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Subgroup (symplecticQuotient F ζ hζ C L))
    (hQ : (Q = rationalModel F ζ hζ ∧ A = rationalPolarization F ζ hζ C L) ∨
      (Q = productModel F ζ hζ C ∧ A = productPolarization F ζ hζ C L))
    (a : A.comap (projection F ζ hζ C L)) (ha : a.val ∈ center F ζ hζ C L) :
    descendedChar F ζ hζ C L Q A hQ a = centerCharacter F ζ hζ C L ⟨a.val, ha⟩ := by
  obtain ⟨k, hk⟩ := phaseToCenter_surjective F ζ hζ C L ⟨a.val, ha⟩
  have hv : QuotientGroup.mk (phaseElement F ζ hζ C L k) = a.val := congrArg Subtype.val hk
  have hm : projection F ζ hζ C L (QuotientGroup.mk (phaseElement F ζ hζ C L k)) ∈ A := hv.symm ▸ a.property
  have he : a = ⟨QuotientGroup.mk (phaseElement F ζ hζ C L k), hm⟩ := Subtype.ext hv.symm
  calc
    _ = descendedChar F ζ hζ C L Q A hQ ⟨QuotientGroup.mk (phaseElement F ζ hζ C L k), hm⟩ := congrArg _ he
    _ = phaseCharacter F ζ hζ C L k := char_phase F ζ hζ C L Q A hQ k hm
    _ = _ := (centerCharacter_phase F ζ hζ C L k).symm.trans (congrArg _ hk)

private theorem descended_agree (a : H F ζ hζ C L)
    (ha : projection F ζ hζ C L a ∈ rationalPolarization F ζ hζ C L)
    (hb : projection F ζ hζ C L a ∈ productPolarization F ζ hζ C L) :
    descendedChar F ζ hζ C L (rationalModel F ζ hζ) (rationalPolarization F ζ hζ C L) (Or.inl ⟨rfl,rfl⟩) ⟨a,ha⟩ =
    descendedChar F ζ hζ C L (productModel F ζ hζ C) (productPolarization F ζ hζ C L) (Or.inr ⟨rfl,rfl⟩) ⟨a,hb⟩ := by
  obtain ⟨v,hv⟩ := combinedQuotient_surj F ζ hζ C L (rationalModel F ζ hζ) (rationalPolarization F ζ hζ C L) (Or.inl ⟨rfl,rfl⟩) ⟨a,ha⟩
  have hx : QuotientGroup.mk (v.1.val * phaseElement F ζ hζ C L v.2) = a := congrArg Subtype.val hv
  have hxb : (v.1.val * phaseElement F ζ hζ C L v.2).val ∈ B F ζ hζ C := by
    apply (product_mem F ζ hζ C L _).mp
    rw [← projection_mk, hx]; exact hb
  have hub : v.1.val.val ∈ B F ζ hζ C := by
    have hh := (B F ζ hζ C).mul_mem hxb ((B F ζ hζ C).inv_mem (phase_inside_product F ζ hζ C L v.2.property))
    simpa only [Subgroup.coe_mul, phaseElement, mul_inv_cancel_right] using hh
  let uB : QR F ζ hζ C L (productModel F ζ hζ C) := ⟨v.1.val, hub⟩
  have hp : combinedQuotient F ζ hζ C L (productModel F ζ hζ C) (productPolarization F ζ hζ C L) (Or.inr ⟨rfl,rfl⟩) (uB,v.2) = ⟨a,hb⟩ := Subtype.ext hx
  rw [← hv, descendedChar_formula, ← hp, descendedChar_formula]
  have he : qChar F ζ hζ C L (rationalModel F ζ hζ) v.1 = qChar F ζ hζ C L (productModel F ζ hζ C) uB := by
    exact (compatibleAdjustment_agrees F ζ hζ C ⟨v.1.val.val, hub⟩ ⟨v.1.val.val,v.1.property⟩ rfl).symm
  rw [he]

 abbrev rationalPre : Subgroup (stageDomain F ζ hζ C L) :=
  (R F ζ hζ).comap (stageDomain F ζ hζ C L).subtype

 abbrev productPre : Subgroup (stageDomain F ζ hζ C L) :=
  (B F ζ hζ C).comap (stageDomain F ζ hζ C L).subtype

private lemma mem_rationalPre {x : stageDomain F ζ hζ C L} :
    x ∈ rationalPre F ζ hζ C L ↔ pD F ζ hζ x.val ∈ A F := by
  constructor
  · intro hx
    have hx' : (stageDomain F ζ hζ C L).subtype x ∈
        KPGlobalCenterRationalCharacter.R F ζ hζ := hx
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage] at hx'
    exact hx'
  · intro hx
    change (stageDomain F ζ hζ C L).subtype x ∈ KPGlobalCenterRationalCharacter.R F ζ hζ
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage]
    exact hx

private lemma mem_productPre {x : stageDomain F ζ hζ C L} :
    x ∈ productPre F ζ hζ C L ↔ pD F ζ hζ x.val ∈ M F ζ hζ C := by
  rw [productPre, Subgroup.mem_comap]
  rfl

private lemma mem_phaseInDomain {x : stageDomain F ζ hζ C L} :
    x ∈ phaseInDomain F ζ hζ C L ↔ pD F ζ hζ x.val ∈ L.K :=
  Iff.rfl

private lemma rationalPre_inf_phase_le_ker :
    rationalPre F ζ hζ C L ⊓ phaseInDomain F ζ hζ C L ≤
      ((pD F ζ hζ).ker).comap (stageDomain F ζ hζ C L).subtype := by
  intro x hx
  rw [Subgroup.mem_comap, MonoidHom.mem_ker]
  have h1 : pD F ζ hζ x.val ∈ A F := (mem_rationalPre F ζ hζ C L).mp hx.1
  have h2 : pD F ζ hζ x.val ∈ L.K := (mem_phaseInDomain F ζ hζ C L).mp hx.2
  have h3 : pD F ζ hζ x.val ∈ L.K ⊓ A F := ⟨h2, h1⟩
  rw [L.transverse] at h3
  exact h3

theorem actual_polarizations_descent
    (T : FinitePolarization.HeisenbergData
      (H F ζ hζ C L) (symplecticQuotient F ζ hζ C L))
    (hC : T.C = center F ζ hζ C L)
    (hπ : T.π = projection F ζ hζ C L)
    (hω : ∀ z : T.C, T.ω z = centerCharacter F ζ hζ C L
      ⟨z.val, hC ▸ z.property⟩)
    (hpairing : ∀ x y, T.pairing x y = ordinaryRoots F ζ hζ
      (stagePairing F ζ hζ C L x y ^ 4)) :
    ∃ P : FinitePolarization.PolarizationData T,
      P.L = rationalPolarization F ζ hζ C L ∧
      P.N = productPolarization F ζ hζ C L ∧
      ∃ eR : RestrictedSections F ζ hζ C L (rationalModel F ζ hζ) ≃ₗ[ℂ]
        FinitePolarization.inducedSpace (P.L.comap T.π) P.χL,
      ∃ eB : RestrictedSections F ζ hζ C L (productModel F ζ hζ C) ≃ₗ[ℂ]
        FinitePolarization.inducedSpace (P.N.comap T.π) P.χN,
        (∀ f x, (eR f).val (QuotientGroup.mk x) = f.val x) ∧
        (∀ f x, (eB f).val (QuotientGroup.mk x) = f.val x) := by
  rcases T with ⟨Z, hZ, π, hsur, hker, hexp, ω, hfaith, pairing, halt, hperfect, hcomm, hcommχ⟩
  dsimp only at hC hπ hω hpairing ⊢
  subst π
  subst Z
  let TR : FinitePolarization.HeisenbergData (H F ζ hζ C L) (symplecticQuotient F ζ hζ C L) :=
    ⟨center F ζ hζ C L, hZ, projection F ζ hζ C L, hsur, hker, hexp, ω, hfaith, pairing, halt, hperfect, hcomm, hcommχ⟩
  let P : FinitePolarization.PolarizationData TR :=
    { L := rationalPolarization F ζ hζ C L
      N := productPolarization F ζ hζ C L
      maximal_L := maximal_transfer F ζ hζ C L TR hpairing _ (rational_maximal_isotropic F ζ hζ C L)
      maximal_N := maximal_transfer F ζ hζ C L TR hpairing _ (product_maximal_isotropic F ζ hζ C L)
      χL := descendedChar F ζ hζ C L (rationalModel F ζ hζ) (rationalPolarization F ζ hζ C L) (Or.inl ⟨rfl,rfl⟩)
      χN := descendedChar F ζ hζ C L (productModel F ζ hζ C) (productPolarization F ζ hζ C L) (Or.inr ⟨rfl,rfl⟩)
      central_L := by
        intro a ha
        exact (descended_central F ζ hζ C L _ _ (Or.inl ⟨rfl,rfl⟩) a ha).trans (hω ⟨a.val,ha⟩).symm
      central_N := by
        intro a ha
        exact (descended_central F ζ hζ C L _ _ (Or.inr ⟨rfl,rfl⟩) a ha).trans (hω ⟨a.val,ha⟩).symm
      agree_on_intersection := descended_agree F ζ hζ C L }
  refine ⟨P, rfl, rfl,
    descentEquiv F ζ hζ C L (rationalModel F ζ hζ) (rationalPolarization F ζ hζ C L) (Or.inl ⟨rfl,rfl⟩),
    descentEquiv F ζ hζ C L (productModel F ζ hζ C) (productPolarization F ζ hζ C L) (Or.inr ⟨rfl,rfl⟩), ?_, ?_⟩
  · intro f x; rfl
  · intro f x; rfl

end
end DedekindZetaZeroFree.TorusFinitePolarizations

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.PeriodizationAndAveraging
section






open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPGlobalTorusFunctionData
attribute [local instance] modelTopology

def periodization (C : ModelData F ζ hζ) :
    ProductSmooth F ζ hζ C →L[ℂ] RationalSmooth F ζ hζ := by
  let s := (rational_representatives_exist F ζ hζ C).choose
  exact ⟨smoothPeriodization F ζ hζ C s, smoothPeriodization_continuous F ζ hζ C s⟩

 theorem periodization_formula (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C) (g : E F ζ hζ) :
    (periodization F ζ hζ C f).val.val g =
      ∑' a, periodizationTerm F ζ hζ C s f g a := by
  change (smoothPeriodization F ζ hζ C (rational_representatives_exist F ζ hζ C).choose f).val.val g = _
  rw [smoothPeriodization_formula]
  exact tsum_congr (periodizationTerm_independent F ζ hζ C _ s f g)

def unitaryPeriodization (C : ModelData F ζ hζ) :
    ProductUnitary F ζ hζ C →L[ℂ] RationalUnitary F ζ hζ :=
  (untwistRational F ζ hζ).toContinuousLinearMap.comp
    ((periodization F ζ hζ C).comp (untwistProduct F ζ hζ C).symm.toContinuousLinearMap)

 theorem unitaryPeriodization_formula (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C)
    (f : ProductUnitary F ζ hζ C) (g : E F ζ hζ) :
    (unitaryPeriodization F ζ hζ C f).val.val g =
      ∑' a, (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) *
        f.val.val ((s.lift a).val * g) := by
  change (untwistRational F ζ hζ (periodization F ζ hζ C ((untwistProduct F ζ hζ C).symm f))).val.val g = _
  rw [untwistRational_formula, periodization_formula F ζ hζ C s, ← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [periodizationTerm, retwistProduct_formula, rational_unit_inverse, nu_complex_mul]
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  field_simp
  <;> ring

 theorem unitaryPeriodization_intertwines (C : ModelData F ζ hζ)
    (a : E F ζ hζ) (f : ProductUnitary F ζ hζ C) :
    unitaryPeriodization F ζ hζ C
        (rightAction F ζ hζ (KPGlobalTorusFiniteStages.productModel F ζ hζ C) a f) =
      rightAction F ζ hζ (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) a
        (unitaryPeriodization F ζ hζ C f) := by
  obtain ⟨s, hs⟩ := rational_representatives_exist F ζ hζ C
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [unitaryPeriodization_formula F ζ hζ C s, rightAction_formula,
    unitaryPeriodization_formula F ζ hζ C s]
  apply tsum_congr
  intro x
  simp only [rightAction_formula, mul_assoc]

end
end DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse

section

open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPGlobalTorusFunctionData
attribute [local instance] modelTopology

def averaging (C : ModelData F ζ hζ) :
    RationalSmooth F ζ hζ →L[ℂ] ProductSmooth F ζ hζ C := by
  let s := Classical.choice (averaging_representatives_exist F ζ hζ C)
  exact ⟨smoothAveraging F ζ hζ C s, smoothAveraging_continuous F ζ hζ C s⟩

 theorem averaging_formula (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ) (g : E F ζ hζ) :
    (averaging F ζ hζ C h).val.val g =
      ∫ x, averagingIntegrand F ζ hζ C s h g x ∂probabilityHaar F ζ hζ C := by
  rw [show (averaging F ζ hζ C h).val.val g = _ from
    smoothAveraging_formula F ζ hζ C _ h g]
  apply integral_congr_ae
  filter_upwards [] with x
  exact averagingIntegrand_independent F ζ hζ C _ s h g x

private def characterSection {G : Type*} [Group G] (S : Subgroup G)
    (χ : S →* ℂˣ) : FinitePolarization.inducedSpace S χ :=
  ⟨fun g => if hg : g ∈ S then (χ ⟨g, hg⟩ : ℂ) else 0, by
    intro s g
    by_cases hg : g ∈ S
    · have hsg : (s : G) * g ∈ S := S.mul_mem s.property hg
      simp only [dif_pos hg, dif_pos hsg]
      exact map_mul χ s ⟨g, hg⟩ |> congrArg (fun z : ℂˣ => (z : ℂ))
    · have hsg : (s : G) * g ∉ S := by
        intro h
        have := S.mul_mem (S.inv_mem s.property) h
        exact hg (by simpa using this)
      simp only [dif_neg hg, dif_neg hsg, mul_zero]⟩

private theorem characterSection_one {G : Type*} [Group G] (S : Subgroup G)
    (χ : S →* ℂˣ) : (characterSection S χ).val 1 = 1 := by
  change (if h : (1 : G) ∈ S then (χ ⟨1, h⟩ : ℂ) else 0) = 1
  rw [dif_pos S.one_mem]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (map_one χ)

private theorem recover_character {G H : Type*} [Group G] [Group H]
    (S : Subgroup H) (χ : S →* ℂˣ) (φ : G →* H)
    (V : Submodule ℂ (G → ℂ))
    (e : V ≃ₗ[ℂ] FinitePolarization.inducedSpace S χ)
    (he : ∀ f x, (e f).val (φ x) = f.val x)
    (a : G) (ha : φ a ∈ S) (c : ℂ)
    (hc : ∀ f : V, ∀ x : G, f.val (a * x) = c * f.val x) :
    (χ ⟨φ a, ha⟩ : ℂ) = c := by
  let f := e.symm (characterSection S χ)
  have hf : (e f).val 1 = 1 := by
    rw [e.apply_symm_apply]
    exact characterSection_one S χ
  have h1 : f.val 1 = 1 := by
    rw [← he f 1, map_one, hf]
  have hcov := (e f).property ⟨φ a, ha⟩ 1
  calc
    (χ ⟨φ a, ha⟩ : ℂ) = (e f).val (φ a) := by
      simpa only [mul_one, hf] using hcov.symm
    _ = f.val a := he f a
    _ = c * f.val 1 := by simpa only [mul_one] using hc f 1
    _ = c := by rw [h1, mul_one]

private theorem restricted_character {H : Type*} [Group H]
    (C : ModelData F ζ hζ) (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Subgroup H) (χ : S →* ℂˣ)
    (φ : KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L →* H)
    (e : KPGlobalTorusFiniteStages.RestrictedSections F ζ hζ C L Q ≃ₗ[ℂ]
      FinitePolarization.inducedSpace S χ)
    (he : ∀ f x, (e f).val (φ x) = f.val x)
    (a : KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L)
    (ha : φ a ∈ S) (hQ : a.val ∈ Q.H) :
    χ ⟨φ a, ha⟩ = Q.character ⟨a.val, hQ⟩ := by
  apply Units.ext
  exact recover_character S χ φ _ e he a ha
    (Q.character ⟨a.val, hQ⟩ : ℂ)
    (fun f x => f.property.1 ⟨a, hQ⟩ x)

private theorem restricted_weighted_term {H : Type*} [Group H]
    (C : ModelData F ζ hζ) (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (Q Q' : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S N : Subgroup H) (χ : S →* ℂˣ) (ρ : N →* ℂˣ)
    (φ : KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L →* H)
    (e : KPGlobalTorusFiniteStages.RestrictedSections F ζ hζ C L Q ≃ₗ[ℂ]
      FinitePolarization.inducedSpace S χ)
    (e' : KPGlobalTorusFiniteStages.RestrictedSections F ζ hζ C L Q' ≃ₗ[ℂ]
      FinitePolarization.inducedSpace N ρ)
    (he : ∀ f x, (e f).val (φ x) = f.val x)
    (he' : ∀ f x, (e' f).val (φ x) = f.val x)
    (a x : KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L)
    (ha : φ a ∈ S) (hQ : a.val ∈ Q.H)
    (f : KPGlobalTorusFiniteStages.RestrictedSections F ζ hζ C L Q') :
    (((χ ⟨φ a, ha⟩)⁻¹ : ℂˣ) : ℂ) * (e' f).val (φ a * φ x) =
      (((Q.character ⟨a.val, hQ⟩)⁻¹ : ℂˣ) : ℂ) * f.val (a * x) := by
  rw [restricted_character F ζ hζ C L Q S χ φ e he a ha hQ,
    ← map_mul, he']

 theorem periodization_intertwines (C : ModelData F ζ hζ)
    (a : E F ζ hζ) (f : ProductSmooth F ζ hζ C) :
    periodization F ζ hζ C (rightAction F ζ hζ (productModel F ζ hζ C) a f) =
      rightAction F ζ hζ (rationalModel F ζ hζ) a (periodization F ζ hζ C f) := by
  obtain ⟨s, hs⟩ := rational_representatives_exist F ζ hζ C
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [periodization_formula F ζ hζ C s, rightAction_formula,
    periodization_formula F ζ hζ C s]
  apply tsum_congr
  intro x
  simp only [periodizationTerm, rightAction_formula, mul_assoc]

 theorem averaging_intertwines (C : ModelData F ζ hζ)
    (a : E F ζ hζ) (h : RationalSmooth F ζ hζ) :
    averaging F ζ hζ C (rightAction F ζ hζ (rationalModel F ζ hζ) a h) =
      rightAction F ζ hζ (productModel F ζ hζ C) a (averaging F ζ hζ C h) := by
  obtain ⟨s⟩ := averaging_representatives_exist F ζ hζ C
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [averaging_formula F ζ hζ C s, rightAction_formula,
    averaging_formula F ζ hζ C s]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [averagingIntegrand, rightAction_formula, mul_assoc]

def unitaryAveraging (C : ModelData F ζ hζ) :
    RationalUnitary F ζ hζ →L[ℂ] ProductUnitary F ζ hζ C :=
  (untwistProduct F ζ hζ C).toContinuousLinearMap.comp
    ((averaging F ζ hζ C).comp (untwistRational F ζ hζ).symm.toContinuousLinearMap)

 theorem unitaryAveraging_formula (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C)
    (h : RationalUnitary F ζ hζ) (g : E F ζ hζ) :
    (unitaryAveraging F ζ hζ C h).val.val g =
      ∫ x, (((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment (s.lift x))⁻¹ : ℂˣ) : ℂ) *
        h.val.val ((s.lift x).val * g) ∂probabilityHaar F ζ hζ C := by
  change (untwistProduct F ζ hζ C (averaging F ζ hζ C ((untwistRational F ζ hζ).symm h))).val.val g = _
  rw [untwistProduct_formula, averaging_formula F ζ hζ C s, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [averagingIntegrand, retwistRational_formula, product_unit_inverse, nu_complex_mul]
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  field_simp
  <;> ring

 theorem periodization_transport (C : ModelData F ζ hζ) (f : ProductSmooth F ζ hζ C) :
    untwistRational F ζ hζ (periodization F ζ hζ C f) =
      unitaryPeriodization F ζ hζ C (untwistProduct F ζ hζ C f) := by
  simp [unitaryPeriodization]

 theorem averaging_transport (C : ModelData F ζ hζ) (h : RationalSmooth F ζ hζ) :
    untwistProduct F ζ hζ C (averaging F ζ hζ C h) =
      unitaryAveraging F ζ hζ C (untwistRational F ζ hζ h) := by
  simp [unitaryAveraging]

private def pairingHom (d : KPGlobalCubicIdelePairing.D F) :
    KPGlobalCubicIdelePairing.D F →* rootsOfUnity 3 F where
  toFun := KPGlobalCubicIdelePairing.beta3 F ζ hζ d
  map_one' := by
    have h := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 d 1 1
    simpa only [one_mul, mul_eq_left] using h.symm
  map_mul' := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 d
private def fullPairingHom : KPGlobalCubicIdelePairing.D F →*
    (KPGlobalCubicIdelePairing.D F →* rootsOfUnity 3 F) where
  toFun := pairingHom F ζ hζ
  map_one' := by
    apply MonoidHom.ext
    intro y
    change KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y = 1
    have h := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 1 1 y
    simpa only [one_mul, mul_eq_left] using h.symm
  map_mul' := by
    intro x y
    apply MonoidHom.ext
    intro z
    exact (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x y z
private theorem maximal_mem {G : Type*} [CommGroup G]
    (b : G →* (G →* rootsOfUnity 3 F)) (halt : ∀ x, b x x = 1)
    (L : Subgroup G)
    (hL : KPGlobalProductPolarizationCharacter.IsMaximalIsotropic F (fun x y => b x y) L)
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
private theorem principal_isotropic (a : A F) (j : A F) :
    KPGlobalCubicIdelePairing.beta3 F ζ hζ a.val j.val = 1 := by
  have ha : a.val ∈ KPGlobalPrincipalCubicLagrangian.annihilator F ζ hζ (A F) := by
    rw [KPGlobalPrincipalCubicLagrangian.principal_self_annihilating]; exact a.property
  exact ha j.val j.property
private def compactCharacter (C : ModelData F ζ hζ) (a : A F) :
    CompactIndex F ζ hζ C →* rootsOfUnity 3 F :=
  QuotientGroup.lift _ ((pairingHom F ζ hζ a.val).comp (M F ζ hζ C).subtype) (by
    intro j hj
    exact principal_isotropic F ζ hζ a ⟨j.val, hj.1⟩)
private theorem compactCharacter_formula (C : ModelData F ζ hζ) (a : A F)
    (b : B F ζ hζ C) :
    compactCharacter F ζ hζ C a (averagingClass F ζ hζ C b) =
      KPGlobalCubicIdelePairing.beta3 F ζ hζ a.val (pD F ζ hζ b.val) := rfl
private theorem compactCharacter_continuous (C : ModelData F ζ hζ) (a : A F) :
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    Continuous (compactCharacter F ζ hζ C a) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact (KPGlobalCubicIdelePairing.beta3_continuous F ζ hζ).comp
    (continuous_const.prodMk continuous_subtype_val)
private theorem compactCharacter_integral (C : ModelData F ζ hζ) (a : A F)
    (ha : a.val ∉ M F ζ hζ C) :
    (∫ x, (KPGlobalTorusFunctionData.iota F ζ hζ
      (compactCharacter F ζ hζ C a x ^ 4) : ℂ) ∂probabilityHaar F ζ hζ C) = 0 := by
  let v (x : CompactIndex F ζ hζ C) : ℂ :=
    (KPGlobalTorusFunctionData.iota F ζ hζ (compactCharacter F ζ hζ C a x ^ 4) : ℂ)
  have he : ∃ m : M F ζ hζ C, compactCharacter F ζ hζ C a (QuotientGroup.mk m) ≠ 1 := by
    by_contra hn
    push_neg at hn
    apply ha
    exact maximal_mem F (fullPairingHom F ζ hζ)
      (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2
      (M F ζ hζ C) (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ C)
      a.val (fun m hm => hn ⟨m, hm⟩)
  obtain ⟨m, hm⟩ := he
  let y : CompactIndex F ζ hζ C := QuotientGroup.mk m
  have hy : v y ≠ 1 := by
    intro h
    have hh : KPGlobalTorusFunctionData.iota F ζ hζ (compactCharacter F ζ hζ C a y ^ 4) = 1 :=
      Units.ext h
    apply hm
    have hp : (compactCharacter F ζ hζ C a y) ^ 3 = 1 := by
      apply Subtype.ext
      exact (compactCharacter F ζ hζ C a y).property
    have hp4 : (compactCharacter F ζ hζ C a y) ^ 4 = compactCharacter F ζ hζ C a y := by
      rw [pow_succ, hp, one_mul]
    rw [hp4] at hh
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity 6 F => z.val) ((KPLocalCover.coefficientEmbedding_injective F ζ hζ)
      (hh.trans (map_one _).symm))
  have hv (x) : v (y * x) = v y * v x := by
    simp only [v, map_mul, mul_pow, Units.val_mul]
  have hi := integral_mul_left_eq_self (μ := probabilityHaar F ζ hζ C) v y
  simp_rw [hv] at hi
  rw [integral_const_mul] at hi
  by_contra hn
  apply hy
  exact mul_right_cancel₀ hn (hi.trans (one_mul _).symm)
private theorem diagonal_formula (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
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
private def torusPullbackBridge : KPGlobalTorusFunctionData.E F ζ hζ →* KPGlobalCubicIdelePairing.E F ζ hζ where
  toFun e := ⟨(e.val, KPGlobalTorusFunctionData.p F ζ hζ e),
    (diagonal_formula F ⟨_, e.property⟩).symm⟩
  map_one' := by apply Subtype.ext; exact Prod.ext rfl (map_one _)
  map_mul' x y := by apply Subtype.ext; exact Prod.ext rfl (map_mul _ _ _)

private theorem torusPullbackBridge_injective :
    Function.Injective (torusPullbackBridge F ζ hζ) := by
  intro x y h
  exact Subtype.ext (congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1) h)

private theorem torusPullbackBridge_projection (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalCubicIdelePairing.torusProjection F ζ hζ (torusPullbackBridge F ζ hζ e) =
      KPGlobalTorusFunctionData.p F ζ hζ e := rfl

private theorem commute_iff_beta (x y : KPGlobalTorusFunctionData.E F ζ hζ) :
    Commute x y ↔ KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) (KPGlobalProductPolarizationCharacter.pD F ζ hζ y) = 1 := by
  have h := KPGlobalCubicIdelePairing.commutator_annihilators F ζ hζ
    (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y)
  constructor
  · intro hc
    exact h.mp (hc.map (torusPullbackBridge F ζ hζ))
  · intro hb
    apply torusPullbackBridge_injective F ζ hζ
    simpa only [map_mul] using (h.mpr hb).eq

private theorem central_difference (x y : KPGlobalTorusFunctionData.E F ζ hζ)
    (h : KPGlobalProductPolarizationCharacter.pD F ζ hζ x =
      KPGlobalProductPolarizationCharacter.pD F ζ hζ y) :
    x * y⁻¹ ∈ KPGlobalTorusFunctionData.Z F ζ hζ := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply ((commute_iff_beta F ζ hζ (x * y⁻¹) g).mpr ?_).symm.eq
  rw [map_mul, map_inv, h, mul_inv_cancel]
  exact (KPGlobalCubicIdelePairing.beta3_radical_zero F ζ hζ 1).mpr rfl _

private theorem commutator_root (x y : KPGlobalTorusFunctionData.E F ζ hζ) :
    x * y * x⁻¹ * y⁻¹ =
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ
        (KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ x)
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ y) ^ 4)).val := by
  apply Subtype.ext
  have h := congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1)
    (KPGlobalCubicIdelePairing.actual_torus_commutator F ζ hζ
      (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y))
  rw [KPGlobalCenterRationalCharacter.centralRoot_formula]
  exact h

private theorem swap_formula (C : ModelData F ζ hζ) (f : ProductUnitary F ζ hζ C)
    (r : R F ζ hζ) (b : B F ζ hζ C) (g : E F ζ hζ) :
    (((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) *
      f.val.val (r.val * (b.val * g)) =
      (KPGlobalTorusFunctionData.iota F ζ hζ
        (KPGlobalCubicIdelePairing.beta3 F ζ hζ (pD F ζ hζ r.val) (pD F ζ hζ b.val) ^ 4) : ℂ) *
        f.val.val (r.val * g) := by
  let ε := KPGlobalCubicIdelePairing.beta3 F ζ hζ (pD F ζ hζ r.val) (pD F ζ hζ b.val) ^ 4
  let z := KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε
  let bz : B F ζ hζ C := ⟨z.val,
    KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ C z.property⟩
  have he : r.val * b.val = z.val * (b.val * r.val) := by
    rw [← commutator_root F ζ hζ r.val b.val]
    group
  have hz : KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment bz =
      KPGlobalTorusFunctionData.iota F ζ hζ ε := by
    change KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment bz /
      KPGlobalCenterRationalCharacter.positiveComplex (KPGlobalCenterRationalCharacter.nu F ζ hζ z.val) = _
    rw [KPGlobalProductPolarizationCharacter.lambdaB_extends_center F ζ hζ C C.adjustment bz z rfl,
      KPGlobalCenterRationalCharacter.nu_centralRoot, map_one, div_one,
      KPGlobalCenterRationalCharacter.omegaA_genuine]
  rw [← mul_assoc r.val, he, mul_assoc z.val, mul_assoc b.val,
    f.val.property bz, f.val.property b]
  change _ * ((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment bz : ℂ) *
    ((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment b : ℂ) * _)) = _
  rw [hz]
  simp only [Units.val_inv_eq_inv_val]
  have hn : (KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment b : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
  exact mul_comm _ _

private theorem phase_integrable (C : ModelData F ζ hζ) (a : A F) :
    Integrable (fun x => (KPGlobalTorusFunctionData.iota F ζ hζ
      (compactCharacter F ζ hζ C a x ^ 4) : ℂ)) (probabilityHaar F ζ hζ C) := by
  have hc : Continuous (fun x => (KPGlobalTorusFunctionData.iota F ζ hζ
      (compactCharacter F ζ hζ C a x ^ 4) : ℂ)) := by
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := fun z : rootsOfUnity 3 F =>
      (KPGlobalTorusFunctionData.iota F ζ hζ (z ^ 4) : ℂ))).comp
        (compactCharacter_continuous F ζ hζ C a)
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hc.continuousOn.integrableOn_compact (μ := probabilityHaar F ζ hζ C) isCompact_univ

private theorem unitary_QP_direct (C : ModelData F ζ hζ) (f : ProductUnitary F ζ hζ C) :
    unitaryAveraging F ζ hζ C (unitaryPeriodization F ζ hζ C f) = f := by
  obtain ⟨s, hs⟩ := rational_representatives_exist F ζ hζ C
  let t := Classical.choice (averaging_representatives_exist F ζ hζ C)
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let c (a : PeriodizationIndex F ζ hζ C) : ℂ :=
    (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) *
      f.val.val ((s.lift a).val * g)
  let v (a : PeriodizationIndex F ζ hζ C) (x : CompactIndex F ζ hζ C) : ℂ :=
    (KPGlobalTorusFunctionData.iota F ζ hζ
      (compactCharacter F ζ hζ C (rationalClass F ζ hζ (s.lift a)) x ^ 4) : ℂ)
  have hc : (Function.support c).Finite := by
    obtain ⟨U, hU, S, hS⟩ := periodization_locally_finite F ζ hζ C s
      ((untwistProduct F ζ hζ C).symm f) g
    apply S.finite_toSet.subset
    intro a ha
    by_contra hn
    have hz := hS g (mem_of_mem_nhds hU) a hn
    rw [periodizationTerm, retwistProduct_formula] at hz
    apply ha
    dsimp [c]
    have hnLam : (((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hnNu : ((KPGlobalCenterRationalCharacter.nu F ζ hζ ((s.lift a).val * g) : ℝ≥0) : ℂ) ≠ 0 := by
      exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ ((s.lift a).val * g))
    have hz' := (mul_eq_zero.mp hz).resolve_left hnLam
    rw [(mul_eq_zero.mp hz').resolve_left hnNu, mul_zero]
  let S := hc.toFinset ∪ {1}
  have hout (a) (ha : a ∉ S) : c a = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact ha (Finset.mem_union_left _ (hc.mem_toFinset.mpr h))
  have hterm (x) (a) :
      (((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment (t.lift x))⁻¹ : ℂˣ) : ℂ) *
        ((((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) *
          f.val.val ((s.lift a).val * ((t.lift x).val * g))) = c a * v a x := by
    dsimp [c, v]
    have he := swap_formula F ζ hζ C f (s.lift a) (t.lift x) g
    conv_rhs => rw [← t.projects x, compactCharacter_formula]
    change _ = _
    dsimp only [rationalClass]
    linear_combination (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) * he
  rw [unitaryAveraging_formula F ζ hζ C t]
  have hsum (x) :
      (((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment (t.lift x))⁻¹ : ℂˣ) : ℂ) *
        (unitaryPeriodization F ζ hζ C f).val.val ((t.lift x).val * g) =
      ∑ a ∈ S, c a * v a x := by
    rw [unitaryPeriodization_formula F ζ hζ C s, ← tsum_mul_left]
    simp_rw [hterm x]
    exact tsum_eq_sum (fun a ha => by rw [hout a ha, zero_mul])
  simp_rw [hsum]
  rw [integral_finsetSum S (fun a ha => (phase_integrable F ζ hζ C _).const_mul (c a))]
  simp_rw [integral_const_mul]
  have hi (a) (ha : a ≠ (1 : PeriodizationIndex F ζ hζ C)) :
      (∫ x, v a x ∂probabilityHaar F ζ hζ C) = 0 := by
    apply compactCharacter_integral F ζ hζ C
    intro hm
    apply ha
    rw [← s.projects a]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨(rationalClass F ζ hζ (s.lift a)).property, hm⟩
  rw [Finset.sum_eq_single 1 (fun a ha hne => by rw [hi a hne, mul_zero]) (by simp [S])]
  have h1 : (s.lift 1).val ∈ B F ζ hζ C := by
    have he := s.projects 1
    have hj := (QuotientGroup.eq_one_iff _).mp he
    exact hj.2
  let b : B F ζ hζ C := ⟨(s.lift 1).val, h1⟩
  have hv1 (x) : v 1 x = 1 := by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
    change (KPGlobalTorusFunctionData.iota F ζ hζ
      (KPGlobalCubicIdelePairing.beta3 F ζ hζ (pD F ζ hζ (s.lift 1).val) m.val ^ 4) : ℂ) = 1
    rw [(KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ C).1
      _ h1 _ m.property, one_pow, map_one, Units.val_one]
  change c 1 * (∫ x, v 1 x ∂probabilityHaar F ζ hζ C) = _
  simp_rw [hv1]
  rw [integral_const]
  rw [Measure.real, probabilityHaar_mass, ENNReal.toReal_one, one_smul, mul_one]
  dsimp [c]
  rw [f.val.property b]
  have he := KPGlobalTorusFiniteStages.characters_agree F ζ hζ C C.adjustment C.agrees (s.lift 1) b rfl
  change _ * ((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment b : ℂ) * _) = _
  rw [← he]
  simp

private def finiteComparison {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : FinitePolarization.HeisenbergData H V) (T : FinitePolarization.PolarizationData D) :
    FinitePolarization.inducedSpace (T.N.comap D.π) T.χN ≃ₗ[ℂ]
      FinitePolarization.inducedSpace (T.L.comap D.π) T.χL := by
  let r := Classical.choice (FinitePolarization.liftSection_nonempty D.π D.quotient_surjective T.L T.intersection)
  let s := Classical.choice (FinitePolarization.liftSection_nonempty D.π D.quotient_surjective T.N T.intersection)
  exact {
    toFun := FinitePolarization.P D T r
    invFun := FinitePolarization.Q D T s
    left_inv := FinitePolarization.Q_P D T r s
    right_inv := FinitePolarization.P_Q D T r s
    map_add' := by
      intro f g
      apply Subtype.ext
      funext x
      simp [FinitePolarization.P, FinitePolarization.countingAverage, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      apply Subtype.ext
      funext x
      simp [FinitePolarization.P, FinitePolarization.countingAverage, Finset.mul_sum, mul_left_comm]
  }

private theorem stage_finrank_eq (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C) :
    Module.finrank ℂ (KPGlobalTorusFiniteStages.Stage F ζ hζ C L (KPGlobalTorusFiniteStages.productModel F ζ hζ C)) =
    Module.finrank ℂ (KPGlobalTorusFiniteStages.Stage F ζ hζ C L (KPGlobalTorusFiniteStages.rationalModel F ζ hζ)) := by
  letI : Fintype (KPGlobalTorusFiniteStages.symplecticQuotient F ζ hζ C L) :=
    @Fintype.ofFinite _ (KPGlobalTorusFiniteStages.quotient_finite F ζ hζ C L)
  obtain ⟨T, hC, hπ, hω, hp⟩ := TorusFiniteHeisenberg.actual_finite_heisenberg F ζ hζ C L
  obtain ⟨P, hL, hN, eR, eB, heR, heB⟩ :=
    TorusFinitePolarizations.actual_polarizations_descent F ζ hζ C L T hC hπ hω hp
  let rR := LinearEquiv.ofBijective (KPGlobalTorusFiniteStages.restriction F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ))
    (KPGlobalTorusFiniteStages.restriction_bijective F ζ hζ C L _ (Or.inl rfl))
  let rB := LinearEquiv.ofBijective (KPGlobalTorusFiniteStages.restriction F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C))
    (KPGlobalTorusFiniteStages.restriction_bijective F ζ hζ C L _ (Or.inr rfl))
  exact ((rB.trans eB).trans ((finiteComparison T P).trans (rR.trans eR).symm)).finrank_eq

private theorem unitaryPeriodization_stage (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductUnitary F ζ hζ C)
    (hf : f.val ∈ KPGlobalTorusFiniteStages.Stage F ζ hζ C L
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C)) :
    (unitaryPeriodization F ζ hζ C f).val ∈ KPGlobalTorusFiniteStages.Stage F ζ hζ C L
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) := by
  constructor
  · intro g hg
    rw [unitaryPeriodization_formula F ζ hζ C s]
    suffices hh : ∀ a, (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) *
        f.val.val ((s.lift a).val * g) = 0 by simp only [hh, tsum_zero]
    intro a
    have hn : (s.lift a).val * g ∉ KPGlobalTorusFiniteStages.saturatedDomain F ζ hζ C L
        (KPGlobalTorusFiniteStages.productModel F ζ hζ C) := by
      rintro ⟨b, x, he⟩
      have hb : b.val ∈ KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L :=
        KPGlobalTorusFiniteStages.product_inside_annihilator F ζ hζ C L b.property
      apply hg
      refine ⟨(s.lift a)⁻¹, ⟨b.val * x.val,
        (KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L).mul_mem hb x.property⟩, ?_⟩
      have hh := congrArg (fun t : E F ζ hζ => (s.lift a).val⁻¹ * t) he
      change g = (s.lift a).val⁻¹ * (b.val * x.val)
      simpa only [inv_mul_cancel_left] using hh
    rw [hf.1 _ hn, mul_zero]
  · intro k x
    rw [unitaryPeriodization_formula F ζ hζ C s, unitaryPeriodization_formula F ζ hζ C s, ← tsum_mul_left]
    apply tsum_congr
    intro a
    have hall := KPGlobalTorusTensorFibers.scalar_phase_global_covariance
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).H
      (KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L)
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).character.toMonoidHom
      f.val hf.1 k.val (KPGlobalTorusFiniteStages.phase_inside_domain F ζ hζ C L k.property)
      (KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k : ℂ)
      (fun y => hf.2 k y) ((s.lift a).val * x.val)
    rw [← mul_assoc, hall]
    ring

private theorem unitaryPeriodization_surjective (C : ModelData F ζ hζ) :
    Function.Surjective (unitaryPeriodization F ζ hζ C) := by
  intro h
  obtain ⟨L, hh⟩ := KPGlobalTorusFiniteStages.smooth_vector_in_stage F ζ hζ C
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl) h
  let SB := KPGlobalTorusFiniteStages.Stage F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C)
  let SR := KPGlobalTorusFiniteStages.Stage F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ)
  letI := KPGlobalTorusFiniteStages.stage_module_finite F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C) (Or.inr rfl)
  letI := KPGlobalTorusFiniteStages.stage_module_finite F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl)
  have hB : SB ≤ ProductUnitary F ζ hζ C := by
    obtain ⟨U, hU⟩ := KPGlobalTorusFiniteStages.stage_in_smooth_level F ζ hζ C L
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C) (Or.inr rfl)
    intro f hf
    exact Submodule.mem_iSup_of_mem U (hU hf)
  let iB : SB →ₗ[ℂ] ProductUnitary F ζ hζ C := Submodule.inclusion hB
  let p0 : SB →ₗ[ℂ] KPGlobalTorusFunctionData.TorusFunctions F ζ hζ
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) :=
    (RationalUnitary F ζ hζ).subtype.comp ((unitaryPeriodization F ζ hζ C).toLinearMap.comp iB)
  let s := (rational_representatives_exist F ζ hζ C).choose
  let p : SB →ₗ[ℂ] SR := p0.codRestrict SR (fun f =>
    unitaryPeriodization_stage F ζ hζ C L s (iB f) f.property)
  have hinj : Function.Injective p := by
    intro f g he
    have hv : (p f).val = (p g).val := congrArg Subtype.val he
    have he' : unitaryPeriodization F ζ hζ C (iB f) =
        unitaryPeriodization F ζ hζ C (iB g) := Subtype.ext hv
    have hi : iB f = iB g :=
      (Function.LeftInverse.injective (unitary_QP_direct F ζ hζ C)) he'
    exact Submodule.inclusion_injective hB hi
  have hdim : Module.finrank ℂ SB = Module.finrank ℂ SR := stage_finrank_eq F ζ hζ C L
  have hsur : Function.Surjective p := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℂ) (V := SB) (V₂ := SR) hdim (f := p)).mp hinj
  obtain ⟨f, hf⟩ := hsur ⟨h.val, hh⟩
  have hv : (p f).val = h.val := congrArg Subtype.val hf
  exact ⟨iB f, Subtype.ext hv⟩

private theorem unitary_PQ (C : ModelData F ζ hζ) (h : RationalUnitary F ζ hζ) :
    unitaryPeriodization F ζ hζ C (unitaryAveraging F ζ hζ C h) = h := by
  obtain ⟨f, rfl⟩ := unitaryPeriodization_surjective F ζ hζ C h
  rw [unitary_QP_direct]

 theorem periodization_averaging (C : ModelData F ζ hζ) (h : RationalSmooth F ζ hζ) :
    periodization F ζ hζ C (averaging F ζ hζ C h) = h := by
  apply (untwistRational F ζ hζ).injective
  rw [periodization_transport, averaging_transport]
  exact unitary_PQ F ζ hζ C (untwistRational F ζ hζ h)

 theorem unitaryPeriodization_unitaryAveraging (C : ModelData F ζ hζ) (h : RationalUnitary F ζ hζ) :
    unitaryPeriodization F ζ hζ C (unitaryAveraging F ζ hζ C h) = h := by
  simp only [unitaryPeriodization, unitaryAveraging, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [periodization_averaging]
  exact (untwistRational F ζ hζ).apply_symm_apply h

 theorem averaging_periodization (C : ModelData F ζ hζ) (f : ProductSmooth F ζ hζ C) :
    averaging F ζ hζ C (periodization F ζ hζ C f) = f := by
  apply (untwistProduct F ζ hζ C).injective
  have hp := periodization_transport F ζ hζ C f
  have hq := averaging_transport F ζ hζ C (periodization F ζ hζ C f)
  rw [hq, hp]
  exact unitary_QP_direct F ζ hζ C (untwistProduct F ζ hζ C f)

 theorem unitaryAveraging_unitaryPeriodization (C : ModelData F ζ hζ) (f : ProductUnitary F ζ hζ C) :
    unitaryAveraging F ζ hζ C (unitaryPeriodization F ζ hζ C f) = f := by
  simp only [unitaryPeriodization, unitaryAveraging, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [averaging_periodization]
  exact (untwistProduct F ζ hζ C).apply_symm_apply f

 theorem unitaryAveraging_intertwines (C : ModelData F ζ hζ)
    (a : E F ζ hζ) (h : RationalUnitary F ζ hζ) :
    unitaryAveraging F ζ hζ C
        (rightAction F ζ hζ (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) a h) =
      rightAction F ζ hζ (KPGlobalTorusFiniteStages.productModel F ζ hζ C) a
        (unitaryAveraging F ζ hζ C h) := by
  obtain ⟨s⟩ := averaging_representatives_exist F ζ hζ C
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [unitaryAveraging_formula F ζ hζ C s, rightAction_formula,
    unitaryAveraging_formula F ζ hζ C s]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [rightAction_formula, mul_assoc]

 theorem periodization_rational_formula (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C)
    (hs : ∀ a, ∃ y : Fˣ, s.lift a = rationalLift F ζ hζ y)
    (f : ProductSmooth F ζ hζ C) (g : E F ζ hζ) :
    (periodization F ζ hζ C f).val.val g = ∑' a, f.val.val ((s.lift a).val * g) := by
  rw [periodization_formula F ζ hζ C s]
  apply tsum_congr
  intro a
  obtain ⟨y, hy⟩ := hs a
  simp [periodizationTerm, hy, (rational_representative_character F ζ hζ y).1]

end
end DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.NormTwistedPeriodizationAndAveraging
section






open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev E := KPGlobalTorusFunctionData.E F ζ hζ

abbrev Polarization := KPGlobalTorusFunctionData.Polarization F ζ hζ

abbrev Smooth (P : Polarization F ζ hζ) :=
  KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P

local instance smoothTopology (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

theorem globalLevel_isCompact (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    IsCompact ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J) : Set (G F ζ hζ)) := by
  exact J.isCompact.image continuous_subtype_val

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] smoothTopology

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ModelData := KPGlobalTorusPeriodizationInverse.ModelData F ζ hζ

def normPower (s : ℂ) (t : E F ζ hζ) : ℂ :=
  Complex.exp (s * (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) : ℂ))

private theorem delta_pos (t : E F ζ hζ) :
    0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) := by
  exact_mod_cast pos_iff_ne_zero.mpr (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t))

private theorem normPower_one (s : ℂ) : normPower F ζ hζ s 1 = 1 := by
  simp [normPower]

private theorem normPower_mul (s : ℂ) (t u : E F ζ hζ) :
    normPower F ζ hζ s (t * u) = normPower F ζ hζ s t * normPower F ζ hζ s u := by
  simp only [normPower, map_mul, Units.val_mul, NNReal.coe_mul,
    Real.log_mul (ne_of_gt (delta_pos F ζ hζ t)) (ne_of_gt (delta_pos F ζ hζ u)),
    Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem normPower_cancel (s : ℂ) (t : E F ζ hζ) :
    normPower F ζ hζ s t * normPower F ζ hζ (-s) t = 1 := by
  simp only [normPower, neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem normPower_continuous (s : ℂ) : Continuous (normPower F ζ hζ s) := by
  have hlog : ∀ t : E F ζ hζ,
      Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) =
        6 * Real.log (((KPGlobalCenterRationalCharacter.nu F ζ hζ t : ℝ≥0) : ℝ)) := by
    intro t
    rw [KPGlobalCenterRationalCharacter.nu_formula]
    change Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) =
      6 * Real.log ((((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) ^ (1 / 6 : ℝ))
    rw [Real.log_rpow (delta_pos F ζ hζ t)]
    ring
  have hc := NNReal.continuous_coe.comp
    (Units.continuous_val.comp (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))
  have hl := hc.log (fun t => ne_of_gt (KPGlobalCenterRationalCharacter.nu_positive F ζ hζ t))
  change Continuous (fun t : E F ζ hζ => Complex.exp
    (s * (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) : ℂ)))
  simp only [hlog]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul hl))).cexp

def normCharacter (s : ℂ) : E F ζ hζ →ₜ* ℂˣ where
  toFun t := Units.mk0 (normPower F ζ hζ s t) (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    exact normPower_one F ζ hζ s
  map_mul' t u := by
    apply Units.ext
    exact normPower_mul F ζ hζ s t u
  continuous_toFun := by
    apply Units.continuous_iff.mpr
    constructor
    · exact normPower_continuous F ζ hζ s
    · change Continuous (fun t => (normPower F ζ hζ s t)⁻¹)
      have hi : ∀ t, (normPower F ζ hζ s t)⁻¹ = normPower F ζ hζ (-s) t := by
        intro t
        exact inv_eq_of_mul_eq_one_right (normPower_cancel F ζ hζ s t)
      simp only [hi]
      exact normPower_continuous F ζ hζ (-s)

 theorem normPower_entire (t : E F ζ hζ) :
    Differentiable ℂ (fun s => normPower F ζ hζ s t) := by
  exact (differentiable_id.mul_const _).cexp

 theorem delta_rational (y : Fˣ) :
    KPGlobalTorusFunctionData.delta F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ y) = 1 := by
  apply Units.ext
  apply NNReal.rpow_left_injective (x := (1 / 6 : ℝ)) (by norm_num)
  have h := KPGlobalTorusPeriodizationInverse.rational_representative_norm F ζ hζ y
  have he := congrArg Units.val h
  simpa [KPGlobalCenterRationalCharacter.nu, KPGlobalCenterRationalCharacter.sixthPower,
    KPGlobalTorusPeriodizationInverse.rationalLift] using he

 theorem normCharacter_rational (s : ℂ) (y : Fˣ) :
    normCharacter F ζ hζ s (KPGlobalTorusFunctionData.s F ζ hζ y) = 1 := by
  apply Units.ext
  change normPower F ζ hζ s (KPGlobalTorusFunctionData.s F ζ hζ y) = 1
  simp [normPower, delta_rational]

def twist (P : Polarization F ζ hζ) (s : ℂ) : Polarization F ζ hζ where
  H := P.H
  closed := P.closed
  abelian := P.abelian
  contains_center := P.contains_center
  character := P.character * (normCharacter F ζ hζ s).comp
    ⟨P.H.subtype, continuous_subtype_val⟩

def scalarNormTwist (P : Polarization F ζ hζ) (s : ℂ) :
    KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (twist F ζ hζ P s) where
  toFun f := ⟨fun t => normPower F ζ hζ s t * f.val t, by
    intro h t
    dsimp only
    rw [normPower_mul, f.property h t]
    change normPower F ζ hζ s h.val * normPower F ζ hζ s t *
      ((P.character h : ℂ) * f.val t) =
      ((P.character h : ℂ) * normPower F ζ hζ s h.val) * _
    ring⟩
  map_add' f g := by ext t; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c f := by ext t; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def scalarNormUntwist (P : Polarization F ζ hζ) (s : ℂ) :
    KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (twist F ζ hζ P s) →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P where
  toFun f := ⟨fun t => normPower F ζ hζ (-s) t * f.val t, by
    intro h t
    dsimp only
    rw [normPower_mul, f.property h t]
    change _ = (P.character h : ℂ) * _
    have hc := normPower_cancel F ζ hζ s h.val
    change normPower F ζ hζ (-s) h.val * normPower F ζ hζ (-s) t *
      (((P.character h : ℂ) * normPower F ζ hζ s h.val) * f.val t) = _
    calc
      _ = (normPower F ζ hζ s h.val * normPower F ζ hζ (-s) h.val) *
          ((P.character h : ℂ) * (normPower F ζ hζ (-s) t * f.val t)) := by ring
      _ = _ := by rw [hc, one_mul]⟩
  map_add' f g := by ext t; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c f := by ext t; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def scalarNormTwistEquiv (P : Polarization F ζ hζ) (s : ℂ) :
    KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P ≃ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (twist F ζ hζ P s) :=
  LinearEquiv.ofLinear (scalarNormTwist F ζ hζ P s) (scalarNormUntwist F ζ hζ P s)
    (by ext f t; change normPower F ζ hζ s t * (normPower F ζ hζ (-s) t * f.val t) = f.val t
        rw [← mul_assoc, normPower_cancel, one_mul])
    (by ext f t; change normPower F ζ hζ (-s) t * (normPower F ζ hζ s t * f.val t) = f.val t
        rw [← mul_assoc, mul_comm (normPower F ζ hζ (-s) t), normPower_cancel, one_mul])

theorem delta_compact_subgroup (H : Subgroup (E F ζ hζ))
    (hc : IsCompact (H : Set (E F ζ hζ))) (t : H) :
    KPGlobalTorusFunctionData.delta F ζ hζ t.val = 1 := by
  let f : E F ζ hζ → ℝ := fun a =>
    (((KPGlobalCenterRationalCharacter.nu F ζ hζ a : ℝ≥0) : ℝ))
  have hp (a : E F ζ hζ) : 0 < f a := KPGlobalCenterRationalCharacter.nu_positive F ζ hζ a
  have hf : Continuous f := NNReal.continuous_coe.comp
    (Units.continuous_val.comp (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))
  obtain ⟨k, hk, hmax⟩ := hc.exists_isMaxOn ⟨1, H.one_mem⟩ hf.continuousOn
  have hmul (a b : E F ζ hζ) : f (a * b) = f a * f b := by
    simp [f, map_mul, Units.val_mul, NNReal.coe_mul]
  have ht : f t.val ≤ 1 := by
    have h : f (k * t.val) ≤ f k := hmax (H.mul_mem hk t.property)
    rw [hmul] at h
    nlinarith [hp k]
  have hi : 1 ≤ f t.val := by
    have h : f (k * t.val⁻¹) ≤ f k := hmax (H.mul_mem hk (H.inv_mem t.property))
    rw [hmul] at h
    have hprod : f t.val * f t.val⁻¹ = 1 := by rw [← hmul]; simp [f]
    nlinarith [hp k, hp t.val, hp t.val⁻¹]
  have he : KPGlobalCenterRationalCharacter.nu F ζ hζ t.val = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    exact le_antisymm ht hi
  apply Units.ext
  apply NNReal.rpow_left_injective (x := (1 / 6 : ℝ)) (by norm_num)
  have he' := congrArg Units.val he
  simpa [KPGlobalCenterRationalCharacter.nu, KPGlobalCenterRationalCharacter.sixthPower] using he'

theorem normPower_compact_subgroup (H : Subgroup (E F ζ hζ))
    (hc : IsCompact (H : Set (E F ζ hζ))) (s : ℂ) (t : H) :
    normPower F ζ hζ s t.val = 1 := by
  simp [normPower, delta_compact_subgroup F ζ hζ H hc t]

def NormPowerArchSmooth (s : ℂ) : Prop :=
  ∀ t : E F ζ hζ, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z => normPower F ζ hζ s (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t))
      (KPGlobalTorusFunctionData.torusArchDomain F)

def NormPowerLevelTrivial (s : ℂ) : Prop :=
  ∀ (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (j : E F ζ hζ), j ∈ ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) → normPower F ζ hζ s j = 1

theorem normPowerArchSmooth_of_delta_smooth
    (hd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (((KPGlobalTorusFunctionData.delta F ζ hζ
        (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z) : ℝ≥0) : ℝ)))
      (KPGlobalTorusFunctionData.torusArchDomain F)) (s : ℂ) :
    NormPowerArchSmooth F ζ hζ s := by
  intro t
  have hdt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (((KPGlobalTorusFunctionData.delta F ζ hζ
        (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t) : ℝ≥0) : ℝ)))
      (KPGlobalTorusFunctionData.torusArchDomain F) := by
    simpa only [map_mul, Units.val_mul, NNReal.coe_mul] using hd.mul contDiffOn_const
  have hl := hdt.log (fun z _ => ne_of_gt (delta_pos F ζ hζ _))
  exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hl)).cexp

theorem normPowerArchSmooth_of_chart_formula
    (hδ : ∀ z ∈ KPGlobalTorusFunctionData.torusArchDomain F,
      (((KPGlobalTorusFunctionData.delta F ζ hζ
        (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z) : ℝ≥0) : ℝ)) =
          ∏ w : InfinitePlace F, ‖z w‖ ^ 2) (s : ℂ) :
    NormPowerArchSmooth F ζ hζ s := by
  apply normPowerArchSmooth_of_delta_smooth F ζ hζ _ s
  have hp : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : KPGlobalTorusFunctionData.TorusArch F => ∏ w : InfinitePlace F, ‖z w‖ ^ 2) := by
    exact contDiff_prod (fun w _ => (contDiff_apply ℝ (fun _ => ℂ) w).norm_sq ℝ)
  exact hp.contDiffOn.congr (fun z hz => hδ z hz)

theorem normPowerArchSmooth_neg (s : ℂ) (ha : NormPowerArchSmooth F ζ hζ s) :
    NormPowerArchSmooth F ζ hζ (-s) := by
  intro t
  have hi (z : KPGlobalTorusFunctionData.TorusArch F) :
      normPower F ζ hζ (-s) (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t) =
        (normPower F ζ hζ s (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t))⁻¹ :=
    (inv_eq_of_mul_eq_one_right (normPower_cancel F ζ hζ s _)).symm
  simp only [hi]
  exact (ha t).inv (fun z _ => Complex.exp_ne_zero _)

theorem normPowerLevelTrivial_neg (s : ℂ) (hl : NormPowerLevelTrivial F ζ hζ s) :
    NormPowerLevelTrivial F ζ hζ (-s) := by
  intro J j hj
  have hc := normPower_cancel F ζ hζ s j
  simpa only [hl J j hj, one_mul] using hc

theorem normPowerLevelTrivial_of_torus_closed
    (ht : IsClosed ((KPGlobalTorusFunctionData.torus F ζ hζ) : Set (G F ζ hζ)))
    (s : ℂ) : NormPowerLevelTrivial F ζ hζ s := by
  intro J j hj
  let H := (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
    (KPGlobalTorusFunctionData.torus F ζ hζ).subtype
  have hc : IsCompact (H : Set (E F ζ hζ)) :=
    ht.isClosedEmbedding_subtypeVal.isCompact_preimage (globalLevel_isCompact F ζ hζ J)
  exact normPower_compact_subgroup F ζ hζ H hc s ⟨j, hj⟩

theorem scalarNormTwist_mem_smoothLevel (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P)
    (hf : f ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J) :
    scalarNormTwist F ζ hζ P s f ∈
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ (twist F ζ hζ P s) J := by
  constructor
  · intro t
    exact (ha t).mul (hf.1 t)
  · intro j
    apply Subtype.ext
    funext t
    change normPower F ζ hζ s (t * j.val) * f.val (t * j.val) =
      normPower F ζ hζ s t * f.val t
    rw [normPower_mul, hl J j.val j.property, mul_one]
    rw [KPGlobalTorusFunctionData.rightLevel_covariance _ _ _ ⟨f, hf.2⟩ t j.val j.property]

theorem scalarNormTwist_mem_smoothUnion (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P)
    (hf : f ∈ Smooth F ζ hζ P) :
    scalarNormTwist F ζ hζ P s f ∈ Smooth F ζ hζ (twist F ζ hζ P s) := by
  refine Submodule.iSup_induction (p := fun J => KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J)
    (motive := fun f => scalarNormTwist F ζ hζ P s f ∈ Smooth F ζ hζ (twist F ζ hζ P s)) hf ?_ ?_ ?_
  · intro J f hf
    exact (le_iSup (fun J => KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (twist F ζ hζ P s) J) J) (scalarNormTwist_mem_smoothLevel F ζ hζ P s ha hl J f hf)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f g hf hg
    rw [map_add]; exact Submodule.add_mem _ hf hg

  theorem scalarNormUntwist_mem_smoothLevel (P : Polarization F ζ hζ) (s : ℂ)
      (ha : NormPowerArchSmooth F ζ hζ (-s)) (hl : NormPowerLevelTrivial F ζ hζ (-s))
      (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
      (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (twist F ζ hζ P s))
      (hf : f ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ (twist F ζ hζ P s) J) :
      scalarNormUntwist F ζ hζ P s f ∈
        KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J := by
    constructor
    · intro t
      exact (ha t).mul (hf.1 t)
    · intro j
      apply Subtype.ext
      funext t
      change normPower F ζ hζ (-s) (t * j.val) * f.val (t * j.val) =
        normPower F ζ hζ (-s) t * f.val t
      rw [normPower_mul, hl J j.val j.property, mul_one]
      rw [KPGlobalTorusFunctionData.rightLevel_covariance _ _ _ ⟨f, hf.2⟩ t j.val j.property]

  theorem scalarNormUntwist_mem_smoothUnion (P : Polarization F ζ hζ) (s : ℂ)
      (ha : NormPowerArchSmooth F ζ hζ (-s)) (hl : NormPowerLevelTrivial F ζ hζ (-s))
      (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (twist F ζ hζ P s))
      (hf : f ∈ Smooth F ζ hζ (twist F ζ hζ P s)) :
      scalarNormUntwist F ζ hζ P s f ∈ Smooth F ζ hζ P := by
    refine Submodule.iSup_induction
      (p := fun J => KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ (twist F ζ hζ P s) J)
      (motive := fun f => scalarNormUntwist F ζ hζ P s f ∈ Smooth F ζ hζ P) hf ?_ ?_ ?_
    · intro J f hf
      exact (le_iSup (fun J => KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J) J)
        (scalarNormUntwist_mem_smoothLevel F ζ hζ P s ha hl J f hf)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro f g hf hg
      rw [map_add]; exact Submodule.add_mem _ hf hg

  def smoothNormTwistLinearEquiv (P : Polarization F ζ hζ) (s : ℂ)
      (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
      (hai : NormPowerArchSmooth F ζ hζ (-s)) (hli : NormPowerLevelTrivial F ζ hζ (-s)) :
      Smooth F ζ hζ P ≃ₗ[ℂ] Smooth F ζ hζ (twist F ζ hζ P s) where
    toFun f := ⟨scalarNormTwist F ζ hζ P s f.val,
      scalarNormTwist_mem_smoothUnion F ζ hζ P s ha hl f.val f.property⟩
    invFun f := ⟨scalarNormUntwist F ζ hζ P s f.val,
      scalarNormUntwist_mem_smoothUnion F ζ hζ P s hai hli f.val f.property⟩
    left_inv f := by
      apply Subtype.ext
      exact (scalarNormTwistEquiv F ζ hζ P s).left_inv f.val
    right_inv f := by
      apply Subtype.ext
      exact (scalarNormTwistEquiv F ζ hζ P s).right_inv f.val
    map_add' f g := by
      apply Subtype.ext
      exact (scalarNormTwist F ζ hζ P s).map_add f.val g.val
    map_smul' c f := by
      apply Subtype.ext
      exact (scalarNormTwist F ζ hζ P s).map_smul c f.val

theorem smoothUnion_linearMap_continuous_of_stages (P Q : Polarization F ζ hζ)
    (A : Smooth F ζ hζ P →ₗ[ℂ] Smooth F ζ hζ Q)
    (hA : ∀ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      @Continuous (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J)
        (Smooth F ζ hζ Q)
        (KPGlobalTorusFunctionData.smoothLevelTopology P.H P.character.toMonoidHom
          (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
          (KPGlobalTorusFunctionData.torusArchDomain F) (KPGlobalTorusFunctionData.torusArchDomain_open F)
          ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
            (KPGlobalTorusFunctionData.torus F ζ hζ).subtype))
        (KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ Q)
        (A ∘ KPGlobalTorusFunctionData.stageInclusion P.H P.character.toMonoidHom
          (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
          (fun J => (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
            (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) J)) : Continuous A := by
  let p := fun q : KPGlobalTorusFunctionData.finalSeminorms P.H P.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    (fun J => (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) => q.val
  let q := fun q : KPGlobalTorusFunctionData.finalSeminorms Q.H Q.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    (fun J => (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) => q.val
  have hp : WithSeminorms p := ⟨rfl⟩
  have hq : WithSeminorms q := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  apply WithSeminorms.continuous_of_continuous_comp
    (E := Smooth F ζ hζ P) (F := Smooth F ζ hζ Q)
    (𝕝 := ℂ) (𝕝₂ := ℂ) (τ₁₂ := RingHom.id ℂ) hq A
  intro r
  let u : KPGlobalTorusFunctionData.finalSeminorms P.H P.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    (fun J => (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) :=
    ⟨r.val.comp A, fun J => by
      letI := KPGlobalTorusFunctionData.smoothLevelTopology P.H P.character.toMonoidHom
        (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
        (KPGlobalTorusFunctionData.torusArchDomain F) (KPGlobalTorusFunctionData.torusArchDomain_open F)
        ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
      exact (hq.continuous_seminorm r).comp (hA J)⟩
  exact hp.continuous_seminorm u

def stageNormTwist (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ (twist F ζ hζ P s) J :=
  (scalarNormTwist F ζ hζ P s).restrict
    (scalarNormTwist_mem_smoothLevel F ζ hζ P s ha hl J)

def stageNormUntwist (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ (-s)) (hl : NormPowerLevelTrivial F ζ hζ (-s))
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ (twist F ζ hζ P s) J →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J :=
  (scalarNormUntwist F ζ hζ P s).restrict
    (scalarNormUntwist_mem_smoothLevel F ζ hζ P s ha hl J)

theorem stageNormTwist_continuous (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    letI := KPGlobalTorusFunctionData.smoothLevelTopology P.H P.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
    letI := KPGlobalTorusFunctionData.smoothLevelTopology (twist F ζ hζ P s).H
      (twist F ζ hζ P s).character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
    Continuous (stageNormTwist F ζ hζ P s ha hl J) := by
  apply JetMultiplierRaw.linearMap_continuous
    P.H P.character.toMonoidHom (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
    (KPGlobalTorusFunctionData.torusArchDomain F) (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
    (twist F ζ hζ P s).character.toMonoidHom (stageNormTwist F ζ hζ P s ha hl J)
    (normPower F ζ hζ s) ha
  intro f t
  rfl

theorem stageNormUntwist_continuous (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ (-s)) (hl : NormPowerLevelTrivial F ζ hζ (-s))
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    letI := KPGlobalTorusFunctionData.smoothLevelTopology (twist F ζ hζ P s).H
      (twist F ζ hζ P s).character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
    letI := KPGlobalTorusFunctionData.smoothLevelTopology P.H P.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
    Continuous (stageNormUntwist F ζ hζ P s ha hl J) := by
  apply JetMultiplierRaw.linearMap_continuous
    P.H (twist F ζ hζ P s).character.toMonoidHom (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
    (KPGlobalTorusFunctionData.torusArchDomain F) (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
    P.character.toMonoidHom (stageNormUntwist F ζ hζ P s ha hl J)
    (normPower F ζ hζ (-s)) ha
  intro f t
  rfl

theorem smoothNormTwistLinearEquiv_continuous (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (hai : NormPowerArchSmooth F ζ hζ (-s)) (hli : NormPowerLevelTrivial F ζ hζ (-s)) :
    Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli) := by
  apply smoothUnion_linearMap_continuous_of_stages F ζ hζ P (twist F ζ hζ P s)
    (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli).toLinearMap
  intro J
  letI := KPGlobalTorusFunctionData.smoothLevelTopology P.H P.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  letI := KPGlobalTorusFunctionData.smoothLevelTopology (twist F ζ hζ P s).H
    (twist F ζ hζ P s).character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  have hc := KPGlobalTorusFunctionData.stageInclusion_continuous
    (twist F ζ hζ P s).H (twist F ζ hζ P s).character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    (fun J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
      (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) J
  exact hc.comp (stageNormTwist_continuous F ζ hζ P s ha hl J)

theorem smoothNormTwistLinearEquiv_symm_continuous (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (hai : NormPowerArchSmooth F ζ hζ (-s)) (hli : NormPowerLevelTrivial F ζ hζ (-s)) :
    Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli).symm := by
  apply smoothUnion_linearMap_continuous_of_stages F ζ hζ (twist F ζ hζ P s) P
    (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli).symm.toLinearMap
  intro J
  letI := KPGlobalTorusFunctionData.smoothLevelTopology P.H P.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  letI := KPGlobalTorusFunctionData.smoothLevelTopology (twist F ζ hζ P s).H
    (twist F ζ hζ P s).character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  have hc := KPGlobalTorusFunctionData.stageInclusion_continuous
    P.H P.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ) (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    (fun J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
      (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) J
  exact hc.comp (stageNormUntwist_continuous F ζ hζ P s hai hli J)

def smoothNormTwistContinuousLinearEquiv (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (hai : NormPowerArchSmooth F ζ hζ (-s)) (hli : NormPowerLevelTrivial F ζ hζ (-s))
    (hc : Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli))
    (hci : Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli).symm) :
    Smooth F ζ hζ P ≃L[ℂ] Smooth F ζ hζ (twist F ζ hζ P s) :=
  { smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli with
    continuous_toFun := hc
    continuous_invFun := hci }

@[simp] theorem smoothNormTwistContinuousLinearEquiv_formula
    (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (hai : NormPowerArchSmooth F ζ hζ (-s)) (hli : NormPowerLevelTrivial F ζ hζ (-s))
    (hc : Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli))
    (hci : Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli).symm)
    (f : Smooth F ζ hζ P) (t : E F ζ hζ) :
    (smoothNormTwistContinuousLinearEquiv F ζ hζ P s ha hl hai hli hc hci f).val.val t =
      normPower F ζ hζ s t * f.val.val t := rfl

@[simp] theorem smoothNormTwistContinuousLinearEquiv_inverse_formula
    (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (hai : NormPowerArchSmooth F ζ hζ (-s)) (hli : NormPowerLevelTrivial F ζ hζ (-s))
    (hc : Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli))
    (hci : Continuous (smoothNormTwistLinearEquiv F ζ hζ P s ha hl hai hli).symm)
    (f : Smooth F ζ hζ (twist F ζ hζ P s)) (t : E F ζ hζ) :
    ((smoothNormTwistContinuousLinearEquiv F ζ hζ P s ha hl hai hli hc hci).symm f).val.val t =
      normPower F ζ hζ (-s) t * f.val.val t := rfl

def normTwistOfConditions (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s) :
    Smooth F ζ hζ P ≃L[ℂ] Smooth F ζ hζ (twist F ζ hζ P s) :=
  smoothNormTwistContinuousLinearEquiv F ζ hζ P s ha hl
    (normPowerArchSmooth_neg F ζ hζ s ha) (normPowerLevelTrivial_neg F ζ hζ s hl)
    (smoothNormTwistLinearEquiv_continuous F ζ hζ P s ha hl _ _)
    (smoothNormTwistLinearEquiv_symm_continuous F ζ hζ P s ha hl _ _)

@[simp] theorem normTwistOfConditions_formula (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (f : Smooth F ζ hζ P) (t : E F ζ hζ) :
    (normTwistOfConditions F ζ hζ P s ha hl f).val.val t =
      normPower F ζ hζ s t * f.val.val t := rfl

@[simp] theorem normTwistOfConditions_inverse_formula (P : Polarization F ζ hζ) (s : ℂ)
    (ha : NormPowerArchSmooth F ζ hζ s) (hl : NormPowerLevelTrivial F ζ hζ s)
    (f : Smooth F ζ hζ (twist F ζ hζ P s)) (t : E F ζ hζ) :
    ((normTwistOfConditions F ζ hζ P s ha hl).symm f).val.val t =
      normPower F ζ hζ (-s) t * f.val.val t := rfl

def normTwist (P : Polarization F ζ hζ) (s : ℂ) :
    Smooth F ζ hζ P ≃L[ℂ] Smooth F ζ hζ (twist F ζ hζ P s) :=
  normTwistOfConditions F ζ hζ P s
    (normPowerArchSmooth_of_chart_formula F ζ hζ
      (AnalyticInputs.delta_chart_formula F ζ hζ) s)
    (normPowerLevelTrivial_of_torus_closed F ζ hζ
      (AnalyticInputs.actualtorusclosed F ζ hζ) s)

 theorem normTwist_formula (P : Polarization F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ P) (t : E F ζ hζ) :
    (normTwist F ζ hζ P s f).val.val t = normPower F ζ hζ s t * f.val.val t := rfl

 theorem normTwist_inverse_formula (P : Polarization F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ (twist F ζ hζ P s)) (t : E F ζ hζ) :
    ((normTwist F ζ hζ P s).symm f).val.val t =
      normPower F ζ hζ (-s) t * f.val.val t := by
  have h := normTwist_formula F ζ hζ P s ((normTwist F ζ hζ P s).symm f) t
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, ← mul_assoc, mul_comm (normPower F ζ hζ (-s) t), normPower_cancel, one_mul]

abbrev rationalModel := KPGlobalTorusPeriodizationInverse.rationalModel F ζ hζ
abbrev productModel (C : ModelData F ζ hζ) :=
  KPGlobalTorusPeriodizationInverse.productModel F ζ hζ C
abbrev Rational (s : ℂ) := Smooth F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)
abbrev Product (C : ModelData F ζ hζ) (s : ℂ) :=
  Smooth F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)

def twistedP (C : ModelData F ζ hζ) (s : ℂ) :
    Product F ζ hζ C s →L[ℂ] Rational F ζ hζ s :=
  (normTwist F ζ hζ (rationalModel F ζ hζ) s).toContinuousLinearMap.comp
    ((KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C).comp
      (normTwist F ζ hζ (productModel F ζ hζ C) s).symm.toContinuousLinearMap)

def twistedQ (C : ModelData F ζ hζ) (s : ℂ) :
    Rational F ζ hζ s →L[ℂ] Product F ζ hζ C s :=
  (normTwist F ζ hζ (productModel F ζ hζ C) s).toContinuousLinearMap.comp
    ((KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C).comp
      (normTwist F ζ hζ (rationalModel F ζ hζ) s).symm.toContinuousLinearMap)

 theorem twistedP_twistedQ (C : ModelData F ζ hζ) (s : ℂ) (f : Rational F ζ hζ s) :
    twistedP F ζ hζ C s (twistedQ F ζ hζ C s f) = f := by
  simp only [twistedP, twistedQ, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    KPGlobalTorusPeriodizationInverse.periodization_averaging,
    KPGlobalTorusPeriodizationInverse.averaging_periodization,
    ContinuousLinearEquiv.apply_symm_apply]

 theorem twistedQ_twistedP (C : ModelData F ζ hζ) (s : ℂ) (f : Product F ζ hζ C s) :
    twistedQ F ζ hζ C s (twistedP F ζ hζ C s f) = f := by
  simp only [twistedP, twistedQ, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    KPGlobalTorusPeriodizationInverse.periodization_averaging,
    KPGlobalTorusPeriodizationInverse.averaging_periodization,
    ContinuousLinearEquiv.apply_symm_apply]

 theorem twistedP_transport (C : ModelData F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ (productModel F ζ hζ C)) :
    twistedP F ζ hζ C s (normTwist F ζ hζ (productModel F ζ hζ C) s f) =
      normTwist F ζ hζ (rationalModel F ζ hζ) s
        (KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C f) := by
  simp [twistedP]

 theorem twistedQ_transport (C : ModelData F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ (rationalModel F ζ hζ)) :
    twistedQ F ζ hζ C s (normTwist F ζ hζ (rationalModel F ζ hζ) s f) =
      normTwist F ζ hζ (productModel F ζ hζ C) s
        (KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C f) := by
  simp [twistedQ]

private theorem normTwist_rightAction (P : Polarization F ζ hζ) (s : ℂ)
    (a : E F ζ hζ) (f : Smooth F ζ hζ P) :
    KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ (twist F ζ hζ P s) a
      (normTwist F ζ hζ P s f) = normPower F ζ hζ s a •
        normTwist F ζ hζ P s (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P a f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext t
  change (normTwist F ζ hζ P s f).val.val (t * a) =
    normPower F ζ hζ s a * (normTwist F ζ hζ P s
      (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P a f)).val.val t
  rw [normTwist_formula, normTwist_formula,
    KPGlobalTorusPeriodizationInverse.rightAction_formula, normPower_mul]
  ring

 theorem twistedP_intertwines (C : ModelData F ζ hζ) (s : ℂ)
    (a : E F ζ hζ) (f : Product F ζ hζ C s) :
    twistedP F ζ hζ C s
        (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
          (twist F ζ hζ (productModel F ζ hζ C) s) a f) =
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
        (twist F ζ hζ (rationalModel F ζ hζ) s) a (twistedP F ζ hζ C s f) := by
  obtain ⟨u, rfl⟩ := (normTwist F ζ hζ (productModel F ζ hζ C) s).surjective f
  rw [normTwist_rightAction, map_smul, twistedP_transport, twistedP_transport,
    normTwist_rightAction, KPGlobalTorusPeriodizationInverse.periodization_intertwines]

 theorem twistedQ_intertwines (C : ModelData F ζ hζ) (s : ℂ)
    (a : E F ζ hζ) (f : Rational F ζ hζ s) :
    twistedQ F ζ hζ C s
        (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
          (twist F ζ hζ (rationalModel F ζ hζ) s) a f) =
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
        (twist F ζ hζ (productModel F ζ hζ C) s) a (twistedQ F ζ hζ C s f) := by
  obtain ⟨u, rfl⟩ := (normTwist F ζ hζ (rationalModel F ζ hζ) s).surjective f
  rw [normTwist_rightAction, map_smul, twistedQ_transport, twistedQ_transport,
    normTwist_rightAction, KPGlobalTorusPeriodizationInverse.averaging_intertwines]

 theorem twistedP_rational_formula (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.PeriodizationRepresentatives F ζ hζ C)
    (hr : ∀ a, ∃ y : Fˣ, r.lift a = KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y)
    (f : Product F ζ hζ C s) (t : E F ζ hζ) :
    (twistedP F ζ hζ C s f).val.val t = ∑' a, f.val.val ((r.lift a).val * t) := by
  change (normTwist F ζ hζ (rationalModel F ζ hζ) s
    (KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C
      ((normTwist F ζ hζ (productModel F ζ hζ C) s).symm f))).val.val t = _
  rw [normTwist_formula, KPGlobalTorusPeriodizationInverse.periodization_rational_formula
    F ζ hζ C r hr, ← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [normTwist_inverse_formula, normPower_mul]
  obtain ⟨y, hy⟩ := hr a
  have hn : normPower F ζ hζ (-s) (r.lift a).val = 1 := by
    rw [hy]
    change normPower F ζ hζ (-s) (KPGlobalTorusFunctionData.s F ζ hζ y) = 1
    simp [normPower, delta_rational]
  rw [hn, one_mul, ← mul_assoc, normPower_cancel, one_mul]

def twistedIntegrand (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ)
    (x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C) : ℂ :=
  (((twist F ζ hζ (productModel F ζ hζ C) s).character (r.lift x))⁻¹ : ℂˣ) *
    f.val.val ((r.lift x).val * t)

private theorem twistedIntegrand_eq (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ) :
    twistedIntegrand F ζ hζ C s r f t = fun x =>
      normPower F ζ hζ s t * KPGlobalTorusPeriodizationInverse.averagingIntegrand F ζ hζ C r
        ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f) t x := by
  funext x
  simp only [twistedIntegrand, KPGlobalTorusPeriodizationInverse.averagingIntegrand,
    normTwist_inverse_formula, normPower_mul]
  simp only [twist, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Units.val_inv_eq_inv_val, Units.val_mul]
  change (((productModel F ζ hζ C).character (r.lift x) : ℂ) *
    normPower F ζ hζ s (r.lift x).val)⁻¹ * f.val.val ((r.lift x).val * t) = _
  have hi : (normPower F ζ hζ s (r.lift x).val)⁻¹ =
      normPower F ζ hζ (-s) (r.lift x).val :=
    inv_eq_of_mul_eq_one_right (normPower_cancel F ζ hζ s (r.lift x).val)
  rw [mul_inv, hi]
  have hc := normPower_cancel F ζ hζ s t
  change _ = normPower F ζ hζ s t *
    ((((productModel F ζ hζ C).character (r.lift x) : ℂ)⁻¹) *
      (normPower F ζ hζ (-s) (r.lift x).val * normPower F ζ hζ (-s) t *
        f.val.val ((r.lift x).val * t)))
  linear_combination -(((productModel F ζ hζ C).character (r.lift x) : ℂ)⁻¹ *
    normPower F ζ hζ (-s) (r.lift x).val * f.val.val ((r.lift x).val * t)) * hc

 theorem twistedIntegrand_independent (C : ModelData F ζ hζ) (s : ℂ)
    (r r' : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ) :
    twistedIntegrand F ζ hζ C s r f t = twistedIntegrand F ζ hζ C s r' f t := by
  rw [twistedIntegrand_eq, twistedIntegrand_eq]
  funext x
  rw [KPGlobalTorusPeriodizationInverse.averagingIntegrand_independent F ζ hζ C r r']

 theorem twistedIntegrand_integrable (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ) :
    Integrable (twistedIntegrand F ζ hζ C s r f t)
      (KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C) := by
  rw [twistedIntegrand_eq]
  exact (KPGlobalTorusPeriodizationInverse.averagingIntegrand_integrable F ζ hζ C r
    ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f) t).const_mul _

 theorem twistedQ_formula (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ) :
    (twistedQ F ζ hζ C s f).val.val t =
      ∫ x, twistedIntegrand F ζ hζ C s r f t
        x ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C := by
  change (normTwist F ζ hζ (productModel F ζ hζ C) s
    (KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C
      ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f))).val.val t = _
  rw [normTwist_formula, KPGlobalTorusPeriodizationInverse.averaging_formula F ζ hζ C r,
    twistedIntegrand_eq, integral_const_mul]

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport

end

end
