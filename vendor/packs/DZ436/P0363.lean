-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0343
public import DZ436.P0359
public import DZ436.P0319
public import DZ436.P0318
public import DZ436.P0287
public import DZ436.P0316
public import DZ436.P0242
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.CoprimeResidues.UnitOrbitsAndFibers
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

theorem coprimeIdealResidueRayClass_eq_iff_unit_orbit
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
    ∀ q r : coprimeIdealResidueUnits F m a hm ha hcop hmt,
      coprimeIdealResidueRayClass hF m a hm ha hcop hmt q =
        coprimeIdealResidueRayClass hF m a hm ha hcop hmt r ↔
      ∃ ε : residueUnitImage F m, r = ε • q := by
  letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
  intro q r
  constructor
  · intro h
    classical
    let η := rayCharacterOfGroupCharacter F m hm 1
    let E := chooseRayCharacterData (hm := hm) η
    let I := rayIdealFractionalIdeal F a ha
    let π := fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)
    obtain ⟨x, hx⟩ := coprimeIdealResidue_quotientMap_surjective m a hm ha hcop q.val
    obtain ⟨y, hy⟩ := coprimeIdealResidue_quotientMap_surjective m a hm ha hcop r.val
    let X : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
      ⟨algebraMap (𝓞 F) F x.val, coprimeIdealResidue_mem a ha x.val x.property⟩
    let Y : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
      ⟨algebraMap (𝓞 F) F y.val, coprimeIdealResidue_mem a ha y.val y.property⟩
    have hxπ : π X = q.val := hx
    have hyπ : π Y = r.val := hy
    have hx0 := coprimeIdealResidueUnits_lift_ne_zero hF m a hm ha hcop hmt η E q X hxπ
    have hy0 := coprimeIdealResidueUnits_lift_ne_zero hF m a hm ha hcop hmt η E r Y hyπ
    have hxN := coprimeIdealResidueUnits_integralElementIdeal_ne_bot hF m a hm ha hcop hmt η E q X hxπ
    have hyN := coprimeIdealResidueUnits_integralElementIdeal_ne_bot hF m a hm ha hcop hmt η E r Y hyπ
    have hxC := coprimeIdealResidueUnits_integralElementIdeal_coprime hF m a hm ha hcop hmt η E q X hxπ
    have hyC := coprimeIdealResidueUnits_integralElementIdeal_coprime hF m a hm ha hcop hmt η E r Y hyπ
    have hclass : rayIdealClass F m hm (integralElementIdeal I X) =
        rayIdealClass F m hm (integralElementIdeal I Y) := by
      rw [coprimeIdealResidueRayClass_lift hF m a hm ha hcop hmt η E q X hxπ,
        coprimeIdealResidueRayClass_lift hF m a hm ha hcop hmt η E r Y hyπ, h]
    rw [rayIdealClass_eq_some F m hm _ hxN hxC,
      rayIdealClass_eq_some F m hm _ hyN hyC] at hclass
    have hp := QuotientGroup.eq.mp (Option.some.inj hclass)
    change (rayIdealFractionalIdeal F (integralElementIdeal I X) hxN)⁻¹ *
      rayIdealFractionalIdeal F (integralElementIdeal I Y) hyN ∈
        ClassFieldTheory.rayPrincipalIdealSubgroup (narrowIdealModulus F m hm) at hp
    obtain ⟨z, hz, hzI⟩ := (ClassFieldTheory.mem_rayPrincipalIdealSubgroup_iff _ _).mp hp
    have hXI : rayIdealFractionalIdeal F (integralElementIdeal I X) hxN =
        toPrincipalIdeal (𝓞 F) F (Units.mk0 X.val hx0) * I⁻¹ := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal,
        rayIdealFractionalIdeal_coe, Units.val_mk0]
        using integralElementIdeal_coe I X
    have hYI : rayIdealFractionalIdeal F (integralElementIdeal I Y) hyN =
        toPrincipalIdeal (𝓞 F) F (Units.mk0 Y.val hy0) * I⁻¹ := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal,
        rayIdealFractionalIdeal_coe, Units.val_mk0]
        using integralElementIdeal_coe I Y
    have hspan : FractionalIdeal.spanSingleton (𝓞 F)⁰ (z.val * X.val) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ Y.val := by
      have he : toPrincipalIdeal (𝓞 F) F (z * Units.mk0 X.val hx0) =
          toPrincipalIdeal (𝓞 F) F (Units.mk0 Y.val hy0) := by
        rw [map_mul, hzI, hXI, hYI]
        simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
      simpa only [coe_toPrincipalIdeal, Units.val_mul, Units.val_mk0] using congrArg Units.val he
    obtain ⟨ε, hε⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan
    obtain ⟨b, d, hb0, hd0, hbd, hbm, hdm, _⟩ := positiveRayDenominator F m hm z hz
    have hres : Ideal.Quotient.mk m y.val =
        Ideal.Quotient.mk m (ε : 𝓞 F) * Ideal.Quotient.mk m x.val := by
      have hdy : d * y.val = (ε : 𝓞 F) * (b * x.val) := by
        apply NumberField.RingOfIntegers.coe_injective (K := F)
        push_cast
        change (d : F) * Y.val = (ε : F) * ((b : F) * X.val)
        rw [hbd, ← hε]
        change (d : F) * ((ε : F) * (z.val * X.val)) =
          (ε : F) * (((d : F) * z.val) * X.val)
        ring
      have hb : Ideal.Quotient.mk m b = 1 := by
        simpa only [map_sub, map_one, sub_eq_zero] using
          (Ideal.Quotient.eq_zero_iff_mem.mpr hbm)
      have hd : Ideal.Quotient.mk m d = 1 := by
        simpa only [map_sub, map_one, sub_eq_zero] using
          (Ideal.Quotient.eq_zero_iff_mem.mpr hdm)
      have he := congrArg (Ideal.Quotient.mk m) hdy
      simpa only [map_mul, hd, hb, one_mul] using he
    let εbar : residueUnitImage F m :=
      ⟨Units.map (Ideal.Quotient.mk m).toMonoidHom ε, ⟨ε, rfl⟩⟩
    refine ⟨εbar, ?_⟩
    apply (coprimeIdealResidueUnitsEquiv F m a hm ha hcop hmt).injective
    rw [coprimeIdealResidueUnitAction_apply]
    apply Units.ext
    simp only [Units.val_mul, coprimeIdealResidueUnitsEquiv_coe]
    rw [← hx, ← hy, coprimeIdealResidueReduction_mk, coprimeIdealResidueReduction_mk]
    · exact hres
    · exact x.property
    · exact y.property
  · rintro ⟨ε, rfl⟩
    let η := rayCharacterOfGroupCharacter F m hm 1
    exact (coprimeIdealResidueRayClass_unit_invariant hF m a hm ha hcop hmt
      η (chooseRayCharacterData η) ε q).symm

theorem coprimeIdealResidueRayClass_fiber_card
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (c : {c : RayIdealClass F m hm //
      rayToOrdinary F m hm c =
        (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹})
    (hc : c ∈ Set.range (coprimeIdealResidueRayClass hF m a hm ha hcop hmt)) :
    Nonempty {q : coprimeIdealResidueUnits F m a hm ha hcop hmt //
      coprimeIdealResidueRayClass hF m a hm ha hcop hmt q = c} ∧
    Nat.card {q : coprimeIdealResidueUnits F m a hm ha hcop hmt //
      coprimeIdealResidueRayClass hF m a hm ha hcop hmt q = c} =
        residueUnitImageCard F m := by
  classical
  letI := coprimeIdealResidueUnitAction F m a hm ha hcop hmt
  obtain ⟨q, rfl⟩ := hc
  refine ⟨⟨⟨q, rfl⟩⟩, ?_⟩
  let e : {r : coprimeIdealResidueUnits F m a hm ha hcop hmt //
      coprimeIdealResidueRayClass hF m a hm ha hcop hmt r =
        coprimeIdealResidueRayClass hF m a hm ha hcop hmt q} ≃
      MulAction.orbit (residueUnitImage F m) q :=
    Equiv.subtypeEquivRight (fun r => by
      rw [eq_comm, coprimeIdealResidueRayClass_eq_iff_unit_orbit hF m a hm ha hcop hmt]
      exact ⟨fun ⟨ε, hε⟩ => MulAction.mem_orbit_iff.mpr ⟨ε, hε.symm⟩,
        fun h => let ⟨ε, hε⟩ := MulAction.mem_orbit_iff.mp h; ⟨ε, hε.symm⟩⟩)
  exact (Nat.card_congr e).trans
    (coprimeIdealResidueUnitAction_orbit_card m a hm ha hcop hmt q).1

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.CoprimeResidues.OrdinaryClassFiberEquivalence
section








noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

private theorem classGroup_rayIdealFractionalIdeal (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) :
    ClassGroup.mk F (rayIdealFractionalIdeal F a ha) =
      ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩ := by
  convert ClassGroup.mk_mk0 F ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩ using 1
  congr 1

theorem coprimeIdealResidueRayClass_exists_integral_lift
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (c : RayIdealClass F m hm)
    (hc : rayToOrdinary F m hm c =
      (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹) :
    ∃ (x : F) (hx : x ∈ (rayIdealFractionalIdeal F a ha :
        FractionalIdeal (𝓞 F)⁰ F)),
      x ≠ 0 ∧
      integralElementIdeal (rayIdealFractionalIdeal F a ha) ⟨x, hx⟩ ⊔ m = ⊤ ∧
      rayIdealClass F m hm
        (integralElementIdeal (rayIdealFractionalIdeal F a ha) ⟨x, hx⟩) = some c := by
  classical
  obtain ⟨b, hb, hbcop, hbcls⟩ := exists_integral_inverse_rayIdealClass F m hm c⁻¹
  have hbcls : rayIdealClass F m hm b = some c := hbcls.trans (congrArg some (inv_inv c))
  have hbordinary := rayToOrdinary_rayIdealClass hm b hb hbcop c hbcls
  have heq : ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩ =
      (ClassGroup.mk0 ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩)⁻¹ := by
    rw [← classGroup_rayIdealFractionalIdeal a ha,
      ← classGroup_rayIdealFractionalIdeal b hb, ← hbordinary, hc, inv_inv]
  obtain ⟨x, hx0, hxab⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp heq
  have hxa : x ∈ a := (Ideal.span_singleton_le_iff_mem a).mp
    (hxab ▸ Ideal.mul_le_left)
  let y : F := algebraMap (𝓞 F) F x
  have hy : y ∈ (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F) :=
    coprimeIdealResidue_mem a ha x hxa
  have hbcoeff : integralElementIdeal (rayIdealFractionalIdeal F a ha) ⟨y, hy⟩ = b := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    change (integralElementIdeal (rayIdealFractionalIdeal F a ha) ⟨y, hy⟩ : FractionalIdeal (𝓞 F)⁰ F) = (b : FractionalIdeal (𝓞 F)⁰ F)
    rw [integralElementIdeal_integral_coe a ha x hxa hy, ← hxab,
      FractionalIdeal.coeIdeal_mul]
    rw [mul_right_comm, mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr ha), one_mul]
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff (algebraMap (𝓞 F) F) (NumberField.RingOfIntegers.coe_injective)).mpr hx0
  · simpa [hbcoeff] using hbcop
  · simpa [hbcoeff] using hbcls

private theorem integral_lift_isUnit_reduction
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤)
    (x : ↥(rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F))
    (hx : integralElementIdeal (rayIdealFractionalIdeal F a ha) x ⊔ m = ⊤) :
    IsUnit (coprimeIdealResidueReduction F m a hm ha hcop
      (fractionalIdealQuotientMk
        (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
        ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F) x)) := by
  obtain ⟨z, hz, hzx⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp x.property
  have hcoeff : Ideal.span {z} = a * integralElementIdeal (rayIdealFractionalIdeal F a ha) x := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    change (Ideal.span {z} : FractionalIdeal (𝓞 F)⁰ F) =
      ((a * integralElementIdeal (rayIdealFractionalIdeal F a ha) x : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.coeIdeal_mul, integralElementIdeal_coe,
      FractionalIdeal.coeIdeal_span_singleton, hzx]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val =
      (a : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val * (a : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    rw [mul_left_comm,
      mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr ha), mul_one]
  have hp : IsCoprime (Ideal.span {z}) m := by
    rw [hcoeff]
    exact (Ideal.isCoprime_iff_sup_eq.mpr hcop).mul_left
      (Ideal.isCoprime_iff_sup_eq.mpr hx)
  have hxx : x = ⟨(algebraMap (𝓞 F) F) z, coprimeIdealResidue_mem a ha z hz⟩ :=
    Subtype.ext hzx.symm
  rw [hxx, coprimeIdealResidueReduction_mk m a hm ha hcop z hz]
  obtain ⟨i, hi, j, hj, hij⟩ := hp.exists
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hi
  apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk m k)
  rw [← map_mul, ← map_one (Ideal.Quotient.mk m)]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  have heq : z * k - 1 = -j := by rw [mul_comm, hk, ← hij]; ring
  rw [heq]
  exact m.neg_mem hj

theorem coprimeIdealResidueRayClass_surjective
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤) :
    Function.Surjective (coprimeIdealResidueRayClass hF m a hm ha hcop hmt) := by
  classical
  intro c
  obtain ⟨x, hx, hx0, hxcop, hxcls⟩ :=
    coprimeIdealResidueRayClass_exists_integral_lift hF m a hm ha hcop hmt c.val c.property
  let q : coprimeIdealResidueUnits F m a hm ha hcop hmt :=
    ⟨fractionalIdealQuotientMk
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
      ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) ⟨x, hx⟩,
      integral_lift_isUnit_reduction m a hm ha hcop ⟨x, hx⟩ hxcop⟩
  refine ⟨q, Subtype.ext ?_⟩
  let η := rayCharacterOfGroupCharacter F m hm 1
  have hl := coprimeIdealResidueRayClass_lift hF m a hm ha hcop hmt
    η (chooseRayCharacterData η) q ⟨x, hx⟩ rfl
  exact Option.some.inj (hl.symm.trans hxcls)

theorem coprimeIdealResidueRayClass_fiber_card_all
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (c : {c : RayIdealClass F m hm //
      rayToOrdinary F m hm c =
        (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹}) :
    Nat.card {q : coprimeIdealResidueUnits F m a hm ha hcop hmt //
      coprimeIdealResidueRayClass hF m a hm ha hcop hmt q = c} =
        residueUnitImageCard F m := by
  exact (coprimeIdealResidueRayClass_fiber_card hF m a hm ha hcop hmt c
    (coprimeIdealResidueRayClass_surjective hF m a hm ha hcop hmt c)).2

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.AffineRepresentativeCosets
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

theorem exists_rayRepresentative_affine_multiplier
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (D : RayThetaRepresentatives F m hm)
    (q : coprimeIdealResidueUnits F m a hm ha hcop hmt)
    (x : {x : F // x ∈
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : fractionalIdealQuotientMk
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
      ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) x = q.val) :
    let c := (coprimeIdealResidueRayClass hF m a hm ha hcop hmt q).val
    ∃ (γ : Fˣ) (y : 𝓞 F),
      (rayIdealFractionalIdeal F (D.coset c).a (D.coset c).ideal_ne_bot :
        FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
          (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F) ∧
      (algebraMap (𝓞 F) F) y = (γ : F) * x.val ∧
      y ∈ (D.coset c).a ∧ y - 1 ∈ m ∧
      y - (D.coset c).b ∈ (D.coset c).a * m := by
  classical
  dsimp only
  let c := (coprimeIdealResidueRayClass hF m a hm ha hcop hmt q).val
  let A := (D.coset c).a
  let B := integralElementIdeal (rayIdealFractionalIdeal F a ha) x
  let η := rayCharacterOfGroupCharacter F m hm (1 : RayIdealClass F m hm →* ℂˣ)
  let E := chooseRayCharacterData (hm := hm) η
  have hx0 : x.val ≠ 0 := coprimeIdealResidueUnits_lift_ne_zero hF m a hm ha hcop hmt η E q x hx
  have hBc : rayIdealClass F m hm B = some c :=
    coprimeIdealResidueRayClass_lift hF m a hm ha hcop hmt η E q x hx
  have hAc : rayIdealClass F m hm A = some c⁻¹ := D.inverse_class c
  have hBA : rayIdealClass F m hm (B * A) = some 1 := by
    rw [rayIdealClass_mul, hBc, hAc]
    simp
  have hn : B * A ≠ ⊥ := by
    intro h
    have hh := rayIdealClass_eq_none F m hm (B * A) (Or.inl h)
    rw [hBA] at hh
    contradiction
  have hBAcop : B * A ⊔ m = ⊤ := by
    by_contra h
    have hh := rayIdealClass_eq_none F m hm (B * A) (Or.inr h)
    rw [hBA] at hh
    contradiction
  rw [rayIdealClass_eq_some F m hm (B * A) hn hBAcop] at hBA
  have hp := (QuotientGroup.eq_one_iff _).mp (Option.some.inj hBA)
  change rayIdealFractionalIdeal F (B * A) hn ∈
    ClassFieldTheory.rayPrincipalIdealSubgroup (narrowIdealModulus F m hm) at hp
  obtain ⟨u, hu, huI⟩ := (ClassFieldTheory.mem_rayPrincipalIdealSubgroup_iff _ _).mp hp
  have he : FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F) =
      ((B * A : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [coe_toPrincipalIdeal] using congrArg Units.val huI
  have hum : (u : F) ∈ ((B * A : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← he]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨y, hy, hyu⟩ := (FractionalIdeal.mem_coeIdeal _).mp hum
  change (algebraMap (𝓞 F) F) y = (u : F) at hyu
  have hy0 : (y : F) ≠ 0 := by
    change (algebraMap (𝓞 F) F) y ≠ 0
    rw [hyu]
    exact u.ne_zero
  have hyunit : Units.mk0 (y : F) hy0 = u := by
    apply Units.ext
    exact hyu
  have hyray := (integralNarrowRayCongruence F m hm y hy0).mp (hyunit ▸ hu)
  let γ : Fˣ := u / Units.mk0 x.val hx0
  have hγx : (γ : F) * x.val = (u : F) := by
    simp [γ, div_eq_mul_inv, mul_assoc, hx0]
  have hA : (rayIdealFractionalIdeal F A (D.coset c).ideal_ne_bot :
      FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F) := by
    have he' := he
    rw [FractionalIdeal.coeIdeal_mul, integralElementIdeal_coe] at he'
    have hγspan : FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val)⁻¹ := by
      rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
      simp only [γ, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [hγspan, he', rayIdealFractionalIdeal_coe]
    have hi : (a : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr ha
    have hxs : FractionalIdeal.spanSingleton (𝓞 F)⁰ x.val ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0
    field_simp
    simp [rayIdealFractionalIdeal_coe, hi]
  refine ⟨γ, y, hA, hyu.trans hγx.symm, Ideal.mul_le_right hy, hyray.1, ?_⟩
  have hyC : y ∈ RayCoset.C (D.coset c) :=
    (RayCoset.mem_C_iff (D.coset c) y).mpr
      ⟨Ideal.mul_le_right hy, (D.modulus_eq c).symm ▸ hyray.1⟩
  change y - (D.coset c).b ∈ (D.coset c).a * (D.coset c).m at hyC
  simpa only [D.modulus_eq c] using hyC

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayClasses.RepresentativePacketAverages
section








noncomputable section

open Classical
open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

 def cosetPrimalIndexEquiv (E : RayCoset.Data F) :
    {l : F // l ∈ ((rayIdealFractionalIdeal F E.a E.ideal_ne_bot *
      rayIdealFractionalIdeal F E.m E.modulus_ne_bot) : FractionalIdeal (𝓞 F)⁰ F)} ≃
      RayCoset.normalizedLattice E := by
  let s := affineResidueScale (rayIdealFractionalIdeal F E.a E.ideal_ne_bot)
  refine Equiv.ofBijective (fun l ↦ ⟨s • Theta.traceEmbedding F l.val, ?_⟩) ⟨?_, ?_⟩
  · rw [← commonNormalizedLattice_eq_normalizedLattice E]
    exact Submodule.mem_map.mpr ⟨Theta.traceEmbedding F l.val,
      (Theta.traceEmbedding_mem_traceIdealLattice F _).mpr l.property, rfl⟩
  · intro l k he
    apply Subtype.ext
    have ht := (smul_right_injective _ (affineResidueScale_pos
      (rayIdealFractionalIdeal F E.a E.ideal_ne_bot)).ne') (congrArg Subtype.val he)
    apply NumberField.mixedEmbedding_injective F
    simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed F) ht
  · intro v
    have hv := v.property
    have hv' : v.val ∈ commonNormalizedLattice E.m E.modulus_ne_bot
        (rayIdealFractionalIdeal F E.a E.ideal_ne_bot) := by
      simpa only [commonNormalizedLattice_eq_normalizedLattice] using hv
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hv'
    obtain ⟨l, hl, hle⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice F _ hw
    exact ⟨⟨l, hl⟩, Subtype.ext (by simpa only [s, hle, LinearMap.smul_apply, LinearMap.id_apply] using he)⟩

 def cosetBasepointLift (E : RayCoset.Data F) :
    {x : F // x ∈ (rayIdealFractionalIdeal F E.a E.ideal_ne_bot : FractionalIdeal (𝓞 F)⁰ F)} :=
  ⟨(E.b : F), (FractionalIdeal.mem_coeIdeal _).mpr ⟨E.b, E.basepoint_mem, rfl⟩⟩

private theorem coset_primal_integrand (E : RayCoset.Data F)
    (u : ℝ) (h : RayCoset.logHyperplane F) :
    (∑' l : RayCoset.normalizedLattice E,
      RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
        (RayCoset.normalizedBasepoint E + (l : NumberField.mixedEmbedding.euclidean.mixedSpace F)))) =
      affineResidueTheta E.m E.modulus_ne_bot
        (rayIdealFractionalIdeal F E.a E.ideal_ne_bot) (cosetBasepointLift E) u h := by
  rw [← (cosetPrimalIndexEquiv E).tsum_eq]
  unfold affineResidueTheta
  apply tsum_congr
  intro l
  change RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
      (RayCoset.normalizationScale E • Theta.traceEmbedding F (E.b : F) +
        affineResidueScale (rayIdealFractionalIdeal F E.a E.ideal_ne_bot) •
          Theta.traceEmbedding F l.val)) = _
  rw [RayCoset.normalizationScale, ← affineResidueScale_rayIdealFractionalIdeal E.a E.ideal_ne_bot]
  simp only [cosetBasepointLift, Theta.traceEmbedding, map_add, smul_add]

private theorem coset_dual_integrand (E : RayCoset.Data F)
    (u : ℝ) (h : RayCoset.logHyperplane F) :
    (∑' l : Theta.dualLattice (RayCoset.normalizedLattice E),
      Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
        (inner ℝ (l : NumberField.mixedEmbedding.euclidean.mixedSpace F)
          (RayCoset.normalizedBasepoint E) : ℂ)) *
      RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h)) l.val)) =
      affineResidueDualTheta E.m E.modulus_ne_bot
        (rayIdealFractionalIdeal F E.a E.ideal_ne_bot) (cosetBasepointLift E) u h := by
  rw [← (normalizedCosetDualIndexEquiv E).tsum_eq]
  unfold affineResidueDualTheta
  apply tsum_congr
  intro β
  rw [normalizedCosetDualIndex_tracePhase, normalizedCosetDualIndexEquiv_apply]
  rfl

theorem rayTheta_fδ_eq_affineResidueAverage
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (D : RayThetaRepresentatives F m hm)
    (q : coprimeIdealResidueUnits F m a hm ha hcop hmt)
    (x : {x : F // x ∈
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : fractionalIdealQuotientMk
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
      ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) x = q.val)
    (u : ℝ) (hu : 0 < u) :
    let c := (coprimeIdealResidueRayClass hF m a hm ha hcop hmt q).val
    RayTheta.fδ (D.coset c) ∅ u =
      (RayCoset.rayUnitTorsionCard F m : ℂ)⁻¹ *
        affineResidueAverage m hm (rayIdealFractionalIdeal F a ha) x u := by
  dsimp only
  let c := (coprimeIdealResidueRayClass hF m a hm ha hcop hmt q).val
  let I := rayIdealFractionalIdeal F a ha
  let J := rayIdealFractionalIdeal F (D.coset c).a (D.coset c).ideal_ne_bot
  obtain ⟨γ, y, hJ, hγy, hya, hym, hyb⟩ :=
    exists_rayRepresentative_affine_multiplier hF m a hm ha hcop hmt D q x hx
  let z : {z : F // z ∈ (J : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨(γ : F) * x.val, principalMul_mem_ideal I J γ hJ x⟩
  have hby : (cosetBasepointLift (D.coset c)).val - z.val ∈
      ((J * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((D.coset c).b : F) - (γ : F) * x.val ∈ _
    rw [← hγy, ← map_sub]
    simp only [Units.val_mul, rayIdealFractionalIdeal_coe, ← FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.mem_coeIdeal, J]
    refine ⟨(D.coset c).b - y, ?_, rfl⟩
    convert ((D.coset c).a * m).neg_mem hyb using 1 <;> ring
  rw [RayTheta.fδ, if_pos hu]
  simp_rw [coset_primal_integrand]
  change (RayCoset.rayUnitTorsionCard F (D.coset c).m : ℂ)⁻¹ *
    affineResidueAverage (D.coset c).m (D.coset c).modulus_ne_bot J
      (cosetBasepointLift (D.coset c)) u = _
  simp only [D.modulus_eq c]
  change (RayCoset.rayUnitTorsionCard F m : ℂ)⁻¹ *
    affineResidueAverage m hm J (cosetBasepointLift (D.coset c)) u = _
  congr 1
  rw [affineResidueAverage_congr m hm J (cosetBasepointLift (D.coset c)) u hu z hby]
  unfold affineResidueAverage
  simp_rw [show ∀ h, affineResidueTheta m hm J z u h =
      affineResidueTheta m hm I x u (h + principalNormalizedLogShift hF γ) from
    fun h ↦ affineResidueTheta_principal_mul hF m hm I J γ hJ x u hu h]
  exact rayUnitPeriodicLogHaarIntegral_translation F m hm _
    (affineResidueTheta_continuous m hm I x u hu)
    (affineResidueTheta_rayUnit_periodic hF m hm I x u hu)
    (principalNormalizedLogShift hF γ)

theorem rayTheta_gδDual_eq_affineResidueDualAverage
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (D : RayThetaRepresentatives F m hm)
    (q : coprimeIdealResidueUnits F m a hm ha hcop hmt)
    (x : {x : F // x ∈
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)})
    (hx : fractionalIdealQuotientMk
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
      ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) x = q.val)
    (u : ℝ) (hu : 0 < u) :
    let c := (coprimeIdealResidueRayClass hF m a hm ha hcop hmt q).val
    RayTheta.gδDual (D.coset c) ∅ u =
      ((RayCoset.rayUnitTorsionCard F m : ℂ) *
        (RayCoset.modulusCovolume F m : ℂ))⁻¹ *
        affineResidueDualAverage m hm (rayIdealFractionalIdeal F a ha) x u := by
  dsimp only
  let c := (coprimeIdealResidueRayClass hF m a hm ha hcop hmt q).val
  let I := rayIdealFractionalIdeal F a ha
  let J := rayIdealFractionalIdeal F (D.coset c).a (D.coset c).ideal_ne_bot
  obtain ⟨γ, y, hJ, hγy, hya, hym, hyb⟩ :=
    exists_rayRepresentative_affine_multiplier hF m a hm ha hcop hmt D q x hx
  let z : {z : F // z ∈ (J : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨(γ : F) * x.val, principalMul_mem_ideal I J γ hJ x⟩
  have hby : (cosetBasepointLift (D.coset c)).val - z.val ∈
      ((J * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((D.coset c).b : F) - (γ : F) * x.val ∈ _
    rw [← hγy, ← map_sub]
    simp only [Units.val_mul, rayIdealFractionalIdeal_coe, ← FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.mem_coeIdeal, J]
    refine ⟨(D.coset c).b - y, ?_, rfl⟩
    convert ((D.coset c).a * m).neg_mem hyb using 1 <;> ring
  rw [RayTheta.gδDual, if_pos hu]
  simp_rw [coset_dual_integrand]
  change ((RayCoset.rayUnitTorsionCard F (D.coset c).m : ℂ) *
    (RayCoset.modulusCovolume F (D.coset c).m : ℂ))⁻¹ *
    affineResidueDualAverage (D.coset c).m (D.coset c).modulus_ne_bot J
      (cosetBasepointLift (D.coset c)) u = _
  simp only [D.modulus_eq c]
  congr 1
  rw [affineResidueDualAverage_congr m hm J (cosetBasepointLift (D.coset c)) u hu z hby]
  unfold affineResidueDualAverage
  simp_rw [show ∀ h, affineResidueDualTheta m hm J z u h =
      affineResidueDualTheta m hm I x u (h + principalNormalizedLogShift hF γ) from
    fun h ↦ affineResidueDualTheta_principal_mul hF m hm I J γ hJ x u hu h]
  exact rayUnitPeriodicLogHaarIntegral_translation F m hm _
    (affineResidueDualTheta_continuous m hm I x u hu)
    (affineResidueDualTheta_rayUnit_periodic hF m hm I x u hu)
    (principalNormalizedLogShift hF γ)

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayClasses.ResidueFiberAveraging
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

theorem residueFiber_normalizers_ne_zero
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    (residueUnitImageCard F m : ℂ) ≠ 0 ∧
      (RayCoset.rayUnitTorsionCard F m : ℂ) ≠ 0 ∧
      (RayCoset.modulusCovolume F m : ℂ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (residueUnitImageCard_pos hm).ne'
  · exact_mod_cast (RayCoset.rayUnitTorsionCard_pos F m).ne'
  · exact_mod_cast (RayCoset.modulusCovolume_pos m hm).ne'

section Coprime
variable (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
local notation "I" => rayIdealFractionalIdeal F a ha
local notation "R" => coprimeIdealResidue F m a hm ha
local notation "U" => coprimeIdealResidueUnits F m a hm ha hcop hmt
local notation "Fiber" => {c : RayIdealClass F m hm //
  rayToOrdinary F m hm c = (ClassGroup.mk F I)⁻¹}

theorem coprimeIdealResidueRayClass_sum_fiber (f : Fiber → ℂ) :
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI : Finite U := inferInstanceAs
      (Finite {q : R // IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q)})
    letI := Fintype.ofFinite U
    letI := Fintype.ofFinite Fiber
    (∑ q : U, f (coprimeIdealResidueRayClass hF m a hm ha hcop hmt q)) =
      (residueUnitImageCard F m : ℂ) * ∑ c : Fiber, f c := by
  classical
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI : Finite U := inferInstanceAs
    (Finite {q : R // IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q)})
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite Fiber
  rw [← Fintype.sum_fiberwise' (coprimeIdealResidueRayClass hF m a hm ha hcop hmt) f,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact_mod_cast (by
    rw [← Nat.card_eq_fintype_card]
    exact coprimeIdealResidueRayClass_fiber_card_all hF m a hm ha hcop hmt c)

variable (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η)
    (D : RayThetaRepresentatives F m hm) (u : ℝ) (hu : 0 < u)

private theorem sum_residue_eq_sum_units (B : R → ℂ) [Fintype R] [Fintype U] :
    (∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q * B q) =
      ∑ q : U, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q.val * B q.val := by
  classical
  unfold coprimeIdealResidueUnits at *
  have hz : (∑ q : {q : R // ¬ IsUnit
      (coprimeIdealResidueReduction F m a hm ha hcop q)},
      coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q.val * B q.val) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    rw [coprimeIdealResidueCoefficient_eq_zero_of_not_isUnit
      hF m a hm ha hcop hmt η E q.val q.property, zero_mul]
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun q : R => IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q))
    (fun q => coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q * B q)
  convert (by simpa only [hz, add_zero] using hs.symm) using 1
  congr 1
  ext q
  exact ⟨fun _ => @Finset.mem_univ _ (Subtype.fintype
    (fun q : R => IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q))) q,
    fun _ => @Finset.mem_univ _ _ q⟩

theorem coprimeIdealResidueAverage_sum_fiber :
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI := Fintype.ofFinite R
    letI := Fintype.ofFinite Fiber
    (∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
      coprimeIdealResidueAverage hF m a hm ha hcop u hu q) =
      (residueUnitImageCard F m : ℂ) *
        ∑ c : Fiber, E.ψ c.val *
          ((RayCoset.rayUnitTorsionCard F m : ℂ) *
            RayTheta.fδ (D.coset c.val) ∅ u) := by
  classical
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite R
  letI : Finite U := inferInstanceAs
    (Finite {q : R // IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q)})
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite Fiber
  rw [sum_residue_eq_sum_units hF m a hm ha hcop hmt η E]
  rw [← coprimeIdealResidueRayClass_sum_fiber hF m a hm ha hcop hmt
    (fun c => E.ψ c.val * ((RayCoset.rayUnitTorsionCard F m : ℂ) *
      RayTheta.fδ (D.coset c.val) ∅ u))]
  apply Finset.sum_congr rfl
  intro q _
  rw [coprimeIdealResidueCoefficient_eq_character hF m a hm ha hcop hmt η E q]
  congr 1
  obtain ⟨x, hx⟩ := fractionalIdealQuotientMk_surjective
    (I : FractionalIdeal (𝓞 F)⁰ F)
    ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F) q.val
  have ht := rayTheta_fδ_eq_affineResidueAverage hF m a hm ha hcop hmt D q x hx u hu
  dsimp only at ht
  rw [ht, ← hx, coprimeIdealResidueAverage_mk hF m a hm ha hcop u hu]
  rw [← mul_assoc, mul_inv_cancel₀ (residueFiber_normalizers_ne_zero m hm).2.1, one_mul]

theorem coprimeIdealResidueDualAverage_sum_fiber :
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI := Fintype.ofFinite R
    letI := Fintype.ofFinite Fiber
    (∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
      coprimeIdealResidueDualAverage hF m a hm ha hcop u hu q) =
      (residueUnitImageCard F m : ℂ) *
        ∑ c : Fiber, E.ψ c.val *
          (((RayCoset.rayUnitTorsionCard F m : ℂ) *
            (RayCoset.modulusCovolume F m : ℂ)) *
              RayTheta.gδDual (D.coset c.val) ∅ u) := by
  classical
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite R
  letI : Finite U := inferInstanceAs
    (Finite {q : R // IsUnit (coprimeIdealResidueReduction F m a hm ha hcop q)})
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite Fiber
  rw [sum_residue_eq_sum_units hF m a hm ha hcop hmt η E]
  rw [← coprimeIdealResidueRayClass_sum_fiber hF m a hm ha hcop hmt
    (fun c => E.ψ c.val * (((RayCoset.rayUnitTorsionCard F m : ℂ) *
      (RayCoset.modulusCovolume F m : ℂ)) * RayTheta.gδDual (D.coset c.val) ∅ u))]
  apply Finset.sum_congr rfl
  intro q _
  rw [coprimeIdealResidueCoefficient_eq_character hF m a hm ha hcop hmt η E q]
  congr 1
  obtain ⟨x, hx⟩ := fractionalIdealQuotientMk_surjective
    (I : FractionalIdeal (𝓞 F)⁰ F)
    ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F) q.val
  have ht := rayTheta_gδDual_eq_affineResidueDualAverage hF m a hm ha hcop hmt D q x hx u hu
  dsimp only at ht
  rw [ht, ← hx, coprimeIdealResidueDualAverage_mk hF m a hm ha hcop u hu]
  rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero
    (residueFiber_normalizers_ne_zero m hm).2.1
    (residueFiber_normalizers_ne_zero m hm).2.2), one_mul]

end Coprime

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayClasses.OrdinaryClassFibers
section








noncomputable section

open Classical
open scoped NumberField nonZeroDivisors
open MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

def coprimeIdealDualKernel (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (u : ℝ) (h : RayCoset.logHyperplane F)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F)}) : ℂ :=
  RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
    (((Ideal.absNorm a : ℝ) ^ (-(Module.finrank ℚ F : ℝ)⁻¹))⁻¹ •
      Theta.traceConjugation F (Theta.traceEmbedding F β.val)))

theorem rayTheta_primal_fiber_eq_weightedIdealBlock
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η)
    (D : RayThetaRepresentatives F m hm) (u : ℝ) (hu : 0 < u) :
    letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
    (∑ c ∈ Finset.univ.filter (fun c : RayIdealClass F m hm =>
      rayToOrdinary F m hm c = (ClassGroup.mk F
        (rayIdealFractionalIdeal F a ha))⁻¹),
      E.ψ c * RayTheta.fδ (D.coset c) ∅ u) =
        weightedIdealBlock hF hm hmt η (rayIdealFractionalIdeal F a ha) u := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  letI : Fintype {c : RayIdealClass F m hm //
    rayToOrdinary F m hm c = (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹} :=
    Fintype.ofFinite _
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite (coprimeIdealResidue F m a hm ha)
  rw [Finset.sum_subtype (F := Fintype.ofFinite _) (p := fun c : RayIdealClass F m hm =>
    rayToOrdinary F m hm c = (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹)
    _ (by intro c; simp)]
  rw [weightedIdealBlock_eq_sum_residue_averages hF m a hm ha hcop hmt η E u hu,
    coprimeIdealResidueAverage_sum_fiber hF m a hm ha hcop hmt η E D u hu]
  obtain ⟨hd, hw, _⟩ := residueFiber_normalizers_ne_zero m hm
  simp_rw [mul_left_comm (E.ψ _) (RayCoset.rayUnitTorsionCard F m : ℂ),
    ← Finset.mul_sum]
  simp [Nat.cast_mul, ← mul_assoc, hd, hw]

theorem rayTheta_dual_fiber_eq_residuePacketIntegral
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η)
    (D : RayThetaRepresentatives F m hm) (u : ℝ) (hu : 0 < u) :
    letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
    (∑ c ∈ Finset.univ.filter (fun c : RayIdealClass F m hm =>
      rayToOrdinary F m hm c = (ClassGroup.mk F
        (rayIdealFractionalIdeal F a ha))⁻¹),
      E.ψ c * RayTheta.gδDual (D.coset c) ∅ u) =
        ((residueUnitImageCard F m * RayCoset.rayUnitTorsionCard F m : ℕ) : ℂ)⁻¹ *
          (RayCoset.modulusCovolume F m : ℂ)⁻¹ *
          ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
            ∑' β : {β : F // β ∈ (Theta.traceDualIdealUnit F
              (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
                FractionalIdeal (𝓞 F)⁰ F)},
              coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β *
                coprimeIdealDualKernel m a hm ha u h β
            ∂Theta.normalizedLogHaar F := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  letI : Fintype {c : RayIdealClass F m hm //
    rayToOrdinary F m hm c = (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹} :=
    Fintype.ofFinite _
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite (coprimeIdealResidue F m a hm ha)
  rw [Finset.sum_subtype (F := Fintype.ofFinite _) (p := fun c : RayIdealClass F m hm =>
    rayToOrdinary F m hm c = (ClassGroup.mk F (rayIdealFractionalIdeal F a ha))⁻¹)
    _ (by intro c; simp)]
  have hpacket := coprimeIdealResidue_dual_common_averages hF m a hm ha hcop hmt η E u hu
  simp_rw [affineResidueScale_rayIdealFractionalIdeal] at hpacket
  change _ = _ * _ * _
  rw [show (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
      ∑' β, coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β *
        coprimeIdealDualKernel m a hm ha u h β ∂Theta.normalizedLogHaar F) =
      ∑ q, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
        coprimeIdealResidueDualAverage hF m a hm ha hcop u hu q from hpacket.symm]
  rw [coprimeIdealResidueDualAverage_sum_fiber hF m a hm ha hcop hmt η E D u hu]
  obtain ⟨hd, hw, hc⟩ := residueFiber_normalizers_ne_zero m hm
  simp_rw [mul_left_comm (E.ψ _) ((RayCoset.rayUnitTorsionCard F m : ℂ) *
    (RayCoset.modulusCovolume F m : ℂ)), ← Finset.mul_sum]
  simp only [Nat.cast_mul]
  field_simp
  <;> ring

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TraceQuotients.DualResidueGenerators
section









/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped NumberField nonZeroDivisors

variable {F : Type*} [Field F] [NumberField F]

def rayCodifferent (F : Type*) [Field F] [NumberField F] :
    FractionalIdeal (𝓞 F)⁰ F :=
  FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)

def rayDifferentFrac (F : Type*) [Field F] [NumberField F] :
    FractionalIdeal (𝓞 F)⁰ F := (rayCodifferent F)⁻¹

def rayDualFractionalIdeal (a : FractionalIdeal (𝓞 F)⁰ F) :
    FractionalIdeal (𝓞 F)⁰ F := rayCodifferent F * a⁻¹

def rayDualResidueNumerator (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F :=
  rayDualFractionalIdeal (a * (m : FractionalIdeal (𝓞 F)⁰ F))

abbrev rayDualResidueDenominator (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) (rayDualResidueNumerator m a : Submodule (𝓞 F) F) :=
  Submodule.comap (rayDualResidueNumerator m a : Submodule (𝓞 F) F).subtype
    (rayDualFractionalIdeal a : Submodule (𝓞 F) F)

abbrev rayDualResidueModule (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) :=
  (rayDualResidueNumerator m a : Submodule (𝓞 F) F) ⧸
    rayDualResidueDenominator m a

theorem rayCodifferent_ne_zero : rayCodifferent F ≠ 0 := by
  exact FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero

theorem rayDualResidueNumerator_ne_zero (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    rayDualResidueNumerator m a ≠ 0 := by
  exact mul_ne_zero rayCodifferent_ne_zero
    (inv_ne_zero (mul_ne_zero ha (FractionalIdeal.coeIdeal_ne_zero.mpr hm)))

theorem rayDualResidue_mul_eq (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    (m : FractionalIdeal (𝓞 F)⁰ F) * rayDualResidueNumerator m a =
      rayDualFractionalIdeal a := by
  have hM : (m : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hm
  simp only [rayDualResidueNumerator, rayDualFractionalIdeal, mul_inv_rev]
  calc
    _ = rayCodifferent F * a⁻¹ *
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (m : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ hM, mul_one]

theorem rayDualResidue_denominator_le (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    rayDualFractionalIdeal a ≤ rayDualResidueNumerator m a := by
  rw [← rayDualResidue_mul_eq m a hm ha]
  exact fractionalResidue_mul_le m (rayDualResidueNumerator m a)

theorem rayDualResidueDenominator_eq (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    rayDualResidueDenominator m a =
      fractionalResidueDenominator m (rayDualResidueNumerator m a) := by
  unfold rayDualResidueDenominator fractionalResidueDenominator
  rw [rayDualResidue_mul_eq m a hm ha]

theorem rayDualResidueModule_isTorsionBySet (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) :
    Module.IsTorsionBySet (𝓞 F) (rayDualResidueModule m a) (m : Set (𝓞 F)) := by
  by_cases hm : m = ⊥
  · subst m
    intro x r
    have hr : (r : 𝓞 F) = 0 := r.property
    rw [hr, zero_smul]
  by_cases ha : a = 0
  · subst a
    have hI : rayDualResidueNumerator m (0 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
      simp [rayDualResidueNumerator, rayDualFractionalIdeal]
    intro x r
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hy : y = 0 := by
      apply Subtype.ext
      have := y.property
      simpa [hI] using this
    rw [hy, Submodule.Quotient.mk_zero, smul_zero]
  change Module.IsTorsionBySet (𝓞 F)
    ((rayDualResidueNumerator m a : Submodule (𝓞 F) F) ⧸
      rayDualResidueDenominator m a) (m : Set (𝓞 F))
  rw [rayDualResidueDenominator_eq m a hm ha]
  exact fractionalResidueModule_isTorsionBySet m (rayDualResidueNumerator m a)

noncomputable instance rayDualResidueModuleModule (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) :
    Module ((𝓞 F) ⧸ m) (rayDualResidueModule m a) :=
  (rayDualResidueModule_isTorsionBySet m a).module

noncomputable def rayDualResidueModuleEquiv (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    rayDualResidueModule m a ≃ₗ[(𝓞 F) ⧸ m]
      fractionalResidueModule m (rayDualResidueNumerator m a) := by
  letI := (rayDualResidueModule_isTorsionBySet m a).isScalarTower (S := 𝓞 F)
  letI := (fractionalResidueModule_isTorsionBySet m
    (rayDualResidueNumerator m a)).isScalarTower (S := 𝓞 F)
  exact LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Submodule.quotEquivOfEq _ _ (rayDualResidueDenominator_eq m a hm ha))

@[simp] theorem rayDualResidueModuleEquiv_mk (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0)
    (x : (rayDualResidueNumerator m a : Submodule (𝓞 F) F)) :
    rayDualResidueModuleEquiv m a hm ha
      (Submodule.Quotient.mk (p := rayDualResidueDenominator m a) x) =
        Submodule.Quotient.mk
          (p := fractionalResidueDenominator m (rayDualResidueNumerator m a)) x := by
  exact Submodule.quotEquivOfEq_mk _ _ (rayDualResidueDenominator_eq m a hm ha) x

noncomputable def rayDualResidueEquiv (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    ((𝓞 F) ⧸ m) ≃ₗ[(𝓞 F) ⧸ m] rayDualResidueModule m a :=
  (fractionalResidueEquiv m (rayDualResidueNumerator m a) hm
    (rayDualResidueNumerator_ne_zero m a hm ha)).trans
      (rayDualResidueModuleEquiv m a hm ha).symm

noncomputable def rayDualResidueGenerator (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    rayDualResidueModule m a := rayDualResidueEquiv m a hm ha 1

theorem rayDualResidueGenerator_bijective (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (ha : a ≠ 0) :
    Function.Bijective (LinearMap.toSpanSingleton ((𝓞 F) ⧸ m)
      (rayDualResidueModule m a) (rayDualResidueGenerator m a hm ha)) := by
  have he : (LinearMap.toSpanSingleton ((𝓞 F) ⧸ m)
      (rayDualResidueModule m a) (rayDualResidueGenerator m a hm ha) :
      ((𝓞 F) ⧸ m) → rayDualResidueModule m a) = rayDualResidueEquiv m a hm ha := by
    funext k
    change k • rayDualResidueEquiv m a hm ha 1 = rayDualResidueEquiv m a hm ha k
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [he]
  exact (rayDualResidueEquiv m a hm ha).bijective

theorem rayDualResidueGenerator_lift_coprime (m : Ideal (𝓞 F))
    (a : FractionalIdeal (𝓞 F)⁰ F) (hm : m ≠ ⊥) (hm1 : m ≠ ⊤) (ha : a ≠ 0)
    (z : rayDualResidueModule m a)
    (hz : Function.Surjective (fun k : (𝓞 F) ⧸ m => k • z))
    (β : F) (hβ : β ∈ rayDualResidueNumerator m a)
    (hlift : Submodule.Quotient.mk (p := rayDualResidueDenominator m a)
      ⟨β, hβ⟩ = z) :
    β ≠ 0 ∧ ∃ b : Ideal (𝓞 F),
      b ≠ ⊥ ∧ m ⊔ b = ⊤ ∧
      (b : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ β *
        (a * (m : FractionalIdeal (𝓞 F)⁰ F)) * rayDifferentFrac F ∧
      FractionalIdeal.spanSingleton (𝓞 F)⁰ β =
        (b : FractionalIdeal (𝓞 F)⁰ F) * rayDualResidueNumerator m a := by
  let e := rayDualResidueModuleEquiv m a hm ha
  have hz' : Function.Surjective (fun k : (𝓞 F) ⧸ m => k • e z) := by
    intro y
    obtain ⟨k, hk⟩ := hz (e.symm y)
    refine ⟨k, ?_⟩
    change k • z = e.symm y at hk
    change k • e z = y
    rw [← e.map_smul, hk, e.apply_symm_apply]
  have hlift' : Submodule.Quotient.mk
      (p := fractionalResidueDenominator m (rayDualResidueNumerator m a))
      ⟨β, hβ⟩ = e z := by
    rw [← rayDualResidueModuleEquiv_mk m a hm ha, hlift]
  have hn := (fractionalResidueGenerator_lift_properties m _ hm hm1
    (rayDualResidueNumerator_ne_zero m a hm ha) (e z) hz' β hβ hlift').1
  obtain ⟨b, hb, hb0, hcop, hprincipal⟩ :=
    fractionalResidueGenerator_lift_coprime_ideal m _ hm hm1
      (rayDualResidueNumerator_ne_zero m a hm ha) (e z) hz' β hβ hlift'
  refine ⟨hn, b, hb0, hcop, ?_, hprincipal⟩
  rw [hb]
  simp only [fractionalResidueLiftIdeal, rayDualResidueNumerator,
    rayDualFractionalIdeal, rayDifferentFrac, mul_inv_rev, inv_inv]
  ac_rfl

@[simp] theorem rayDualResidueNumerator_one (m : Ideal (𝓞 F)) :
    rayDualResidueNumerator m 1 =
      (m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * rayCodifferent F := by
  simp only [rayDualResidueNumerator, rayDualFractionalIdeal, one_mul]
  exact mul_comm _ _

@[simp] theorem rayDualFractionalIdeal_one :
    rayDualFractionalIdeal (1 : FractionalIdeal (𝓞 F)⁰ F) = rayCodifferent F := by
  simp [rayDualFractionalIdeal]

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceBaseChange.IntegralTraceDual
section






noncomputable section
open scoped NumberField TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TraceBaseChange

variable (F : Type*) [Field F] [NumberField F]

instance fieldIntegerAlgebra (p : Nat.Primes) (v : PlacesAbove F p) :
    Algebra ℤ_[p] (v.val.adicCompletion F) :=
  ((fieldScalarMap F p v).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

instance fieldIntegerTower (p : Nat.Primes) (v : PlacesAbove F p) :
    IsScalarTower ℤ_[p] ℚ_[p] (v.val.adicCompletion F) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def localTraceAt (p : Nat.Primes) (v : PlacesAbove F p) :
    v.val.adicCompletion F →ₗ[ℚ_[p]] ℚ_[p] :=
  Algebra.trace ℚ_[p] (v.val.adicCompletion F)

def productTrace (p : Nat.Primes) : FieldProduct F p →ₗ[ℚ_[p]] ℚ_[p] :=
  ∑ v : PlacesAbove F p, (localTraceAt F p v).comp (LinearMap.proj (R := ℚ_[p]) v)

def padicIntegerLattice (p : Nat.Primes) : Submodule ℤ_[p] ℚ_[p] :=
  LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

def localTraceDual (p : Nat.Primes) (v : PlacesAbove F p) :
    Submodule ℤ_[p] (v.val.adicCompletion F) :=
  ⨅ y : v.val.adicCompletionIntegers F,
    (padicIntegerLattice p).comap
      (((localTraceAt F p v).comp (LinearMap.mulRight ℚ_[p] (y : v.val.adicCompletion F))).restrictScalars ℤ_[p])

def integralProductInclusion (p : Nat.Primes) : IntegralProduct F p →+* FieldProduct F p :=
  RingHom.pi fun v => (v.val.adicCompletionIntegers F).subtype.comp
    (Pi.evalRingHom (fun w : PlacesAbove F p => w.val.adicCompletionIntegers F) v)

def productTraceDual (p : Nat.Primes) : Submodule ℤ_[p] (FieldProduct F p) :=
  ⨅ y : IntegralProduct F p,
    (padicIntegerLattice p).comap
      (((productTrace F p).comp
        (LinearMap.mulRight ℚ_[p] (integralProductInclusion F p y))).restrictScalars ℤ_[p])

def productTraceDualFactors (p : Nat.Primes) : Submodule ℤ_[p] (FieldProduct F p) :=
  ⨅ v : PlacesAbove F p,
    (localTraceDual F p v).comap ((LinearMap.proj (R := ℚ_[p]) v).restrictScalars ℤ_[p])

def globalTraceDual : FractionalIdeal (𝓞 F)⁰ F :=
  FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)

def globalCodifferentSpan (p : Nat.Primes) (v : PlacesAbove F p) :
    Submodule ℤ_[p] (v.val.adicCompletion F) :=
  Submodule.span ℤ_[p]
    (algebraMap F (v.val.adicCompletion F) '' (globalTraceDual F : Set F))

def globalCodifferentIntegralSpan (p : Nat.Primes) (v : PlacesAbove F p) :
    Submodule (v.val.adicCompletionIntegers F) (v.val.adicCompletion F) :=
  Submodule.span (v.val.adicCompletionIntegers F)
    (algebraMap F (v.val.adicCompletion F) '' (globalTraceDual F : Set F))

theorem trace_pi_apply {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) R (A i))
    (x : ∀ i, A i) :
    Algebra.trace R (∀ i, A i) x = ∑ i, Algebra.trace R (A i) (x i) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (R := R) (Pi.basis b) x]
  rw [Matrix.trace]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.trace_eq_matrix_trace (R := R) (b i) (x i)]
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.diag_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
  simp only [Pi.basis_repr]
  congr 2
  simp [Pi.basis_apply]

theorem fieldTensorEquiv_tmul (p : Nat.Primes) (a : ℚ_[p]) (x : F)
    (v : PlacesAbove F p) :
    fieldTensorEquiv F p (a ⊗ₜ[ℚ] x) v =
      fieldScalarMap F p v a * algebraMap F (v.val.adicCompletion F) x := by
  letI : Algebra ℚ ((Rat.HeightOneSpectrum.primesEquiv.symm p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  change finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := F) _
    ((Algebra.TensorProduct.congr (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv
      (AlgEquiv.refl : F ≃ₐ[ℚ] F)) (a ⊗ₜ[ℚ] x)) v = _
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rw [finitePlaceTensorRingEquivAboveAdic_tmul]
  rfl

def fieldTensorAlgEquiv (p : Nat.Primes) :
    (ℚ_[p] ⊗[ℚ] F) ≃ₐ[ℚ_[p]] FieldProduct F p :=
  { fieldTensorEquiv F p with
    commutes' := fun a => by
      apply funext
      intro v
      rw [Algebra.TensorProduct.algebraMap_apply]
      change fieldTensorEquiv F p (a ⊗ₜ[ℚ] (1 : F)) v = fieldScalarMap F p v a
      rw [fieldTensorEquiv_tmul, map_one, mul_one] }

theorem traceBaseChange_eq_sum (p : Nat.Primes) (x : ℚ_[p] ⊗[ℚ] F) :
    Algebra.trace ℚ_[p] (ℚ_[p] ⊗[ℚ] F) x =
      productTrace F p (fieldTensorEquiv F p x) := by
  classical
  let e := fieldTensorAlgEquiv F p
  letI : FiniteDimensional ℚ_[p] (FieldProduct F p) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  letI (v : PlacesAbove F p) : FiniteDimensional ℚ_[p] (v.val.adicCompletion F) :=
    Module.Finite.of_surjective
      (LinearMap.proj (R := ℚ_[p]) (φ := fun w : PlacesAbove F p => w.val.adicCompletion F) v)
      (LinearMap.proj_surjective (R := ℚ_[p]) (φ := fun w : PlacesAbove F p => w.val.adicCompletion F) v)
  rw [← Algebra.trace_eq_of_algEquiv e]
  exact (trace_pi_apply (R := ℚ_[p]) (fun v : PlacesAbove F p => v.val.adicCompletion F)
    (fun v => Module.Free.chooseBasis ℚ_[p] (v.val.adicCompletion F)) (e x)).trans
      (by simp [productTrace, localTraceAt, e, fieldTensorAlgEquiv])

theorem trace_tensor_tmul (p : Nat.Primes) (a : ℚ_[p]) (x : F) :
    Algebra.trace ℚ_[p] (ℚ_[p] ⊗[ℚ] F) (a ⊗ₜ[ℚ] x) =
      a * algebraMap ℚ ℚ_[p] (Algebra.trace ℚ F x) := by
  have h := LinearMap.trace_baseChange (Algebra.lmul ℚ F x) ℚ_[p]
  rw [Algebra.baseChange_lmul] at h
  change Algebra.trace ℚ_[p] (ℚ_[p] ⊗[ℚ] F) (1 ⊗ₜ[ℚ] x) = _ at h
  rw [show a ⊗ₜ[ℚ] x = a • (1 ⊗ₜ[ℚ] x) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, h]
  rfl

theorem globalTraceDual_eq_span_traceDual :
    (globalTraceDual F).coeToSubmodule.restrictScalars ℤ =
      Submodule.span ℤ (Set.range (integralBasis F).traceDual) := by
  rw [globalTraceDual, FractionalIdeal.coe_dual_one]
  apply Submodule.traceDual_span_of_basis
  ext x
  simpa using (NumberField.mem_span_integralBasis (K := F) (x := x)).symm

theorem mem_localTraceDual (p : Nat.Primes) (v : PlacesAbove F p)
    (x : v.val.adicCompletion F) :
    x ∈ localTraceDual F p v ↔ ∀ y : v.val.adicCompletionIntegers F,
      localTraceAt F p v (x * y) ∈ padicIntegerLattice p := by
  simp [localTraceDual, LinearMap.mulRight_apply]

theorem mem_productTraceDual (p : Nat.Primes) (x : FieldProduct F p) :
    x ∈ productTraceDual F p ↔ ∀ y : IntegralProduct F p,
      (∑ v, localTraceAt F p v (x v * y v)) ∈ padicIntegerLattice p := by
  simp [productTraceDual, productTrace, LinearMap.mulRight_apply, integralProductInclusion]

theorem productTraceDual_eq_factors (p : Nat.Primes) :
    productTraceDual F p = productTraceDualFactors F p := by
  classical
  ext x
  rw [mem_productTraceDual]
  simp only [productTraceDualFactors, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.restrictScalars_apply, LinearMap.proj_apply]
  simp only [mem_localTraceDual]
  constructor
  · intro h v y
    have hv := h (Pi.single v y)
    have hs : (∑ w : PlacesAbove F p, localTraceAt F p w (x w * ((Pi.single v y : IntegralProduct F p) w))) =
        localTraceAt F p v (x v * y) := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hw
        rw [Pi.single_eq_of_ne hw]
        simp
      · simp
    rw [hs] at hv
    exact hv
  · intro h y
    exact Submodule.sum_mem _ (fun v _ => h v (y v))

 abbrev TraceBasisIndex := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
 def productIntegralFieldBasis (p : Nat.Primes) : Module.Basis (TraceBasisIndex F) ℚ_[p] (FieldProduct F p) :=
  (Algebra.TensorProduct.basis ℚ_[p] (integralBasis F)).map (fieldTensorAlgEquiv F p).toLinearEquiv
 def productCodifferentFieldBasis (p : Nat.Primes) : Module.Basis (TraceBasisIndex F) ℚ_[p] (FieldProduct F p) :=
  (Algebra.TensorProduct.basis ℚ_[p] (integralBasis F).traceDual).map (fieldTensorAlgEquiv F p).toLinearEquiv

private theorem productIntegralFieldBasis_apply (p : Nat.Primes) (i : TraceBasisIndex F) (v : PlacesAbove F p) :
    productIntegralFieldBasis F p i v = algebraMap F (v.val.adicCompletion F) (integralBasis F i) := by
  simp [productIntegralFieldBasis, Algebra.TensorProduct.basis_apply, fieldTensorAlgEquiv, fieldTensorEquiv_tmul]

private theorem productCodifferentFieldBasis_apply (p : Nat.Primes) (i : TraceBasisIndex F) (v : PlacesAbove F p) :
    productCodifferentFieldBasis F p i v = algebraMap F (v.val.adicCompletion F) ((integralBasis F).traceDual i) := by
  simp [productCodifferentFieldBasis, Algebra.TensorProduct.basis_apply, fieldTensorAlgEquiv, fieldTensorEquiv_tmul]

private theorem productTrace_basis_pair (p : Nat.Primes) (i j : TraceBasisIndex F) :
    productTrace F p (productCodifferentFieldBasis F p i * productIntegralFieldBasis F p j) = if j = i then 1 else 0 := by
  classical
  simp only [productCodifferentFieldBasis, productIntegralFieldBasis, Module.Basis.map_apply,
    Algebra.TensorProduct.basis_apply, LinearEquiv.coe_coe]
  change productTrace F p ((fieldTensorEquiv F p) (1 ⊗ₜ[ℚ] ((integralBasis F).traceDual i)) *
    (fieldTensorEquiv F p) (1 ⊗ₜ[ℚ] (integralBasis F j))) = _
  rw [← map_mul]
  rw [← traceBaseChange_eq_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    trace_tensor_tmul, one_mul, Module.Basis.trace_traceDual_mul]
  split <;> simp_all

private theorem productCodifferentFieldBasis_repr (p : Nat.Primes) (x : FieldProduct F p) (i : TraceBasisIndex F) :
    (productCodifferentFieldBasis F p).repr x i = productTrace F p (x * productIntegralFieldBasis F p i) := by
  classical
  conv_rhs => rw [← (productCodifferentFieldBasis F p).sum_repr x]
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, productTrace_basis_pair, smul_eq_mul]
  simp

theorem integerScalarMap_completion_coe (p : Nat.Primes) (v : PlacesAbove F p) (a : ℤ_[p]) :
    (integerScalarMap F p v a : v.val.adicCompletion F) = fieldScalarMap F p v (a : ℚ_[p]) := by
  unfold integerScalarMap fieldScalarMap
  change finitePlaceAdicCompletionMap ℚ F _ v
    (((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p) a :
      (Rat.HeightOneSpectrum.primesEquiv.symm p).adicCompletion ℚ)) =
    finitePlaceAdicCompletionMap ℚ F _ v ((Padic.adicCompletionEquiv (𝓞 ℚ) p) (a : ℚ_[p]))
  congr 1
  exact PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) p a

theorem integralProductInclusion_smul (p : Nat.Primes) (a : ℤ_[p]) (y : IntegralProduct F p) :
    integralProductInclusion F p (a • y) = a • integralProductInclusion F p y := by
  apply funext
  intro v
  change ((a • y v : v.val.adicCompletionIntegers F) : v.val.adicCompletion F) = a • (y v : v.val.adicCompletion F)
  simp only [Algebra.smul_def, Subring.coe_mul]
  change (integerScalarMap F p v a : v.val.adicCompletion F) * _ = fieldScalarMap F p v (a : ℚ_[p]) * _
  rw [integerScalarMap_completion_coe]

private theorem integralProductInclusion_range (p : Nat.Primes) :
    Set.range (integralProductInclusion F p) =
      (Submodule.span ℤ_[p] (Set.range (productIntegralFieldBasis F p)) : Set (FieldProduct F p)) := by
  classical
  let b := Algebra.TensorProduct.basis ℤ_[p] (RingOfIntegers.basis F)
  have hb (i : TraceBasisIndex F) : integralProductInclusion F p (integralTensorEquiv F p (b i)) =
      productIntegralFieldBasis F p i := by
    ext v
    simp [b, Algebra.TensorProduct.basis_apply, integralTensorEquiv, integralTensorMap,
      integralProductInclusion, integralDiagonalAt, productIntegralFieldBasis_apply, integralBasis_apply,
      Pi.ringHom_apply]
    rfl
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (integralTensorEquiv F p).surjective y
    rw [← b.sum_repr z]
    have : integralProductInclusion F p (integralTensorEquiv F p
        (∑ i, (b.repr z i) • b i)) =
        ∑ i, (b.repr z i) • productIntegralFieldBasis F p i := by
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [integralProductInclusion_smul, hb]
    rw [this]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨_, hb i⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy hx' hy' =>
        obtain ⟨a, rfl⟩ := hx'
        obtain ⟨b, rfl⟩ := hy'
        exact ⟨a + b, map_add _ _ _⟩
    | smul a x hx hx' =>
        obtain ⟨y, rfl⟩ := hx'
        exact ⟨a • y, integralProductInclusion_smul F p a y⟩
private theorem productTraceDual_eq_span (p : Nat.Primes) :
    productTraceDual F p = Submodule.span ℤ_[p] (Set.range (productCodifferentFieldBasis F p)) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [← (productCodifferentFieldBasis F p).sum_repr x]
    apply Submodule.sum_mem
    intro i _
    have hi : productTrace F p (x * productIntegralFieldBasis F p i) ∈ padicIntegerLattice p := by
      obtain ⟨y, hy⟩ := (integralProductInclusion_range F p).symm.subset
        (Submodule.subset_span (⟨i, rfl⟩ : productIntegralFieldBasis F p i ∈ Set.range (productIntegralFieldBasis F p)))
      rw [mem_productTraceDual] at hx
      have h := hx y
      have he : productTrace F p (x * integralProductInclusion F p y) =
          ∑ v, localTraceAt F p v (x v * y v) := by
        simp [productTrace, integralProductInclusion]
      rw [← he] at h
      simpa [hy] using h
    obtain ⟨a, ha⟩ := hi
    rw [productCodifferentFieldBasis_repr, ← ha]
    change (algebraMap ℤ_[p] ℚ_[p] a) • _ ∈ _
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change productCodifferentFieldBasis F p i ∈ productTraceDual F p
    apply (mem_productTraceDual F p _).mpr
    intro y
    have hy := (integralProductInclusion_range F p).subset ⟨y, rfl⟩
    have he : productTrace F p (productCodifferentFieldBasis F p i * integralProductInclusion F p y) =
        ∑ v, localTraceAt F p v (productCodifferentFieldBasis F p i v * y v) := by
      simp [productTrace, integralProductInclusion]
    rw [← he]
    generalize integralProductInclusion F p y = z at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        rw [productTrace_basis_pair]
        split
        · exact ⟨1, (algebraMap ℤ_[p] ℚ_[p]).map_one⟩
        · exact Submodule.zero_mem _
    | zero => simp
    | add a b ha hb ha' hb' => simpa [mul_add] using add_mem ha' hb'
    | smul a b hb hb' =>
        simpa [mul_smul_comm] using (padicIntegerLattice p).smul_mem a hb'
theorem localTraceDual_eq_projection (p : Nat.Primes) (v : PlacesAbove F p) :
    localTraceDual F p v = (productTraceDual F p).map
      ((LinearMap.proj (R := ℚ_[p]) v).restrictScalars ℤ_[p]) := by
  classical
  ext x
  constructor
  · intro hx
    apply Submodule.mem_map.mpr
    refine ⟨Pi.single v x, ?_, by simp⟩
    rw [productTraceDual_eq_factors]
    simp only [productTraceDualFactors, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.restrictScalars_apply, LinearMap.proj_apply]
    intro w
    by_cases hw : w = v
    · subst w; simpa using hx
    · rw [Pi.single_eq_of_ne hw]
      exact Submodule.zero_mem _
  · rintro ⟨y, hy, hxy⟩
    rw [productTraceDual_eq_factors] at hy
    change y ∈ productTraceDualFactors F p at hy
    simp only [productTraceDualFactors, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.restrictScalars_apply, LinearMap.proj_apply] at hy
    simpa [← hxy] using hy v

private theorem localTraceDual_eq_basis_span (p : Nat.Primes) (v : PlacesAbove F p) :
    localTraceDual F p v = Submodule.span ℤ_[p]
      (Set.range fun i : TraceBasisIndex F => algebraMap F (v.val.adicCompletion F) ((integralBasis F).traceDual i)) := by
  rw [localTraceDual_eq_projection, productTraceDual_eq_span, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, LinearMap.restrictScalars_apply,
    LinearMap.proj_apply]
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (productCodifferentFieldBasis_apply F p i v).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, productCodifferentFieldBasis_apply F p i v⟩

private theorem globalCodifferentSpan_eq_basis_span (p : Nat.Primes) (v : PlacesAbove F p) :
    globalCodifferentSpan F p v = Submodule.span ℤ_[p]
      (Set.range fun i : TraceBasisIndex F => algebraMap F (v.val.adicCompletion F) ((integralBasis F).traceDual i)) := by
  apply le_antisymm
  · rw [globalCodifferentSpan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span ℤ (Set.range (integralBasis F).traceDual) := by
      rw [← globalTraceDual_eq_span_traceDual]
      exact hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y hx hy hx' hy' => simpa using add_mem hx' hy'
    | smul a x hx hx' =>
        have hs : (a : ℤ_[p]) • (algebraMap F (v.val.adicCompletion F) x) =
            (algebraMap F (v.val.adicCompletion F)) (a • x) := by
          simp only [Algebra.smul_def, map_mul]
          change fieldScalarMap F p v ((a : ℤ_[p]) : ℚ_[p]) * _ =
            (algebraMap F (v.val.adicCompletion F)) (a : F) * _
          simp
        simpa [hs] using Submodule.smul_mem (Submodule.span ℤ_[p] _) (a : ℤ_[p]) hx'
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨_, ?_, rfl⟩
    change (integralBasis F).traceDual i ∈ (globalTraceDual F).coeToSubmodule.restrictScalars ℤ
    rw [globalTraceDual_eq_span_traceDual]
    exact Submodule.subset_span ⟨i, rfl⟩
theorem localTraceDual_eq_globalCodifferentSpan (p : Nat.Primes) (v : PlacesAbove F p) :
    localTraceDual F p v = globalCodifferentSpan F p v := by
  rw [localTraceDual_eq_basis_span, globalCodifferentSpan_eq_basis_span]

theorem traceDual_baseChange (p : Nat.Primes) :
    productTraceDual F p = productTraceDualFactors F p ∧
    ∀ v : PlacesAbove F p, localTraceDual F p v = globalCodifferentSpan F p v := by
  exact ⟨productTraceDual_eq_factors F p, localTraceDual_eq_globalCodifferentSpan F p⟩

private theorem integerScalarMap_coe (p : Nat.Primes) (v : PlacesAbove F p)
    (a : ℤ_[p]) :
    (integerScalarMap F p v a : v.val.adicCompletion F) =
      fieldScalarMap F p v (a : ℚ_[p]) := by
  have h := congrFun (integralTensorMap_field_square F p (a ⊗ₜ[ℤ] (1 : 𝓞 F))) v
  change fieldTensorEquiv F p ((a : ℚ_[p]) ⊗ₜ[ℚ] (1 : F)) v =
    (integerScalarMap F p v a : v.val.adicCompletion F) * 1 at h
  simpa [fieldTensorEquiv_tmul] using h.symm

private theorem localTraceDual_integer_smul (p : Nat.Primes) (v : PlacesAbove F p)
    (a : v.val.adicCompletionIntegers F) (x : v.val.adicCompletion F)
    (hx : x ∈ localTraceDual F p v) :
    a • x ∈ localTraceDual F p v := by
  rw [mem_localTraceDual] at hx ⊢
  intro y
  simpa [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using hx (a * y)

theorem traceDual_localIntegralSpan (p : Nat.Primes) (v : PlacesAbove F p) :
    (localTraceDual F p v : Set (v.val.adicCompletion F)) =
      (globalCodifferentIntegralSpan F p v : Set (v.val.adicCompletion F)) := by
  have hb := (traceDual_baseChange F p).2 v
  let D : Submodule (v.val.adicCompletionIntegers F) (v.val.adicCompletion F) :=
    { carrier := localTraceDual F p v
      zero_mem' := (localTraceDual F p v).zero_mem
      add_mem' := fun hx hy => (localTraceDual F p v).add_mem hx hy
      smul_mem' := fun a x hx => localTraceDual_integer_smul F p v a x hx }
  apply Set.Subset.antisymm
  · intro x hx
    rw [hb] at hx
    refine Submodule.span_induction (p := fun x _ => x ∈ globalCodifferentIntegralSpan F p v)
      (fun x hx => Submodule.subset_span hx) (Submodule.zero_mem _)
      (fun x y _ _ hx hy => Submodule.add_mem _ hx hy) ?_ hx
    intro a x _ hx
    have hsm : a • x = integerScalarMap F p v a • x := by
      simp only [Algebra.smul_def]
      rw [show algebraMap ℤ_[p] (v.val.adicCompletion F) a =
        fieldScalarMap F p v (a : ℚ_[p]) from rfl]
      rw [← integerScalarMap_coe F p v a]
      rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ hx
  · intro x hx
    have hle : globalCodifferentIntegralSpan F p v ≤ D := by
      apply Submodule.span_le.mpr
      intro z hz
      change z ∈ localTraceDual F p v
      rw [hb]
      exact Submodule.subset_span hz
    exact hle hx

end DedekindZetaZeroFree.TraceBaseChange

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceBaseChange.DifferentComparison
section







noncomputable section
open scoped NumberField ValuativeRel nonZeroDivisors
open NumberField IsDedekindDomain LocalFieldTheory WithZero
open ValuationTheory.DiscreteValuationField

namespace DedekindZetaZeroFree.TraceBaseChange

variable (F : Type) [Field F] [NumberField F]

 def placeAboveRaw (v : HeightOneSpectrum (𝓞 F)) : PlacesAbove F (PlaceTraceAdapter.prime F v) :=
 ⟨v, by simp [PlacesAbove, PlaceTraceAdapter.prime, PlaceTraceAdapter.rationalPlace]⟩
theorem fieldScalarMap_eq_padicMap (v : HeightOneSpectrum (𝓞 F)) : fieldScalarMap F (PlaceTraceAdapter.prime F v) (placeAboveRaw F v) = PlaceTraceAdapter.padicMap F v := by
  apply DFunLike.coe_injective
  apply DenseRange.equalizer (Padic.denseRange_ratCast (PlaceTraceAdapter.prime F v))
  · letI : Algebra ℚ ((Rat.HeightOneSpectrum.primesEquiv.symm (PlaceTraceAdapter.prime F v)).adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
    exact (finitePlaceAdicCompletionMap_continuous ℚ F _ _).comp (Padic.adicCompletionEquiv (𝓞 ℚ) (PlaceTraceAdapter.prime F v)).continuous
  · letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
    exact (finitePlaceAdicCompletionMap_continuous ℚ F _ _).comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (PlaceTraceAdapter.rationalPlace F v)).symm.continuous
  · funext x
    change fieldScalarMap F (PlaceTraceAdapter.prime F v) (placeAboveRaw F v) (x : ℚ_[PlaceTraceAdapter.prime F v]) = PlaceTraceAdapter.padicMap F v (x : ℚ_[PlaceTraceAdapter.prime F v])
    simp only [map_ratCast]
    rfl

private theorem base_ring (v : HeightOneSpectrum (𝓞 F)) (x : ℚ_[PlaceTraceAdapter.prime F v]) :
    x ∈ (baseRaw F v).valuation.valuationSubring ↔ ‖x‖ ≤ 1 := by
  change (baseRaw F v).valuation x ≤ 1 ↔ _
  simp only [baseRaw, localCompleteDVF_valuation_eq]
  exact (LocalFieldTheory.Padic.integer_mem_iff_norm_le_one _ x)
private theorem rational_ring (v : HeightOneSpectrum (𝓞 F)) (x : (PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :
    x ∈ (PlaceTraceAdapter.rationalPlace F v).adicCompletionIntegers ℚ ↔
    ‖PlaceTraceAdapter.rationalCompletionEquiv F v x‖ ≤ 1 := by
  have h := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn (PlaceTraceAdapter.rationalPlace F v)
  constructor
  · intro hx
    exact h.mapsTo hx
  · intro hx
    obtain ⟨y, hy, heq⟩ := h.surjOn hx
    have hxy : y = x := (PlaceTraceAdapter.rationalCompletionEquiv F v).injective heq
    exact hxy ▸ hy

private theorem raw_integerRing_eq (v : HeightOneSpectrum (𝓞 F)) :
    ((targetRaw F v).valuation.valuationSubring : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  letI : (baseRaw F v).valuation.HasExtension (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    rw [Subring.mem_comap]
    change algebraMap ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) x ∈ v.adicCompletionIntegers F ↔ _
    have hnorm := finitePlaceAdicCompletionMap_norm_le_one_iff ℚ F
      (PlaceTraceAdapter.rationalPlace F v) ⟨v, rfl⟩
      ((PlaceTraceAdapter.rationalCompletionEquiv F v).symm x)
    have hnorm' : (algebraMap ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) x ∈ v.adicCompletionIntegers F) ↔
        ‖(PlaceTraceAdapter.rationalCompletionEquiv F v).symm x‖ ≤ 1 := by
      exact ⟨fun h => hnorm.mp (norm_le_one_of_mem_adicCompletionIntegers v h),
        fun h => mem_adicCompletionIntegers_of_norm_le_one v (hnorm.mpr h)⟩
    rw [hnorm']
    have hr := rational_ring F v ((PlaceTraceAdapter.rationalCompletionEquiv F v).symm x)
    rw [RingEquiv.apply_symm_apply] at hr
    exact ((⟨fun h => mem_adicCompletionIntegers_of_norm_le_one _ h,
      fun h => norm_le_one_of_mem_adicCompletionIntegers _ h⟩ :
      ‖(PlaceTraceAdapter.rationalCompletionEquiv F v).symm x‖ ≤ 1 ↔
      (PlaceTraceAdapter.rationalCompletionEquiv F v).symm x ∈
        (PlaceTraceAdapter.rationalPlace F v).adicCompletionIntegers ℚ).trans hr).trans
          (base_ring F v x).symm
  have heq := ValuedExtension.valuationSubring_eq_of_finite_separable
    (baseRaw F v) (targetRaw F v) (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
  exact congrArg (fun R : ValuationSubring (v.adicCompletion F) => (R : Set (v.adicCompletion F))) heq

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem raw_mem (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
  x ∈ codifferentRaw F v ↔ x ∈ localTraceDual F (PlaceTraceAdapter.prime F v) (placeAboveRaw F v) := by
  let p := PlaceTraceAdapter.prime F v
  let w := placeAboveRaw F v
  have htrace (z : v.adicCompletion F) : localTraceAt F p w z = Algebra.trace ℚ_[p] (v.adicCompletion F) z := by
    exact @Algebra.trace_eq_of_ringEquiv ℚ_[p] ℚ_[p] (v.adicCompletion F) _ _ _
      (fieldAlgebra F p w) (PlaceTraceAdapter.padicAlgebra F v) (RingEquiv.refl _) (by
        change (PlaceTraceAdapter.padicMap F v).comp (RingHom.id _) = fieldScalarMap F p w
        rw [RingHom.comp_id]
        exact (fieldScalarMap_eq_padicMap F v).symm) z
  unfold codifferentRaw
  rw [RamificationTheory.DiscreteValuationField.ValuedExtension.mem_codifferentSubmodule_iff_trace_mul_integral_of_finite_separable]
  have ha (a : v.adicCompletion F) : a ∈ (1 : Submodule (targetRaw F v).valuationSubring (v.adicCompletion F)) ↔ a ∈ v.adicCompletionIntegers F := by
    rw [Submodule.mem_one]
    change (∃ z : (targetRaw F v).valuationSubring, (z : v.adicCompletion F) = a) ↔ a ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
    rw [← raw_integerRing_eq F v]
    exact ⟨fun ⟨z,hz⟩ => hz ▸ z.property, fun h => ⟨⟨a,h⟩, rfl⟩⟩
  have hb (t : ℚ_[p]) : IsIntegral (baseRaw F v).valuationSubring t ↔ t ∈ padicIntegerLattice p := by
    rw [IsIntegrallyClosed.isIntegral_iff]
    change (∃ z : (baseRaw F v).valuationSubring, (z : ℚ_[p]) = t) ↔ ∃ z : ℤ_[p], (z : ℚ_[p]) = t
    exact ⟨fun ⟨z,hz⟩ => ⟨⟨z, (base_ring F v z).mp z.property⟩,hz⟩,
      fun ⟨z,hz⟩ => ⟨⟨z, (base_ring F v z).mpr z.property⟩,hz⟩⟩
  change (∀ a ∈ (1 : Submodule (targetRaw F v).valuationSubring (v.adicCompletion F)), IsIntegral (baseRaw F v).valuationSubring (Algebra.trace ℚ_[p] (v.adicCompletion F) (x * a))) ↔ x ∈ (⨅ y : v.adicCompletionIntegers F, (padicIntegerLattice p).comap (((localTraceAt F p w).comp (LinearMap.mulRight ℚ_[p] (y : v.adicCompletion F))).restrictScalars ℤ_[p]))
  letI : Algebra ℚ_[p] (v.adicCompletion F) := fieldAlgebra F p w
  letI : Algebra ℤ_[p] (v.adicCompletion F) := fieldIntegerAlgebra F p w
  have hi := @Submodule.mem_iInf ℤ_[p] (v.adicCompletion F) _ _ _ (v.adicCompletionIntegers F)
    (fun y => (padicIntegerLattice p).comap (((localTraceAt F p w).comp (LinearMap.mulRight ℚ_[p] (y : v.adicCompletion F))).restrictScalars ℤ_[p])) x
  exact Iff.trans (by
    simp only [ha, hb]
    constructor
    · intro h y
      change localTraceAt F p w (x * (y : v.adicCompletion F)) ∈ padicIntegerLattice p
      rw [htrace]
      exact h y y.property
    · intro h a ha
      rw [← htrace]
      exact h ⟨a,ha⟩) hi.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem codifferentRaw_eq_span_global_traceDual (v : HeightOneSpectrum (𝓞 F)) :
    codifferentRaw F v =
      Submodule.span (targetRaw F v).valuationSubring
        ((algebraMap F (v.adicCompletion F)) ''
          (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) : Set F)) := by
  let p := PlaceTraceAdapter.prime F v
  let w := placeAboveRaw F v
  have hset : (globalTraceDual F : Set F) = (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) : Set F) :=
    congrArg (fun M : Submodule (𝓞 F) F => (M : Set F)) (FractionalIdeal.coe_dual_one ℤ ℚ F (𝓞 F))
  have hr : (targetRaw F v).valuation.valuationSubring.toSubring = (v.adicCompletionIntegers F).toSubring :=
    SetLike.coe_injective (raw_integerRing_eq F v)
  have hs (s : Set (v.adicCompletion F)) :
      (Submodule.span (targetRaw F v).valuationSubring s : Set (v.adicCompletion F)) =
        (Submodule.span (v.adicCompletionIntegers F) s : Set (v.adicCompletion F)) := by
    change (Submodule.span (targetRaw F v).valuation.valuationSubring.toSubring s : Set (v.adicCompletion F)) = _
    rw [hr]
    rfl
  apply SetLike.coe_injective
  calc
    (codifferentRaw F v : Set (v.adicCompletion F)) = ((localTraceDual F p w : Set (w.val.adicCompletion F)) : Set (v.adicCompletion F)) := Set.ext (raw_mem F v)
    _ = ((globalCodifferentIntegralSpan F p w : Set (w.val.adicCompletion F)) : Set (v.adicCompletion F)) := traceDual_localIntegralSpan F p w
    _ = (Submodule.span (targetRaw F v).valuationSubring (algebraMap F (v.adicCompletion F) '' (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) : Set F)) : Set (v.adicCompletion F)) := by
      change (Submodule.span (v.adicCompletionIntegers F) (algebraMap F (v.adicCompletion F) '' (globalTraceDual F : Set F)) : Set (v.adicCompletion F)) = _
      rw [hset]
      exact (hs _).symm

theorem map_globalDifferent_eq_localDifferent (v : HeightOneSpectrum (𝓞 F)) :
    Ideal.map (integerMap F v) (differentIdeal ℤ (𝓞 F)) = differentRaw F v := by
  let R := (targetRaw F v).valuationSubring
  let L := v.adicCompletion F
  letI : Algebra (𝓞 F) R := (integerMap F v).toAlgebra
  letI : IsScalarTower (𝓞 F) R L := IsScalarTower.of_algebraMap_eq (fun x => by exact (integerMap_coe F v x).symm)
  letI : IsIntegralClosure R (baseRaw F v).valuationSubring L :=
    chosenLocalExtensionCompleteDVF_isIntegralClosure _ _
  letI : Module.IsTorsionFree (baseRaw F v).valuationSubring R :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleIsTorsionFree_target_valuationSubring_of_finite_separable (baseRaw F v) (targetRaw F v)
  have hinj : Function.Injective (integerMap F v) := by
    intro x y h
    apply RingOfIntegers.ext
    apply (algebraMap F L).injective
    exact (integerMap_coe F v x).symm.trans ((congrArg (fun z : R => (z : L)) h).trans (integerMap_coe F v y))
  let hf := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (integerMap F v) hinj
  let E := FractionalIdeal.extendedHom' (K := F) L hf
  have fieldmap : IsLocalization.map (S := F) L (integerMap F v) hf = algebraMap F L := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 F))
    apply RingHom.ext
    intro x
    change IsLocalization.map L (integerMap F v) hf (algebraMap (𝓞 F) F x) = algebraMap F L (x : F)
    rw [IsLocalization.map_eq]
    exact integerMap_coe F v x
  have he (I : FractionalIdeal (𝓞 F)⁰ F) :
      (E I : Submodule R L) = Submodule.span R (algebraMap F L '' (I : Set F)) := by
    change (FractionalIdeal.extended L hf I : Submodule R L) = _
    rw [FractionalIdeal.coe_extended_eq_span, fieldmap]
  apply FractionalIdeal.coeIdeal_injective (K := L)
  change (Ideal.map (integerMap F v) (differentIdeal ℤ (𝓞 F)) : FractionalIdeal R⁰ L) = (differentRaw F v : FractionalIdeal R⁰ L)
  rw [← FractionalIdeal.extended_coeIdeal_eq_map (K := F) L hf]
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)]
  change E ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) = _
  rw [map_inv₀]
  unfold differentRaw
  rw [RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable_eq_differentIdeal]
  rw [coeIdeal_differentIdeal (baseRaw F v).valuationSubring ℚ_[PlaceTraceAdapter.prime F v] L R]
  congr 1
  apply FractionalIdeal.coeToSubmodule_injective
  change (E (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : Submodule R L) = (FractionalIdeal.dual (baseRaw F v).valuationSubring ℚ_[PlaceTraceAdapter.prime F v] (1 : FractionalIdeal R⁰ L) : Submodule R L)
  rw [he, FractionalIdeal.coe_dual_one]
  have hset : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Set F) = (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) : Set F) := congrArg (fun M : Submodule (𝓞 F) F => (M : Set F)) (FractionalIdeal.coe_dual_one ℤ ℚ F (𝓞 F))
  rw [hset]
  exact (codifferentRaw_eq_span_global_traceDual F v).symm

end DedekindZetaZeroFree.TraceBaseChange

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PositiveChineseRemainder
section






namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

theorem exists_positive_mem_congruent_one
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (B : Ideal (𝓞 F)) (hB : B ≠ ⊥) (hBm : B ⊔ m = ⊤) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ b ∈ B ∧ b - 1 ∈ m ∧
      ∀ φ : F →+* ℝ, 0 < φ (b : F) := by
  classical

  have h1 : (1 : 𝓞 F) ∈ B ⊔ m := by rw [hBm]; exact Submodule.mem_top
  obtain ⟨b0, hb0B, y, hym, hsum⟩ := Submodule.mem_sup.mp h1
  have hb0sub : b0 - 1 ∈ m := by
    have h : b0 - 1 = -y := by rw [← hsum]; ring
    rw [h]; exact m.neg_mem hym

  have hBm_ne : B * m ≠ ⊥ := by
    intro h
    rcases (Ideal.mul_eq_bot.mp h) with h | h
    · exact hB h
    · exact hm h
  set d : ℕ := (B * m).absNorm with hd
  have hd_ne : d ≠ 0 := by
    rw [hd, ne_eq, Ideal.absNorm_eq_zero_iff]; exact hBm_ne
  have hd_pos : 0 < d := Nat.pos_iff_ne_zero.mpr hd_ne
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ne_ring : (d : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  have hd_mem_mul : (d : 𝓞 F) ∈ B * m := by
    rw [hd]; exact Ideal.absNorm_mem _
  have hd_mem_B : (d : 𝓞 F) ∈ B := Ideal.mul_le_left hd_mem_mul
  have hd_mem_m : (d : 𝓞 F) ∈ m := Ideal.mul_le_right hd_mem_mul

  have hcoe_add : ∀ x y : 𝓞 F, ((x + y : 𝓞 F) : F) = (x : F) + (y : F) :=
    fun x y => map_add (algebraMap (𝓞 F) F) x y
  have hcoe_mul : ∀ x y : 𝓞 F, ((x * y : 𝓞 F) : F) = (x : F) * (y : F) :=
    fun x y => map_mul (algebraMap (𝓞 F) F) x y
  have hcoe_nat : ∀ n : ℕ, ((n : 𝓞 F) : F) = (n : F) :=
    fun n => map_natCast (algebraMap (𝓞 F) F) n

  set C : ℝ := ∑ φ : F →+* ℝ, |φ (b0 : F)| with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (d : ℝ))
  have hN' : C < (N : ℝ) * (d : ℝ) := by
    have := (div_lt_iff₀ hdR).mp hN
    simpa [mul_comm] using this
  set b1 : 𝓞 F := b0 + (N : 𝓞 F) * (d : 𝓞 F) with hb1
  have hb1val : ∀ φ : F →+* ℝ, φ (b1 : F) = φ (b0 : F) + (N : ℝ) * (d : ℝ) := by
    intro φ
    have h1' : (b1 : F) = (b0 : F) + (N : F) * (d : F) := by
      rw [hb1, hcoe_add, hcoe_mul, hcoe_nat, hcoe_nat]
    rw [h1', map_add, map_mul, map_natCast, map_natCast]
  have hb1_pos : ∀ φ : F →+* ℝ, 0 < φ (b1 : F) := by
    intro φ
    have hle : |φ (b0 : F)| ≤ C := by
      rw [hC]
      exact Finset.single_le_sum (f := fun ψ => |ψ (b0 : F)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ φ)
    rw [hb1val φ]
    nlinarith [neg_le_abs (φ (b0 : F)), hle, hN']
  have hb1B : b1 ∈ B := by
    rw [hb1]
    exact B.add_mem hb0B (B.mul_mem_left _ hd_mem_B)
  have hb1sub : b1 - 1 ∈ m := by
    have h : b1 - 1 = (b0 - 1) + (N : 𝓞 F) * (d : 𝓞 F) := by rw [hb1]; ring
    rw [h]
    exact m.add_mem hb0sub (m.mul_mem_left _ hd_mem_m)
  by_cases hb1z : b1 = 0
  ·
    refine ⟨b1 + (d : 𝓞 F), ?_, ?_, ?_, ?_⟩
    · rw [hb1z, zero_add]; exact hd_ne_ring
    · rw [hb1z, zero_add]; exact hd_mem_B
    · have h : b1 + (d : 𝓞 F) - 1 = (b1 - 1) + (d : 𝓞 F) := by ring
      rw [h]; exact m.add_mem hb1sub hd_mem_m
    · intro φ
      have h2 : ((b1 + (d : 𝓞 F) : 𝓞 F) : F) = (b1 : F) + (d : F) := by
        rw [hcoe_add, hcoe_nat]
      have hz : φ (b1 : F) = 0 := by
        rw [hb1z, show ((0 : 𝓞 F) : F) = (0 : F) from map_zero (algebraMap (𝓞 F) F),
          map_zero]
      rw [h2, map_add, hz, zero_add]
      simpa only [hcoe_nat d, map_natCast] using hdR
  · exact ⟨b1, hb1z, hb1B, hb1sub, hb1_pos⟩

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.TotallyPositiveResidueRepresentatives
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem exists_totallyPositive_residue (F : Type) [Field F] [NumberField F]
    (r : Ideal (𝓞 F)) (hr : r ≠ ⊥) (a : 𝓞 F) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ b - a ∈ r ∧
      (∀ φ : F →+* ℝ, 0 < φ (b : F)) := by
  classical

  set d : ℕ := r.absNorm with hd
  have hd_ne : d ≠ 0 := by rw [hd, ne_eq, Ideal.absNorm_eq_zero_iff]; exact hr
  have hd_pos : 0 < d := Nat.pos_iff_ne_zero.mpr hd_ne
  have hd_mem : (d : 𝓞 F) ∈ r := by rw [hd]; exact Ideal.absNorm_mem r
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd_pos
  have hd_ne_ring : (d : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne

  have hcoe_add : ∀ x y : 𝓞 F, ((x + y : 𝓞 F) : F) = (x:F) + (y:F) :=
    fun x y => map_add (algebraMap (𝓞 F) F) x y
  have hcoe_mul : ∀ x y : 𝓞 F, ((x * y : 𝓞 F) : F) = (x:F) * (y:F) :=
    fun x y => map_mul (algebraMap (𝓞 F) F) x y
  have hcoe_nat : ∀ n : ℕ, ((n : 𝓞 F) : F) = (n:F) :=
    fun n => map_natCast (algebraMap (𝓞 F) F) n

  set C : ℝ := ∑ φ : F →+* ℝ, |φ (a : F)| with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (d:ℝ))
  have hN' : C < (N:ℝ) * (d:ℝ) := by
    have := (div_lt_iff₀ hdR).mp hN
    simpa [mul_comm] using this
  set b1 : 𝓞 F := a + (N : 𝓞 F) * (d : 𝓞 F) with hb1
  have hb1val : ∀ φ : F →+* ℝ, φ (b1 : F) = φ (a : F) + (N:ℝ) * (d:ℝ) := by
    intro φ
    have h1 : (b1 : F) = (a : F) + (N : F) * (d : F) := by
      rw [hb1, hcoe_add, hcoe_mul, hcoe_nat, hcoe_nat]
    rw [h1, map_add, map_mul, map_natCast, map_natCast]
  have hb1_pos : ∀ φ : F →+* ℝ, 0 < φ (b1 : F) := by
    intro φ
    have hle : |φ (a:F)| ≤ C := by
      rw [hC]
      exact Finset.single_le_sum (f := fun ψ => |ψ (a:F)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ φ)
    rw [hb1val φ]
    nlinarith [neg_le_abs (φ (a:F)), hle, hN']
  by_cases hb1z : b1 = 0
  ·
    refine ⟨b1 + (d : 𝓞 F), ?_, ?_, ?_⟩
    · rw [hb1z, zero_add]; exact hd_ne_ring
    · have hsub : b1 + (d : 𝓞 F) - a = (b1 - a) + (d : 𝓞 F) := by ring
      rw [hsub]
      refine r.add_mem ?_ hd_mem
      have : b1 - a = (N : 𝓞 F) * (d : 𝓞 F) := by rw [hb1]; ring
      rw [this]
      exact Ideal.mul_mem_left r _ hd_mem
    · intro φ
      have h2 : ((b1 + (d : 𝓞 F) : 𝓞 F) : F) = (b1 : F) + (d : F) := by
        rw [hcoe_add, hcoe_nat]
      have hz : φ (b1 : F) = 0 := by
        rw [hb1z, show ((0:𝓞 F) : F) = (0:F) from map_zero (algebraMap (𝓞 F) F),
          map_zero]
      rw [h2, map_add, hz, zero_add]
      simpa only [hcoe_nat d, map_natCast] using hdR
  · refine ⟨b1, hb1z, ?_, hb1_pos⟩
    have : b1 - a = (N : 𝓞 F) * (d : 𝓞 F) := by rw [hb1]; ring
    rw [this]
    exact Ideal.mul_mem_left r _ hd_mem

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.TotallyPositiveCoprimeRepresentatives
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

private lemma mem_factors_toFinset_iff {F : Type} [Field F] [NumberField F]
    {I P : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hP : Prime P) :
    P ∈ (UniqueFactorizationMonoid.factors I).toFinset ↔ I ≤ P := by
  rw [Multiset.mem_toFinset, UniqueFactorizationMonoid.factors_eq_normalizedFactors,
    Ideal.mem_normalizedFactors_iff hI]
  exact ⟨fun h => h.2, fun h => ⟨Ideal.isPrime_of_prime hP, h⟩⟩

private theorem exists_coprime_residue (F : Type) [Field F] [NumberField F]
    (m q : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hq : q ≠ ⊥) (a : 𝓞 F)
    (ha : Ideal.span {a} ⊔ m = ⊤) :
    ∃ b0 : 𝓞 F, b0 - a ∈ m ∧ Ideal.span {b0} ⊔ (m * q) = ⊤ := by
  classical
  set fm : Multiset (Ideal (𝓞 F)) := UniqueFactorizationMonoid.factors m with hfm
  set fq : Multiset (Ideal (𝓞 F)) := UniqueFactorizationMonoid.factors q with hfq
  set s : Finset (Ideal (𝓞 F)) := fm.toFinset ∪ fq.toFinset with hs
  let e : Ideal (𝓞 F) → ℕ := fun P => if P ∈ fm.toFinset then fm.count P else fq.count P
  let x : Ideal (𝓞 F) → 𝓞 F := fun P => if P ∈ fm.toFinset then a else 1
  have hprime : ∀ P ∈ s, Prime P := by
    intro P hP
    rw [hs] at hP
    rcases Finset.mem_union.mp hP with h | h
    · exact UniqueFactorizationMonoid.prime_of_factor P (Multiset.mem_toFinset.mp h)
    · exact UniqueFactorizationMonoid.prime_of_factor P (Multiset.mem_toFinset.mp h)
  obtain ⟨b0, hb0⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (R := 𝓞 F) (s := s) (fun P => P) e hprime (fun i _ j _ hij => hij) (fun P => x P)
  have hm_eq : (∏ P ∈ fm.toFinset, P ^ fm.count P) = m := by
    have h := UniqueFactorizationMonoid.factors_pow_count_prod (x := m) hm
    simp only [← hfm] at h
    exact associated_iff_eq.mp h
  have hb0' : ∀ i ∈ s, b0 - (if i ∈ fm.toFinset then a else 1) ∈
      i ^ (if i ∈ fm.toFinset then fm.count i else fq.count i) := by
    intro i hi
    simpa only [x, e] using hb0 i hi
  have key : ∀ P ∈ fm.toFinset, b0 - a ∈ P ^ fm.count P := by
    intro P hP
    have h := hb0' P (by rw [hs]; exact Finset.mem_union_left _ hP)
    rw [show (if P ∈ fm.toFinset then a else (1 : 𝓞 F)) = a from if_pos hP,
      show (if P ∈ fm.toFinset then fm.count P else fq.count P) = fm.count P from
        if_pos hP] at h
    exact h
  have hpair : (↑fm.toFinset : Set (Ideal (𝓞 F))).Pairwise
      (Function.onFun IsCoprime fun P => P ^ fm.count P) := by
    intro P hP Q hQ hPQ
    have hPP : Prime P := UniqueFactorizationMonoid.prime_of_factor P
      (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hP))
    have hQQ : Prime Q := UniqueFactorizationMonoid.prime_of_factor Q
      (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hQ))
    have hsup : P ⊔ Q = ⊤ := Ideal.IsMaximal.coprime_of_ne
      (Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hPP) hPP.ne_zero)
      (Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hQQ) hQQ.ne_zero) hPQ
    exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hsup)
  have h1 : b0 - a ∈ m := by
    rw [← hm_eq]
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair]
    simp only [Submodule.mem_iInf]
    exact fun P hP => key P hP
  have hspan_m : Ideal.span {b0} ⊔ m = ⊤ := by
    have hlt : Ideal.span {b0} ≤ Ideal.span {a} ⊔ m := by
      rw [Ideal.span_singleton_le_iff_mem]
      have : b0 = a + (b0 - a) := by ring
      rw [this]
      exact Submodule.add_mem_sup (Ideal.subset_span (Set.mem_singleton a)) h1
    have hgt : Ideal.span {a} ≤ Ideal.span {b0} ⊔ m := by
      rw [Ideal.span_singleton_le_iff_mem]
      have : a = b0 - (b0 - a) := by ring
      rw [this]
      exact Submodule.sub_mem_sup (Ideal.subset_span (Set.mem_singleton b0)) h1
    have heq : Ideal.span {b0} ⊔ m = Ideal.span {a} ⊔ m :=
      le_antisymm (sup_le hlt le_sup_right) (sup_le hgt le_sup_right)
    rw [heq, ha]
  refine ⟨b0, h1, ?_⟩
  by_contra hne
  obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal _ hne
  have hb0M : b0 ∈ M := hMle (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton b0)))
  have hmqM : m * q ≤ M := le_trans le_sup_right hMle
  have hMbot : M ≠ ⊥ := by
    intro h
    exact mul_ne_zero hm hq (le_bot_iff.mp (h ▸ hmqM))
  have hMprime : Prime M := (Ideal.prime_iff_isPrime hMbot).mpr hMmax.isPrime
  have hMdvd : M ∣ m * q := Ideal.dvd_iff_le.mpr hmqM
  rcases (hMprime.dvd_mul).mp hMdvd with hMm | hMq
  · refine hMmax.ne_top (top_le_iff.mp ?_)
    rw [← hspan_m]
    exact sup_le ((Ideal.span_singleton_le_iff_mem M).mpr hb0M) (Ideal.dvd_iff_le.mp hMm)
  · by_cases hMem : M ∈ fm.toFinset
    · have hMm' : m ≤ M := (mem_factors_toFinset_iff hm hMprime).mp hMem
      exact hMmax.ne_top (top_le_iff.mp (by
        rw [← hspan_m]
        exact sup_le ((Ideal.span_singleton_le_iff_mem M).mpr hb0M) hMm'))
    · have hMfq : M ∈ fq.toFinset := by
        rw [hfq]
        exact (mem_factors_toFinset_iff hq hMprime).mpr (Ideal.dvd_iff_le.mp hMq)
      have h := hb0' M (by rw [hs]; exact Finset.mem_union_right _ hMfq)
      rw [show (if M ∈ fm.toFinset then a else (1 : 𝓞 F)) = 1 from if_neg hMem,
        show (if M ∈ fm.toFinset then fm.count M else fq.count M) = fq.count M from
          if_neg hMem] at h
      have hcount : 1 ≤ fq.count M := by
        rw [hfq]
        exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hfq ▸ hMfq))
      have hle : M ^ fq.count M ≤ M := by
        simpa using Ideal.pow_le_pow_right (I := M) hcount
      have h1M : (1 : 𝓞 F) ∈ M := by
        have : b0 - (b0 - (1 : 𝓞 F)) ∈ M := Ideal.sub_mem M hb0M (hle h)
        simpa using this
      exact hMmax.ne_top (Ideal.eq_top_iff_one M |>.mpr h1M)

theorem exists_totallyPositive_coprime_residue (F : Type) [Field F] [NumberField F]
    (m q : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hq : q ≠ ⊥) (a : 𝓞 F)
    (ha : Ideal.span {a} ⊔ m = ⊤) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ b - a ∈ m ∧ Ideal.span {b} ⊔ (m * q) = ⊤ ∧
      (∀ φ : F →+* ℝ, 0 < φ (b : F)) := by
  classical
  obtain ⟨b0, hb0a, hb0cop⟩ := exists_coprime_residue F m q hm hq a ha
  obtain ⟨b, hbne, hbshift, hbpos⟩ :=
    exists_totallyPositive_residue F (m * q) (mul_ne_zero hm hq) b0
  refine ⟨b, hbne, ?_, ?_, hbpos⟩
  · have : b - a = (b - b0) + (b0 - a) := by ring
    rw [this]
    exact Ideal.add_mem m (Ideal.mul_le_left hbshift) hb0a
  · have hlt : Ideal.span {b} ≤ Ideal.span {b0} ⊔ (m * q) := by
      rw [Ideal.span_singleton_le_iff_mem]
      have : b = b0 + (b - b0) := by ring
      rw [this]
      exact Submodule.add_mem_sup (Ideal.subset_span (Set.mem_singleton b0)) hbshift
    have hgt : Ideal.span {b0} ≤ Ideal.span {b} ⊔ (m * q) := by
      rw [Ideal.span_singleton_le_iff_mem]
      have : b0 = b - (b - b0) := by ring
      rw [this]
      exact Submodule.sub_mem_sup (Ideal.subset_span (Set.mem_singleton b)) hbshift
    have heq : Ideal.span {b} ⊔ (m * q) = Ideal.span {b0} ⊔ (m * q) :=
      le_antisymm (sup_le hlt le_sup_right) (sup_le hgt le_sup_right)
    rw [heq, hb0cop]

end DedekindZetaZeroFree.LargeSieve

end
