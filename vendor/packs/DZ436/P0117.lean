-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0093
public import DZ436.P0110
public import DZ436.P0075
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import DZ436.P0080
public import DZ436.P0062

@[expose] public section

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.SUnitPowerQuotient
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Power quotients of S-unit groups

The finite `n`-th-power quotient of an `S`-unit group, its cardinality, and explicit `ZMod n` coordinates.
-/

open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

/-- The total place-set cardinal `s = #S`, with all infinite places included. -/
def totalPlaceCard
    (S : Finset (HeightOneSpectrum (𝓞 K))) : ℕ :=
  Fintype.card (InfinitePlace K) + S.card

/-- The number of places in the `S`-unit theorem is one more than the
free rank of the `S`-unit group.  The extra coordinate is the
roots-of-unity coordinate. -/
theorem totalPlaceCard_eq_sUnitLogRank_add_one
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    totalPlaceCard (K := K) S =
      SUnitGroup.logRank (K := K) S + 1 := by
  unfold totalPlaceCard SUnitGroup.logRank
  have hinfinite :
      0 < Fintype.card (InfinitePlace K) :=
    Fintype.card_pos
  omega

/-- One roots-of-unity coordinate together with `r` free coordinates
is the product of `r + 1` copies of `ZMod n`, in multiplicative
notation. -/
noncomputable def multiplicativeZModProductEquivPiSucc
    (n r : ℕ) :
    Multiplicative (ZMod n) ×
        Multiplicative (Fin r → ZMod n) ≃*
      (Fin (r + 1) → Multiplicative (ZMod n)) where
  toFun x i :=
    Fin.cases x.1
      (fun j => Multiplicative.ofAdd (x.2.toAdd j)) i
  invFun f :=
    (f 0,
      Multiplicative.ofAdd
        (fun j => (f j.succ).toAdd))
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · rfl
    · apply Multiplicative.toAdd.injective
      funext j
      rfl
  right_inv := by
    intro f
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  map_mul' := by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

/-- Coordinatewise reduction of a finite free `ℤ`-module modulo `n`. -/
def finsuppModHom (d n : ℕ) :
    (Fin d →₀ ℤ) →+ (Fin d → ZMod n) where
  toFun x i := x i
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp

/-- Every vector over `ZMod n` has an integral lift. -/
theorem finsuppModHom_surjective (d n : ℕ) :
    Function.Surjective (finsuppModHom d n) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  let x' : Fin d →₀ ℤ :=
    (Finsupp.equivFunOnFinite).symm x
  refine ⟨x', ?_⟩
  ext i
  exact hx i

/-- The kernel of coordinatewise reduction is exactly the subgroup of
`n`-fold multiples. -/
theorem finsuppModHom_ker (d n : ℕ) :
    (finsuppModHom d n).ker =
      LocalFieldTheory.nsmulAddSubgroup (Fin d →₀ ℤ) n := by
  ext x
  constructor
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff]
    let y : Fin d → ℤ := fun i => (x i) / n
    let y' : Fin d →₀ ℤ :=
      (Finsupp.equivFunOnFinite).symm y
    refine ⟨y', ?_⟩
    ext i
    have hdiv : (n : ℤ) ∣ x i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrFun hx i
    change (n : ℤ) * (x i / n) = x i
    rw [mul_comm]
    exact Int.ediv_mul_cancel hdiv
  · intro hx
    rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [AddMonoidHom.mem_ker]
    ext i
    simp [finsuppModHom]

/-- The finite-free quotient `(ℤ^d) / n(ℤ^d)` is `(ZMod n)^d`. -/
noncomputable def finsuppNsmulQuotientEquivPiZMod
    (d n : ℕ) :
    (Fin d →₀ ℤ) ⧸
        LocalFieldTheory.nsmulAddSubgroup (Fin d →₀ ℤ) n ≃+
      (Fin d → ZMod n) := by
  rw [← finsuppModHom_ker d n]
  exact QuotientAddGroup.quotientKerEquivOfSurjective
    (finsuppModHom d n)
    (finsuppModHom_surjective d n)

/-- In multiplicative notation, the free integral quotient by `n`-th
powers is a product of copies of `ZMod n`. -/
noncomputable def multiplicativeFinsuppNthPowerQuotientEquivPiZMod
    (d n : ℕ) :
    Multiplicative (Fin d →₀ ℤ) ⧸
        (powMonoidHom n :
          Multiplicative (Fin d →₀ ℤ) →*
            Multiplicative (Fin d →₀ ℤ)).range ≃*
      Multiplicative (Fin d → ZMod n) := by
  rw [
    LocalFieldTheory.powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  exact (finsuppNsmulQuotientEquivPiZMod d n).toMultiplicative

/-- The quotient of a finite free integral module by a positive multiple
is finite. -/
noncomputable instance finite_finsupp_nsmulQuotient
    (d : ℕ) (n : ℕ+) :
    Finite
      ((Fin d →₀ ℤ) ⧸
        LocalFieldTheory.nsmulAddSubgroup
          (Fin d →₀ ℤ) (n : ℕ)) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  exact Finite.of_equiv
    (Fin d → ZMod (n : ℕ))
    (finsuppNsmulQuotientEquivPiZMod d n).symm

/-- The cardinality of `(ℤ^d) / n(ℤ^d)` is `n ^ d`. -/
theorem card_finsupp_nsmulQuotient
    (d : ℕ) (n : ℕ+) :
    Nat.card
        ((Fin d →₀ ℤ) ⧸
          LocalFieldTheory.nsmulAddSubgroup
            (Fin d →₀ ℤ) (n : ℕ)) =
      (n : ℕ) ^ d := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  rw [Nat.card_congr
    (finsuppNsmulQuotientEquivPiZMod d n).toEquiv,
    Nat.card_pi]
  simp

omit [NumberField K] in
/-- A primitive `n`-th root in `K` embeds a cyclic subgroup of order `n`
into the roots of unity of the integer ring. -/
theorem n_dvd_numberField_torsionOrder
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (n : ℕ) ∣ NumberField.Units.torsionOrder K := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := hmu
  have hζprim : IsPrimitiveRoot ζ (n : ℕ) :=
    (mem_primitiveRoots n.pos).mp hζ
  let ζO : 𝓞 K := hζprim.toInteger
  have hζOprim : IsPrimitiveRoot ζO (n : ℕ) :=
    hζprim.toInteger_isPrimitiveRoot
  let hu : IsUnit ζO := hζOprim.isUnit n.ne_zero
  let u : (𝓞 K)ˣ := hu.unit
  have huval : (u : 𝓞 K) = ζO :=
    hu.unit_spec
  have huprim : IsPrimitiveRoot u (n : ℕ) := by
    rw [← IsPrimitiveRoot.coe_units_iff, huval]
    exact hζOprim
  have hutorsion : u ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion,
      CommGroup.mem_torsion,
      isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, n.pos, huprim.pow_eq_one⟩
  let ut : NumberField.Units.torsion K :=
    ⟨u, hutorsion⟩
  have hutprim : IsPrimitiveRoot ut (n : ℕ) := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
    exact huprim
  rw [NumberField.Units.torsionOrder,
    hutprim.eq_orderOf]
  exact orderOf_dvd_natCard ut

include numberFieldK in
/-- If `K` contains a primitive `n`-th root, the quotient of its roots of
unity by `n`-th powers has cardinality `n`. -/
theorem card_numberField_torsion_nthPowerQuotient
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (NumberField.Units.torsion K ⧸
          (powMonoidHom (n : ℕ) :
            NumberField.Units.torsion K →*
              NumberField.Units.torsion K).range) =
      (n : ℕ) := by
  let T := NumberField.Units.torsion K
  let P :=
    (powMonoidHom (n : ℕ) : T →* T).range
  have hcardP :
      Nat.card P =
        Nat.card T / (Nat.card T).gcd (n : ℕ) := by
    exact IsCyclic.card_powMonoidHom_range T (n : ℕ)
  have hgcd_dvd : (Nat.card T).gcd (n : ℕ) ∣ Nat.card T :=
    Nat.gcd_dvd_left _ _
  have hcard_factor :
      (Nat.card T).gcd (n : ℕ) *
          (Nat.card T / (Nat.card T).gcd (n : ℕ)) =
        Nat.card T :=
    Nat.mul_div_cancel' hgcd_dvd
  have hquotient :
      Nat.card (T ⧸ P) *
          (Nat.card T / (Nat.card T).gcd (n : ℕ)) =
        Nat.card T := by
    rw [← hcardP]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup P).symm
  have hfactor_pos :
      0 < Nat.card T / (Nat.card T).gcd (n : ℕ) := by
    rw [Nat.div_pos_iff]
    have hTpos : 0 < Nat.card T := Nat.card_pos
    exact ⟨Nat.gcd_pos_of_pos_left _ hTpos,
      Nat.gcd_le_left (m := Nat.card T) (n : ℕ) hTpos⟩
  have hcard :
      Nat.card (T ⧸ P) =
        (Nat.card T).gcd (n : ℕ) := by
    exact Nat.eq_of_mul_eq_mul_right hfactor_pos
      (hquotient.trans hcard_factor.symm)
  change Nat.card (T ⧸ P) = (n : ℕ)
  rw [hcard, Nat.gcd_eq_right]
  simpa [T, NumberField.Units.torsionOrder] using
    n_dvd_numberField_torsionOrder (K := K) n hmu

/-- The roots-of-unity contribution to the `S`-unit quotient is one
copy of `ZMod n`. -/
noncomputable def numberFieldTorsionNthPowerQuotientEquivZMod
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    NumberField.Units.torsion K ⧸
        (powMonoidHom (n : ℕ) :
          NumberField.Units.torsion K →*
            NumberField.Units.torsion K).range ≃*
      Multiplicative (ZMod (n : ℕ)) := by
  letI : IsCyclic
      (NumberField.Units.torsion K ⧸
        (powMonoidHom (n : ℕ) :
          NumberField.Units.torsion K →*
            NumberField.Units.torsion K).range) :=
    isCyclic_of_surjective
      (QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          NumberField.Units.torsion K →*
            NumberField.Units.torsion K).range)
      (QuotientGroup.mk'_surjective _)
  apply mulEquivOfCyclicCardEq
  rw [card_numberField_torsion_nthPowerQuotient
    (K := K) n hmu]
  simp

/-- The `n`-th-power quotient of an `S`-unit group is finite. -/
noncomputable instance finite_sUnit_nthPowerQuotient
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ+) :
    Finite
      (SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range) := by
  apply LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv
    (SUnitGroup (K := K) S)
    (NumberField.Units.torsion K ×
      Multiplicative
        (Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ))
    (n : ℕ)
    (SUnitGroup.decomposition (K := K) S)

/-- The `S`-unit theorem in the form used in the finite S-unit preparation argument:

`#(Kˢ / Kˢⁿ) = n ^ (#InfinitePlace K + #S)`.
-/
theorem card_sUnit_nthPowerQuotient
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (SUnitGroup (K := K) S ⧸
          (powMonoidHom (n : ℕ) :
            SUnitGroup (K := K) S →*
              SUnitGroup (K := K) S).range) =
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  let F :=
    Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hfree :
      Nat.card
          (Multiplicative F ⧸
            (powMonoidHom (n : ℕ) :
              Multiplicative F →* Multiplicative F).range) =
        (n : ℕ) ^ SUnitGroup.logRank (K := K) S := by
    have htransport :=
      LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
        F (n : ℕ)
    rw [htransport]
    exact card_finsupp_nsmulQuotient
      (SUnitGroup.logRank (K := K) S) n
  have hplace :
      totalPlaceCard (K := K) S =
        SUnitGroup.logRank (K := K) S + 1 := by
    unfold totalPlaceCard SUnitGroup.logRank
    have hinfinite :
        0 < Fintype.card (InfinitePlace K) :=
      Fintype.card_pos
    omega
  calc
    Nat.card
        (SUnitGroup (K := K) S ⧸
          (powMonoidHom (n : ℕ) :
            SUnitGroup (K := K) S →*
              SUnitGroup (K := K) S).range) =
        Nat.card
          ((NumberField.Units.torsion K × Multiplicative F) ⧸
            (powMonoidHom (n : ℕ) :
              NumberField.Units.torsion K × Multiplicative F →*
                NumberField.Units.torsion K ×
                  Multiplicative F).range) := by
      exact Nat.card_congr
        (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
          (SUnitGroup (K := K) S)
          (NumberField.Units.torsion K × Multiplicative F)
          (n : ℕ)
          (SUnitGroup.decomposition (K := K) S)).toEquiv
    _ =
        Nat.card
          ((NumberField.Units.torsion K ⧸
              (powMonoidHom (n : ℕ) :
                NumberField.Units.torsion K →*
                  NumberField.Units.torsion K).range) ×
            (Multiplicative F ⧸
              (powMonoidHom (n : ℕ) :
                Multiplicative F →* Multiplicative F).range)) := by
      exact Nat.card_congr
        (LocalFieldTheory.nthPowerProductQuotientEquiv
          (NumberField.Units.torsion K) (Multiplicative F)
          (n : ℕ)).toEquiv
    _ =
        (n : ℕ) *
          (n : ℕ) ^ SUnitGroup.logRank (K := K) S := by
      rw [Nat.card_prod,
        card_numberField_torsion_nthPowerQuotient (K := K) n hmu,
        hfree]
    _ = (n : ℕ) ^ totalPlaceCard (K := K) S := by
      rw [hplace, pow_succ']

/-- The full `S`-unit quotient has one torsion coordinate and one
coordinate for every logarithmic free generator. -/
noncomputable def sUnitNthPowerQuotientCoordinates
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range ≃*
      Multiplicative (ZMod (n : ℕ)) ×
        Multiplicative
          (Fin (SUnitGroup.logRank (K := K) S) →
            ZMod (n : ℕ)) :=
  (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
      (SUnitGroup (K := K) S)
      (NumberField.Units.torsion K ×
        Multiplicative
          (Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ))
      (n : ℕ)
      (SUnitGroup.decomposition (K := K) S)).trans <|
    (LocalFieldTheory.nthPowerProductQuotientEquiv
      (NumberField.Units.torsion K)
      (Multiplicative
        (Fin (SUnitGroup.logRank (K := K) S) →₀ ℤ))
      (n : ℕ)).trans <|
      MulEquiv.prodCongr
        (numberFieldTorsionNthPowerQuotientEquivZMod
          (K := K) n hmu)
        (multiplicativeFinsuppNthPowerQuotientEquivPiZMod
          (SUnitGroup.logRank (K := K) S) (n : ℕ))

/-- If a positive power of a global unit is an `S`-unit, then the unit
itself is an `S`-unit.  This is the valuation-theoretic saturation needed
to compare the abstract Kummer quotient with `Kˢ / Kˢⁿ`. -/
theorem mem_sUnitGroup_of_pow_mem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ+) (x : Kˣ)
    (hx : x ^ (n : ℕ) ∈ SUnitGroup (K := K) S) :
    x ∈ SUnitGroup (K := K) S := by
  rw [mem_SUnitGroup_iff] at hx ⊢
  intro v hv
  have hpow := hx v hv
  change
    v.valuation K (((x : Kˣ) : K) ^ (n : ℕ)) = 1
      at hpow
  rw [map_pow] at hpow
  exact
    (pow_eq_one_iff_left
      (a := v.valuation K ((x : Kˣ) : K)) n.ne_zero).mp hpow

/-- The admissible subgroup

`Kˢ · Kˣⁿ ≤ Kˣ`

whose radical extension is the field `N = K(√[n]{Kˢ})` in the finite S-unit preparation argument. -/
def fullSUnitKummerSubgroup
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.KummerSubgroup K n :=
  ⟨SUnitGroup (K := K) S ⊔
      KummerTheory.unitNthPowersSubgroup K n,
    le_sup_right⟩

/-- Include an `S`-unit in the full `S`-unit Kummer subgroup. -/
def sUnitToFullSUnitKummerSubgroup
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S →*
      (fullSUnitKummerSubgroup (K := K) n S).1 :=
  Subgroup.inclusion le_sup_left

/-- Map an `S`-unit to its class in
`(Kˢ · Kˣⁿ) / Kˣⁿ`. -/
def sUnitToFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S →*
      KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S) :=
  (KummerTheory.restrictedRadicalQuotientMk
      n (fullSUnitKummerSubgroup (K := K) n S)).comp
    (sUnitToFullSUnitKummerSubgroup (K := K) n S)

/-- `S`-unit `n`-th powers vanish in the full radical quotient. -/
theorem nthPowerSubgroup_le_ker_sUnitToFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (powMonoidHom (n : ℕ) :
        SUnitGroup (K := K) S →*
          SUnitGroup (K := K) S).range ≤
      MonoidHom.ker
        (sUnitToFullSUnitRadicalQuotient (K := K) n S) := by
  intro x hx
  obtain ⟨y, hy⟩ :=
    (MonoidHom.mem_range
      (G := SUnitGroup (K := K) S)).mp hx
  rw [powMonoidHom_apply] at hy
  subst x
  rw [MonoidHom.mem_ker, map_pow]
  apply
    (KummerTheory.restrictedRadicalQuotientMk_eq_one_iff
      n (fullSUnitKummerSubgroup (K := K) n S) _).2
  exact
    (KummerTheory.mem_restrictedNthPowersSubgroup_iff
      n (fullSUnitKummerSubgroup (K := K) n S)).2
      ⟨(y : Kˣ), rfl⟩

/-- The canonical comparison

`Kˢ / Kˢⁿ → (Kˢ · Kˣⁿ) / Kˣⁿ`. -/
def sUnitNthPowerQuotientToFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range →*
      KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S) :=
  QuotientGroup.lift
    (powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) S →*
        SUnitGroup (K := K) S).range
    (sUnitToFullSUnitRadicalQuotient (K := K) n S)
    (nthPowerSubgroup_le_ker_sUnitToFullSUnitRadicalQuotient
      (K := K) n S)

/-- Every class in `(Kˢ · Kˣⁿ) / Kˣⁿ` has an `S`-unit representative. -/
theorem sUnitNthPowerQuotientToFullSUnitRadicalQuotient_surjective
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (sUnitNthPowerQuotientToFullSUnitRadicalQuotient
        (K := K) n S) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    KummerTheory.restrictedRadicalQuotientMk_surjective
      n (fullSUnitKummerSubgroup (K := K) n S) q
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    Subgroup.mem_sup.1 x.property
  let yS : SUnitGroup (K := K) S := ⟨y, hy⟩
  refine
    ⟨QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range yS, ?_⟩
  change
    KummerTheory.restrictedRadicalQuotientMk
        n (fullSUnitKummerSubgroup (K := K) n S)
        (sUnitToFullSUnitKummerSubgroup (K := K) n S yS) =
      KummerTheory.restrictedRadicalQuotientMk
        n (fullSUnitKummerSubgroup (K := K) n S) x
  apply
    (KummerTheory.restrictedRadicalQuotientMk_eq_iff
      n (fullSUnitKummerSubgroup (K := K) n S) _ _).2
  change y / x.1 ∈ KummerTheory.unitNthPowersSubgroup K n
  rw [← hyz]
  simpa using
    (KummerTheory.unitNthPowersSubgroup K n).inv_mem hz

/-- The canonical comparison from `Kˢ / Kˢⁿ` is injective.  The only
arithmetic point is saturation of the `S`-unit group under positive
powers, proved above from valuations. -/
theorem sUnitNthPowerQuotientToFullSUnitRadicalQuotient_injective
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (sUnitNthPowerQuotientToFullSUnitRadicalQuotient
        (K := K) n S) := by
  intro q r hqr
  induction q using QuotientGroup.induction_on' with
  | _ x =>
      induction r using QuotientGroup.induction_on' with
      | _ y =>
          apply (QuotientGroup.eq_iff_div_mem).2
          have hglobal :
              ((x : Kˣ) / (y : Kˣ)) ∈
                KummerTheory.unitNthPowersSubgroup K n := by
            have hrestricted :=
              (KummerTheory.restrictedRadicalQuotientMk_eq_iff
                n (fullSUnitKummerSubgroup (K := K) n S) _ _).1 hqr
            exact
              (KummerTheory.mem_restrictedNthPowersSubgroup_iff
                n (fullSUnitKummerSubgroup (K := K) n S)).1 hrestricted
          obtain ⟨z, hz⟩ :=
            (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hglobal
          have hzpow :
              z ^ (n : ℕ) ∈ SUnitGroup (K := K) S := by
            rw [hz]
            exact (SUnitGroup (K := K) S).div_mem x.property y.property
          let zS : SUnitGroup (K := K) S :=
            ⟨z, mem_sUnitGroup_of_pow_mem (K := K) S n z hzpow⟩
          apply
            (MonoidHom.mem_range
              (G := SUnitGroup (K := K) S)).2
          refine ⟨zS, ?_⟩
          rw [powMonoidHom_apply]
          apply Subtype.ext
          exact hz

/-- The exact quotient identification used to define
`N = K(√[n]{Kˢ})`. -/
noncomputable def sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range ≃*
      KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S) :=
  MulEquiv.ofBijective
    (sUnitNthPowerQuotientToFullSUnitRadicalQuotient
      (K := K) n S)
    ⟨sUnitNthPowerQuotientToFullSUnitRadicalQuotient_injective
        (K := K) n S,
      sUnitNthPowerQuotientToFullSUnitRadicalQuotient_surjective
        (K := K) n S⟩

/-- The full `S`-unit radical quotient is finite. -/
noncomputable instance finite_fullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite
      (KummerTheory.RestrictedRadicalQuotient
        n (fullSUnitKummerSubgroup (K := K) n S)) :=
  Finite.of_equiv
    (SUnitGroup (K := K) S ⧸
      (powMonoidHom (n : ℕ) :
        SUnitGroup (K := K) S →*
          SUnitGroup (K := K) S).range)
    (sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
      (K := K) n S)

/-- The radical quotient defining `N` has cardinality `n ^ s`. -/
theorem card_fullSUnitRadicalQuotient
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (KummerTheory.RestrictedRadicalQuotient
          n (fullSUnitKummerSubgroup (K := K) n S)) =
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  rw [← card_sUnit_nthPowerQuotient (K := K) S n hmu]
  exact Nat.card_congr
    (sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
      (K := K) n S).symm.toEquiv

end KummerTheory

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.SUnitLocalPowerKernel
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The local-power kernel of S-units

The localization map on `S`-units, its kernel, its quotient by global powers, and the associated Kummer radical.
-/

open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

/-- The diagonal localization map
`Kˢ → ∏ v ∈ T, K_vˣ / K_vˣⁿ`. -/
noncomputable def sUnitLocalPowerMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) S →*
      ∀ v : T,
        ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ ⧸
          (powMonoidHom (n : ℕ) :
            ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ →*
              ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ).range :=
  (IdeleGroup.principalLocalQuotientMap
      (K := K) T
      (fun v =>
        (powMonoidHom (n : ℕ) :
          (v.1.adicCompletion K)ˣ →*
            (v.1.adicCompletion K)ˣ).range)).comp
    (SUnitGroup (K := K) S).subtype

/-- The subgroup `Δ` of `S`-units which are local `n`-th powers at every
place in `T`. -/
def sUnitLocalPowerKernel
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (SUnitGroup (K := K) S) :=
  MonoidHom.ker (sUnitLocalPowerMap (K := K) n S T)

/-- Elementwise description of the local-power kernel `Δ`. -/
theorem mem_sUnitLocalPowerKernel_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : SUnitGroup (K := K) S) :
    x ∈ sUnitLocalPowerKernel (K := K) n S T ↔
      ∀ v : T,
        Units.map
            (algebraMap K
              ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)).toMonoidHom
            (x : Kˣ) ∈
          (powMonoidHom (n : ℕ) :
            ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ →*
              ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ).range := by
  rw [sUnitLocalPowerKernel, MonoidHom.mem_ker]
  constructor
  · intro hx v
    have hv := congrFun hx v
    rw [Pi.one_apply] at hv
    exact (QuotientGroup.eq_one_iff _).mp hv
  · intro hx
    funext v
    exact (QuotientGroup.eq_one_iff _).mpr (hx v)

/-- Global `n`-th powers are local `n`-th powers at every place. -/
theorem nthPowerSubgroup_le_sUnitLocalPowerKernel
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (powMonoidHom (n : ℕ) :
        SUnitGroup (K := K) S →*
          SUnitGroup (K := K) S).range ≤
      sUnitLocalPowerKernel (K := K) n S T := by
  intro x hx
  obtain ⟨y, hy⟩ :=
    (MonoidHom.mem_range
      (G := SUnitGroup (K := K) S)).mp hx
  rw [powMonoidHom_apply] at hy
  subst x
  rw [sUnitLocalPowerKernel, MonoidHom.mem_ker, map_pow]
  change (sUnitLocalPowerMap (K := K) n S T y) ^ (n : ℕ) = 1
  funext v
  exact (QuotientGroup.eq_one_iff _).mpr
    ((MonoidHom.mem_range
      (G :=
        ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ)).mpr
      ⟨_, by rw [powMonoidHom_apply]⟩)

/-- The copy of `Kˢⁿ` inside the local-power kernel `Δ`. -/
def sUnitLocalPowerKernelNthPowers
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (sUnitLocalPowerKernel (K := K) n S T) :=
  ((powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) S →*
        SUnitGroup (K := K) S).range).comap
    (sUnitLocalPowerKernel (K := K) n S T).subtype

/-- The canonical map `Δ / Kˢⁿ → Kˢ / Kˢⁿ`. -/
def sUnitLocalPowerKernelQuotientMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnitLocalPowerKernel (K := K) n S T ⧸
        sUnitLocalPowerKernelNthPowers (K := K) n S T →*
      SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range :=
  QuotientGroup.map
    (sUnitLocalPowerKernelNthPowers (K := K) n S T)
    (powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) S →*
        SUnitGroup (K := K) S).range
    (sUnitLocalPowerKernel (K := K) n S T).subtype
    (by
      intro x hx
      exact hx)

/-- Inclusion of `Δ` induces an injection on quotients by `Kˢⁿ`. -/
theorem sUnitLocalPowerKernelQuotientMap_injective
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (sUnitLocalPowerKernelQuotientMap (K := K) n S T) := by
  intro q r hqr
  induction q using QuotientGroup.induction_on' with
  | _ x =>
      induction r using QuotientGroup.induction_on' with
      | _ y =>
          apply (QuotientGroup.eq_iff_div_mem).2
          change
            (x.1 / y.1) ∈
              (powMonoidHom (n : ℕ) :
                SUnitGroup (K := K) S →*
                  SUnitGroup (K := K) S).range
          apply (QuotientGroup.eq_iff_div_mem).1
          exact hqr

/-- The restricted radical quotient `Δ / Kˢⁿ` is finite. -/
noncomputable instance finite_sUnitLocalPowerKernelQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite
      (sUnitLocalPowerKernel (K := K) n S T ⧸
        sUnitLocalPowerKernelNthPowers (K := K) n S T) :=
  Finite.of_injective
    (sUnitLocalPowerKernelQuotientMap (K := K) n S T)
    (sUnitLocalPowerKernelQuotientMap_injective
      (K := K) n S T)

/-- The restricted radical quotient has cardinality at most `n ^ s`. -/
theorem card_sUnitLocalPowerKernelQuotient_le
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Nat.card
        (sUnitLocalPowerKernel (K := K) n S T ⧸
          sUnitLocalPowerKernelNthPowers (K := K) n S T) ≤
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  rw [← card_sUnit_nthPowerQuotient (K := K) S n hmu]
  exact Nat.card_le_card_of_injective
    (sUnitLocalPowerKernelQuotientMap (K := K) n S T)
    (sUnitLocalPowerKernelQuotientMap_injective
      (K := K) n S T)

/-- The local-power kernel, regarded as an actual subgroup of `Kˣ`. -/
def sUnitLocalPowerRadical
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  (sUnitLocalPowerKernel (K := K) n S T).map
    (SUnitGroup (K := K) S).subtype

/-- Membership in the local-power radical is membership in the kernel
through the canonical `S`-unit inclusion. -/
theorem mem_sUnitLocalPowerRadical_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈ sUnitLocalPowerRadical (K := K) n S T ↔
      ∃ hx : x ∈ SUnitGroup (K := K) S,
        (⟨x, hx⟩ : SUnitGroup (K := K) S) ∈
          sUnitLocalPowerKernel (K := K) n S T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hlocal⟩
    exact ⟨⟨x, hx⟩, hlocal, rfl⟩

end KummerTheory

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.FullSUnitKummerExtension
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The full S-unit Kummer extension

Construction, finite generation, Galois structure, cardinality, and coordinates for the Kummer extension generated by all `S`-unit roots.
-/

open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

/-- The actual field `N = K(√[n]{Kˢ})` in a fixed separable closure. -/
def fullSUnitKummerExtension
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K Omega :=
  KummerTheory.kummerRadicalExtension
    (K := K) (Omega := Omega) n
    (fullSUnitKummerSubgroup (K := K) n S).1

/-- Every root used to generate the full `S`-unit Kummer extension can be
rescaled by an element of `Kˣ` to become the root of an actual `S`-unit.
The rescaling does not change the simple intermediate field that it
generates.  This is the source-producing step needed to apply the local
unramified Kummer criterion to every generator of the full extension. -/
theorem exists_sUnitRoot_adjoin_eq_of_mem_fullSUnitKummerRootSet
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {beta : Omega}
    (hbeta :
      beta ∈
        KummerTheory.kummerRootSet
          (K := K) (Omega := Omega) n
          (fullSUnitKummerSubgroup (K := K) n S).1) :
    ∃ (u : SUnitGroup (K := K) S) (alpha : Omegaˣ),
      alpha ^ (n : ℕ) =
          Units.map (algebraMap K Omega).toMonoidHom u.1 ∧
        IntermediateField.adjoin K {(alpha : Omega)} =
          IntermediateField.adjoin K {beta} := by
  have hbetaNe : beta ≠ 0 :=
    KummerTheory.kummerRootSet_ne_zero
      n (fullSUnitKummerSubgroup (K := K) n S).1 hbeta
  obtain ⟨a, hbetaPow⟩ := hbeta
  obtain ⟨u, hu, z, hz, huz⟩ :=
    Subgroup.mem_sup.mp a.property
  obtain ⟨c, hc⟩ :=
    (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hz
  let uS : SUnitGroup (K := K) S := ⟨u, hu⟩
  let betaUnit : Omegaˣ :=
    Units.mk0 beta hbetaNe
  let cOmega : Omegaˣ :=
    Units.map (algebraMap K Omega).toMonoidHom c
  let alpha : Omegaˣ := betaUnit / cOmega
  have hbetaUnitPow :
      betaUnit ^ (n : ℕ) =
        Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact hbetaPow
  have hcOmegaPow :
      cOmega ^ (n : ℕ) =
        Units.map (algebraMap K Omega).toMonoidHom z := by
    dsimp only [cOmega]
    rw [← map_pow, hc]
  have hau : a.1 / z = u := by
    rw [← huz]
    simp
  have halphaPow :
      alpha ^ (n : ℕ) =
        Units.map (algebraMap K Omega).toMonoidHom u := by
    dsimp only [alpha]
    rw [div_pow, hbetaUnitPow, hcOmegaPow, ← map_div, hau]
  refine ⟨uS, alpha, halphaPow, ?_⟩
  let Rbeta := IntermediateField.adjoin K {beta}
  let Ralpha := IntermediateField.adjoin K {(alpha : Omega)}
  have halphaMem : (alpha : Omega) ∈ Rbeta := by
    have halphaVal :
        (alpha : Omega) =
          beta / algebraMap K Omega (c : K) := by
      simp [alpha, betaUnit, cOmega]
    rw [halphaVal]
    exact Rbeta.div_mem
      (IntermediateField.subset_adjoin K {beta}
        (Set.mem_singleton beta))
      (Rbeta.algebraMap_mem (c : K))
  have hrecover : alpha * cOmega = betaUnit :=
    div_mul_cancel betaUnit cOmega
  have hbetaMem : beta ∈ Ralpha := by
    have hrecoverVal :
        (alpha : Omega) *
            algebraMap K Omega (c : K) = beta := by
      simpa [betaUnit, cOmega] using
        congrArg Units.val hrecover
    rw [← hrecoverVal]
    exact Ralpha.mul_mem
      (IntermediateField.subset_adjoin K {(alpha : Omega)}
        (Set.mem_singleton (alpha : Omega)))
      (Ralpha.algebraMap_mem (c : K))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact halphaMem
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hbetaMem

/-- The field `N = K(√[n]{Kˢ})` is Galois over `K`. -/
theorem fullSUnitKummerExtension_isGalois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsGalois K
      (fullSUnitKummerExtension (K := K) (Omega := Omega) n S) :=
  KummerTheory.kummerRadicalExtension_isGalois n
    (fullSUnitKummerSubgroup (K := K) n S).1

/-- The Galois group of `N/K` is finite. -/
theorem finite_fullSUnitKummerExtension_galois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite
      Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let E :=
    fullSUnitKummerExtension (K := K) (Omega := Omega) n S
  let Q :=
    KummerTheory.RestrictedRadicalQuotient
      n (fullSUnitKummerSubgroup (K := K) n S)
  let _ : Finite Q :=
    finite_fullSUnitRadicalQuotient (K := K) n S
  let _ : Finite (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    Finite.of_injective
      (fun chi : Q →* KummerTheory.nthRootsSubgroup E (n : ℕ) =>
        (chi : Q → KummerTheory.nthRootsSubgroup E (n : ℕ)))
      DFunLike.coe_injective
  let e :
      Gal(E/K) ≃*
        (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.kummerRadicalExtensionRestrictedTransposeMulEquiv
      n hn hmu (fullSUnitKummerSubgroup (K := K) n S)
  exact Finite.of_equiv
    (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ))
    e.symm.toEquiv

/-- The extension `N = K(√[n]{Kˢ})` is finite-dimensional. -/
theorem fullSUnitKummerExtension_finiteDimensional
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional K
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S) := by
  let E :=
    fullSUnitKummerExtension (K := K) (Omega := Omega) n S
  let _ : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let _ : Finite Gal(E/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hn hmu S
  exact IsGalois.finiteDimensional_of_finite K E

/-- A finite set of the actual Kummer roots generates the full `S`-unit
Kummer extension.  Finiteness is obtained from Kummer duality, and the
finite root set is extracted from a primitive element of the resulting
finite separable extension. -/
theorem exists_finset_fullSUnitKummerRootSet_adjoin_eq
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ T : Finset Omega,
      (T : Set Omega) ⊆
          KummerTheory.kummerRootSet
            (K := K) (Omega := Omega) n
            (fullSUnitKummerSubgroup (K := K) n S).1 ∧
        IntermediateField.adjoin K (T : Set Omega) =
          fullSUnitKummerExtension
            (K := K) (Omega := Omega) n S := by
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let _ : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let _ : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hn hmu S
  obtain ⟨theta, htheta⟩ :=
    Field.exists_primitive_element K E
  obtain ⟨T, hT, hthetaT⟩ :=
    KummerTheory.exists_finset_kummerRootSet_of_mem_kummerRadicalExtension
      n (fullSUnitKummerSubgroup (K := K) n S).1 theta.property
  refine ⟨T, hT, ?_⟩
  let R := IntermediateField.adjoin K (T : Set Omega)
  have hRE : R ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    apply IntermediateField.subset_adjoin K
      (KummerTheory.kummerRootSet
        (K := K) (Omega := Omega) n
        (fullSUnitKummerSubgroup (K := K) n S).1)
    exact hT hx
  have hall : ∀ x : E, (x : Omega) ∈ R := by
    intro x
    have hx :
        x ∈ (⊤ : IntermediateField K E) :=
      trivial
    rw [← htheta] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
        have hy' : y = theta :=
          Set.mem_singleton_iff.mp hy
        subst y
        exact hthetaT
    | algebraMap a =>
        exact R.algebraMap_mem a
    | add x y hx hy ihx ihy =>
        exact R.add_mem ihx ihy
    | inv x hx ihx =>
        exact R.inv_mem ihx
    | mul x y hx hy ihx ihy =>
        exact R.mul_mem ihx ihy
  apply le_antisymm hRE
  intro x hx
  exact hall ⟨x, hx⟩

/-- The finite generating roots may be regarded as elements of the full
Kummer extension itself; internally they adjoin to the top field.  This is
the form consumed by finite inertia-restriction arguments. -/
theorem exists_finset_fullSUnitKummerExtensionRoots_adjoin_eq_top
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let E :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S
    ∃ T : Finset E,
      (∀ x : E, x ∈ T →
        (x : Omega) ∈
          KummerTheory.kummerRootSet
            (K := K) (Omega := Omega) n
            (fullSUnitKummerSubgroup (K := K) n S).1) ∧
        IntermediateField.adjoin K (T : Set E) = ⊤ := by
  classical
  dsimp only
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let _ : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let _ : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hn hmu S
  obtain ⟨theta, htheta⟩ :=
    Field.exists_primitive_element K E
  obtain ⟨T₀, hT₀, hthetaT₀⟩ :=
    KummerTheory.exists_finset_kummerRootSet_of_mem_kummerRadicalExtension
      n (fullSUnitKummerSubgroup (K := K) n S).1 theta.property
  have hT₀E :
      IntermediateField.adjoin K (T₀ : Set Omega) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    apply IntermediateField.subset_adjoin K
      (KummerTheory.kummerRootSet
        (K := K) (Omega := Omega) n
        (fullSUnitKummerSubgroup (K := K) n S).1)
    exact hT₀ hx
  let toE : ↥T₀ → E :=
    fun x => ⟨x.1,
      IntermediateField.subset_adjoin K
        (KummerTheory.kummerRootSet
          (K := K) (Omega := Omega) n
          (fullSUnitKummerSubgroup (K := K) n S).1)
        (hT₀ x.property)⟩
  let T : Finset E :=
    Finset.univ.image toE
  have hTroot :
      ∀ x : E, x ∈ T →
        (x : Omega) ∈
          KummerTheory.kummerRootSet
            (K := K) (Omega := Omega) n
            (fullSUnitKummerSubgroup (K := K) n S).1 := by
    intro x hx
    obtain ⟨y, _, hy⟩ :=
      Finset.mem_image.mp hx
    rw [← hy]
    exact hT₀ y.property
  refine ⟨T, hTroot, ?_⟩
  let R := IntermediateField.adjoin K (T : Set E)
  have hlift :
      ∀ (x : Omega)
        (hx :
          x ∈ IntermediateField.adjoin K (T₀ : Set Omega)),
        (⟨x, hT₀E hx⟩ : E) ∈ R := by
    intro x hx
    exact IntermediateField.adjoin_induction (F := K)
      (motive := fun y hy => (⟨y, hT₀E hy⟩ : E) ∈ R)
      (fun y hy => by
        let yT : ↥T₀ := ⟨y, hy⟩
        have hyT : toE yT ∈ T := by
          apply Finset.mem_image.mpr
          exact ⟨yT, Finset.mem_univ yT, rfl⟩
        have hmem : toE yT ∈ R :=
          IntermediateField.subset_adjoin K
            (T : Set E) hyT
        simpa only [toE, yT] using hmem)
      (fun a => by
        exact R.algebraMap_mem a)
      (fun _ _ _ _ ihx ihy => by
        simpa using R.add_mem ihx ihy)
      (fun _ _ ihx => by
        convert R.inv_mem ihx using 1)
      (fun _ _ _ _ ihx ihy => by
        simpa using R.mul_mem ihx ihy)
      hx
  have hthetaR : theta ∈ R := by
    simpa using hlift theta.1 hthetaT₀
  apply top_unique
  rw [← htheta]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact hthetaR

/-- The Galois group of `N/K` has cardinality `n ^ s`. -/
theorem card_fullSUnitKummerExtension_galois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n S/K) =
      (n : ℕ) ^ totalPlaceCard (K := K) S := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let E :=
    fullSUnitKummerExtension (K := K) (Omega := Omega) n S
  let Q :=
    KummerTheory.RestrictedRadicalQuotient
      n (fullSUnitKummerSubgroup (K := K) n S)
  let e :
      Gal(E/K) ≃*
        (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.kummerRadicalExtensionRestrictedTransposeMulEquiv
      n hn hmu (fullSUnitKummerSubgroup (K := K) n S)
  obtain ⟨dual⟩ :=
    KummerTheory.finiteNthRootsCharacterDuality
      (G := Q) (K := K) (L := E) n hmu
      (KummerTheory.restrictedRadicalQuotient_pow_eq_one
        n (fullSUnitKummerSubgroup (K := K) n S))
  calc
    Nat.card Gal(E/K) =
        Nat.card (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
      Nat.card_congr e.toEquiv
    _ = Nat.card Q := Nat.card_congr dual.toEquiv
    _ = (n : ℕ) ^ totalPlaceCard (K := K) S :=
      card_fullSUnitRadicalQuotient (K := K) n S hmu

/-- Every automorphism of the full `S`-unit Kummer extension has
`n`-th power one. -/
theorem fullSUnitKummerExtension_galois_pow_eq_one
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K)) :
    sigma ^ (n : ℕ) = 1 :=
  KummerTheory.kummerRadicalExtension_galois_pow_eq_one
    n hmu (fullSUnitKummerSubgroup (K := K) n S).1 sigma

/-- A chosen Kummer-duality equivalence identifies the Galois group of the full
`S`-unit extension with the actual `S`-unit quotient. -/
noncomputable def
    chosenFullSUnitKummerExtensionGaloisEquivSUnitQuotient
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) ≃*
      SUnitGroup (K := K) S ⧸
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) S →*
            SUnitGroup (K := K) S).range := by
  let Q :=
    KummerTheory.RestrictedRadicalQuotient
      n (fullSUnitKummerSubgroup (K := K) n S)
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let e :
      Gal(E/K) ≃*
        (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.kummerRadicalExtensionRestrictedTransposeMulEquiv
      n hn hmu (fullSUnitKummerSubgroup (K := K) n S)
  let dual :
      (Q →* KummerTheory.nthRootsSubgroup E (n : ℕ)) ≃* Q :=
    Classical.choice <|
      KummerTheory.finiteNthRootsCharacterDuality
        (G := Q) (K := K) (L := E) n hmu
        (KummerTheory.restrictedRadicalQuotient_pow_eq_one
          n (fullSUnitKummerSubgroup (K := K) n S))
  exact (e.trans dual).trans
    (sUnitNthPowerQuotientEquivFullSUnitRadicalQuotient
      (K := K) n S).symm

/-- `ZMod n` coordinates derived from the chosen duality equivalence on the Galois
group of the full `S`-unit Kummer extension. -/
noncomputable def fullSUnitKummerExtensionGaloisCoordinates
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) ≃*
      Multiplicative (ZMod (n : ℕ)) ×
        Multiplicative
          (Fin (SUnitGroup.logRank (K := K) S) →
            ZMod (n : ℕ)) :=
  (chosenFullSUnitKummerExtensionGaloisEquivSUnitQuotient
    (K := K) (Omega := Omega) n hn hmu S).trans
      (sUnitNthPowerQuotientCoordinates
        (K := K) S n hmu)

/-- The Galois group of the full `S`-unit Kummer extension, with one
coordinate for every finite place in `S` and every infinite place.
This chosen coordinate form is consumed by the global norm-index
theorem. -/
noncomputable def fullSUnitKummerExtensionGaloisEquivPiZMod
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S/K) ≃*
      (Fin (totalPlaceCard (K := K) S) →
        Multiplicative (ZMod (n : ℕ))) := by
  let r := SUnitGroup.logRank (K := K) S
  let eFin : Fin (r + 1) ≃
      Fin (totalPlaceCard (K := K) S) :=
    finCongr
      (totalPlaceCard_eq_sUnitLogRank_add_one
        (K := K) S).symm
  let eReindex :
      (Fin (r + 1) → Multiplicative (ZMod (n : ℕ))) ≃*
        (Fin (totalPlaceCard (K := K) S) →
          Multiplicative (ZMod (n : ℕ))) :=
    { toFun := fun f i => f (eFin.symm i)
      invFun := fun f i => f (eFin i)
      left_inv := by
        intro f
        funext i
        simp only [Equiv.symm_apply_apply]
      right_inv := by
        intro f
        funext i
        simp only [Equiv.apply_symm_apply]
      map_mul' := by
        intro f g
        rfl }
  exact
    (fullSUnitKummerExtensionGaloisCoordinates
      (K := K) (Omega := Omega) n hn hmu S).trans <|
      (multiplicativeZModProductEquivPiSucc
        (n : ℕ) r).trans eReindex

/-- With its canonical exponent-`n` module structure, the full
`S`-unit Kummer Galois group is a free `ZMod n`-module. -/
theorem fullSUnitKummerExtension_galois_moduleFree
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI : IsMulCommutative
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n S/K) :=
      KummerTheory.kummerRadicalExtension_isMulCommutative
        n hmu (fullSUnitKummerSubgroup (K := K) n S).1
    letI : Module (ZMod (n : ℕ))
        (Additive
          Gal(fullSUnitKummerExtension
            (K := K) (Omega := Omega) n S/K)) :=
      additiveZModModuleOfPowEqOne (n : ℕ)
        (fullSUnitKummerExtension_galois_pow_eq_one
          (K := K) (Omega := Omega) n hmu S)
    Module.Free (ZMod (n : ℕ))
      (Additive
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n S/K)) := by
  let G :=
    Gal(fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S/K)
  let _ : IsMulCommutative G :=
    KummerTheory.kummerRadicalExtension_isMulCommutative
      n hmu (fullSUnitKummerSubgroup (K := K) n S).1
  let _ : Module (ZMod (n : ℕ)) (Additive G) :=
    additiveZModModuleOfPowEqOne (n : ℕ)
      (fullSUnitKummerExtension_galois_pow_eq_one
        (K := K) (Omega := Omega) n hmu S)
  let e :
      Additive G ≃ₗ[ZMod (n : ℕ)]
        ZMod (n : ℕ) ×
          (Fin (SUnitGroup.logRank (K := K) S) →
            ZMod (n : ℕ)) :=
    additiveCoordinatesLinearEquiv (n : ℕ)
      (fullSUnitKummerExtensionGaloisCoordinates
        (K := K) (Omega := Omega) n hn hmu S)
  exact Module.Free.of_equiv e.symm

end KummerTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdelePowerLocalUnitSubgroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Power-local-unit subgroups of the idele group

This module defines the subgroup of ideles that are local powers at selected
places and integral units elsewhere, together with its intersection with
principal ideles and the corresponding subgroup of S-unit powers.
-/

open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type*} [Field K] [NumberField K]

/-- Ideles that are local `n`-th powers at the prescribed places and
integral units away from `S ∪ T`. -/
def idelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup K) :=
  (⨅ w : InfinitePlace K,
      ((powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range).comap
        (IdeleGroup.infiniteComponent w)) ⊓
    (⨅ v : HeightOneSpectrum (𝓞 K),
      ⨅ (_ : v ∈ S),
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion K)ˣ →*
            (v.adicCompletion K)ˣ).range.comap
          (IdeleGroup.finiteComponent v)) ⊓
    (⨅ v : HeightOneSpectrum (𝓞 K),
      ⨅ (_ : v ∉ S ∪ T),
        (v.adicCompletionIntegers K).units.comap
          (IdeleGroup.finiteComponent v))

/-- Membership in `idelePowerLocalUnitSubgroup` expressed componentwise. -/
theorem mem_idelePowerLocalUnitSubgroup_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    a ∈ idelePowerLocalUnitSubgroup (K := K) n S T ↔
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a ∈
          (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∈ S →
        IdeleGroup.finiteComponent v a ∈
          (powMonoidHom (n : ℕ) :
            (v.adicCompletion K)ˣ →*
              (v.adicCompletion K)ˣ).range) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S ∪ T →
        IdeleGroup.finiteComponent v a ∈
          (v.adicCompletionIntegers K).units) := by
  simp only [idelePowerLocalUnitSubgroup, Subgroup.mem_inf,
    Subgroup.mem_iInf, Subgroup.mem_comap, and_assoc]

/-- Field units whose principal ideles lie in the local power-unit
subgroup. -/
def principalIdelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  (idelePowerLocalUnitSubgroup (K := K) n S T).comap
    (IdeleGroup.principalIdele K)

/-- The subgroup of field units obtained as `n`-th powers of `U`-units. -/
def sUnitNthPowersInField
    (n : ℕ+)
    (U : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  ((powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) U →*
        SUnitGroup (K := K) U).range).map
    (SUnitGroup (K := K) U).subtype

/-- A field unit is an `n`-th power of an `U`-unit exactly when it is
simultaneously an `U`-unit and an `n`-th power in the field.  The reverse
direction uses the valuation-theoretic saturation of `SUnitGroup`. -/
theorem mem_sUnitNthPowersInField_iff
    (n : ℕ+)
    (U : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈ sUnitNthPowersInField (K := K) n U ↔
      x ∈ SUnitGroup (K := K) U ∧
        x ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.property, ?_⟩
    obtain ⟨z, hz⟩ :=
      (MonoidHom.mem_range
        (G := SUnitGroup (K := K) U)).mp hy
    rw [powMonoidHom_apply] at hz
    subst y
    exact
      (MonoidHom.mem_range
        (G := Kˣ)).mpr ⟨(z : Kˣ), by
          rw [powMonoidHom_apply]
          rfl⟩
  · rintro ⟨hxU, hxPow⟩
    obtain ⟨z, hz⟩ :=
      (MonoidHom.mem_range
        (G := Kˣ)).mp hxPow
    rw [powMonoidHom_apply] at hz
    subst x
    have hzU : z ∈ SUnitGroup (K := K) U :=
      mem_sUnitGroup_of_pow_mem (K := K) U n z hxU
    let zU : SUnitGroup (K := K) U := ⟨z, hzU⟩
    refine ⟨zU ^ (n : ℕ), ?_, ?_⟩
    · exact
        (MonoidHom.mem_range
          (G := SUnitGroup (K := K) U)).mpr
          ⟨zU, by rw [powMonoidHom_apply]⟩
    · simp [zU]

/-- An `n`-th power of an `(S ∪ T)`-unit satisfies all local
power-unit conditions. -/
theorem sUnitNthPowersInField_le_principalIdelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnitNthPowersInField (K := K) n (S ∪ T) ≤
      principalIdelePowerLocalUnitSubgroup (K := K) n S T := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, hx⟩ :=
    (MonoidHom.mem_range
      (G := SUnitGroup (K := K) (S ∪ T))).mp hz
  rw [powMonoidHom_apply] at hx
  subst z
  rw [principalIdelePowerLocalUnitSubgroup,
    Subgroup.mem_comap,
    mem_idelePowerLocalUnitSubgroup_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro w
    apply
      (MonoidHom.mem_range
        (G := w.Completionˣ)).mpr
    refine
      ⟨IdeleGroup.infiniteComponent w
        (IdeleGroup.principalIdele K (x : Kˣ)), ?_⟩
    simp only [powMonoidHom_apply, map_pow]
    have hxcoe :
        (SUnitGroup (K := K) (S ∪ T)).subtype x = (x : Kˣ) :=
      rfl
    rw [hxcoe]
  · intro v _
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mpr
    refine
      ⟨IdeleGroup.finiteComponent v
        (IdeleGroup.principalIdele K (x : Kˣ)), ?_⟩
    simp only [powMonoidHom_apply, map_pow]
    have hxcoe :
        (SUnitGroup (K := K) (S ∪ T)).subtype x = (x : Kˣ) :=
      rfl
    rw [hxcoe]
  · intro v hv
    have hxUnit :
        v.valuation K ((x : Kˣ) : K) = 1 :=
      (mem_SUnitGroup_iff (K := K) (S ∪ T) x).mp x.2 v hv
    rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    rw [IdeleGroup.finiteComponent_principalIdele,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxcoe :
        (SUnitGroup (K := K) (S ∪ T)).subtype x = (x : Kˣ) :=
      rfl
    rw [map_pow, hxcoe]
    change
      v.valuation K (((x : Kˣ) : K) ^ (n : ℕ)) = 1
    rw [map_pow, hxUnit, one_pow]

/-- A principal idele satisfying the local power-unit conditions comes
from an `(S ∪ T)`-unit. -/
theorem principalIdelePowerLocalUnitSubgroup_le_sUnitGroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    principalIdelePowerLocalUnitSubgroup (K := K) n S T ≤
      SUnitGroup (K := K) (S ∪ T) := by
  intro y hy
  rw [mem_SUnitGroup_iff]
  intro v hv
  have hAway :=
    ((mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S T
      (IdeleGroup.principalIdele K y)).mp hy).2.2 v hv
  rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    at hAway
  rw [IdeleGroup.finiteComponent_principalIdele,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hAway
  exact hAway

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.FiniteRadicalSupport
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite support for Kummer radicals

A chosen finite enlargement of places containing representatives of every class in a finite Kummer radical.
-/

open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

/-- The finite Kummer radical `D ∩ Kˢ`, where
`D = Lˣⁿ ∩ Kˣ`. -/
def sUnitFiniteKummerRadical
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  SUnitGroup (K := K) S ⊓
    KummerTheory.finiteKummerRadicalSubgroup
      (K := K) (L := L) n

/-- An `S`-unit belongs to the finite Kummer radical exactly when it has
an `n`-th root in `L`. -/
@[simp]
theorem mem_sUnitFiniteKummerRadical_iff
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈ sUnitFiniteKummerRadical (K := K) (L := L) n S ↔
      x ∈ SUnitGroup (K := K) S ∧
        ∃ beta : Lˣ,
          beta ^ (n : ℕ) =
            Units.map (algebraMap K L).toMonoidHom x :=
  Iff.rfl

/-- Adjoin the ambient `n`-th powers to `D ∩ Kˢ`, producing an admissible
object on the subgroup side of Kummer theory. -/
def sUnitKummerSubgroup
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.KummerSubgroup K n :=
  ⟨sUnitFiniteKummerRadical (K := K) (L := L) n S ⊔
      KummerTheory.unitNthPowersSubgroup K n,
    le_sup_right⟩

/-- The `S`-unit Kummer subgroup lies in the actual radical of `L / K`. -/
theorem sUnitKummerSubgroup_le_finiteKummerRadicalSubgroup
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerSubgroup (K := K) (L := L) n S).1 ≤
      KummerTheory.finiteKummerRadicalSubgroup
        (K := K) (L := L) n := by
  apply sup_le
  · exact inf_le_right
  · intro x hx
    obtain ⟨y, rfl⟩ :=
      (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hx
    exact
      (KummerTheory.mem_finiteKummerRadicalSubgroup_iff n).mpr
        ⟨Units.map (algebraMap K L).toMonoidHom y, by simp⟩

/-- Enlarging the finite set of places enlarges the `S`-unit group. -/
theorem sUnitGroup_mono
    {S T : Finset (HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) :
    SUnitGroup (K := K) S ≤ SUnitGroup (K := K) T := by
  intro x hx
  rw [mem_SUnitGroup_iff] at hx ⊢
  intro v hvT
  exact hx v (fun hvS => hvT (hST hvS))

/-- A chosen finite set of places outside which a given global unit is
an integral unit. -/
noncomputable def chosenUnitFiniteSupport (x : Kˣ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  Classical.choose
    (IdeleGroup.exists_finset_supportedAt
      (IdeleGroup.principalIdele K x))

/-- A global unit is an `S`-unit for its chosen finite support. -/
theorem mem_sUnitGroup_chosenUnitFiniteSupport (x : Kˣ) :
    x ∈ SUnitGroup (K := K) (chosenUnitFiniteSupport (K := K) x) := by
  rw [mem_SUnitGroup_iff]
  intro v hv
  have hsupported :=
    Classical.choose_spec
      (IdeleGroup.exists_finset_supportedAt
        (IdeleGroup.principalIdele K x))
  have hunit :=
    (IdeleGroup.mem_supportedAt_iff
      (K := K)
      (chosenUnitFiniteSupport (K := K) x : Set _)
      (IdeleGroup.principalIdele K x)).mp hsupported v
      (by simpa using hv)
  rw [
    HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
      at hunit
  change
    Valued.v
        (((IdeleGroup.finiteComponent v
          (IdeleGroup.principalIdele K x) :
            (v.adicCompletion K)ˣ) :
          v.adicCompletion K)) = 1 at hunit
  rw [IdeleGroup.finiteComponent_principalIdele,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hunit
  exact hunit

omit numberFieldK in
/-- The actual radical quotient of a finite Galois extension is finite.
This is obtained from the concrete finite Kummer character equivalence,
not supplied as a finiteness hypothesis. -/
theorem finite_chosenFiniteKummerRadicalQuotient
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Finite
      ((KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n
  let H :=
    Gal(L/K) →* KummerTheory.nthRootsSubgroup L (n : ℕ)
  let : Finite H :=
    Finite.of_injective
      (fun chi : H =>
        (chi : Gal(L/K) →
          KummerTheory.nthRootsSubgroup L (n : ℕ)))
      DFunLike.coe_injective
  let hbase :
      KummerTheory.NthRootsOfUnityInBase
        (K := K) (L := L) n :=
    KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := L) n hmu
  let e : D.RadicalQuotient ≃* H :=
    KummerTheory.finiteKummerCharacterEquiv n hbase
  exact Finite.of_equiv H e.symm.toEquiv

/-- A chosen representative of a class in the actual finite Kummer
radical quotient. -/
noncomputable def chosenFiniteKummerRadicalRepresentative
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (q :
      (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) :
    (KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n).carrier :=
  Classical.choose
    ((KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n).radicalQuotientMk_surjective q)

omit numberFieldK in
/-- The chosen representative maps back to the prescribed radical class. -/
@[simp]
theorem chosenFiniteKummerRadicalRepresentative_spec
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (q :
      (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) :
    (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).radicalQuotientMk
      (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q) = q :=
  Classical.choose_spec
    ((KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n).radicalQuotientMk_surjective q)

/-- The union of the supports of one representative of every actual
Kummer radical class. -/
noncomputable def finiteKummerRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n
  letI : Finite D.RadicalQuotient :=
    finite_chosenFiniteKummerRadicalQuotient
      (K := K) (L := L) n hmu
  letI : Fintype D.RadicalQuotient :=
    Fintype.ofFinite D.RadicalQuotient
  exact
    Finset.univ.biUnion fun q =>
      chosenUnitFiniteSupport (K := K)
        (chosenFiniteKummerRadicalRepresentative
          (K := K) (L := L) n q).1

/-- Enlarge any prescribed finite set by the finite supports needed to
represent all actual Kummer radical classes by `S`-units. -/
noncomputable def enlargeByFiniteKummerRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  S ∪ finiteKummerRadicalSupport
    (K := K) (L := L) n hmu

/-- The radical-support enlargement contains its starting set. -/
theorem subset_enlargeByFiniteKummerRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    S ⊆ enlargeByFiniteKummerRadicalSupport
      (K := K) (L := L) n hmu S :=
  Finset.subset_union_left

/-- Each chosen radical representative is an `S`-unit after the chosen
finite enlargement. -/
theorem chosenFiniteKummerRadicalRepresentative_mem_enlargedSUnitGroup
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (q :
      (KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n).RadicalQuotient) :
    (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q).1 ∈
      SUnitGroup (K := K)
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := L) n hmu S) := by
  apply sUnitGroup_mono
    (K := K)
    (S := chosenUnitFiniteSupport (K := K)
      (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q).1)
    (T := enlargeByFiniteKummerRadicalSupport
      (K := K) (L := L) n hmu S)
  · intro v hv
    apply Finset.mem_union_right
    let D :=
      KummerTheory.chosenFiniteKummerRadicalDatum
        (K := K) (L := L) n
    let : Finite D.RadicalQuotient :=
      finite_chosenFiniteKummerRadicalQuotient
        (K := K) (L := L) n hmu
    let : Fintype D.RadicalQuotient :=
      Fintype.ofFinite D.RadicalQuotient
    exact Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_univ q, hv⟩
  · exact mem_sUnitGroup_chosenUnitFiniteSupport
      (K := K)
      (chosenFiniteKummerRadicalRepresentative
        (K := K) (L := L) n q).1

/-- After the chosen finite enlargement, the actual radical of `L/K`
is generated by its `S`-unit part and the ambient `n`-th powers. -/
theorem finiteKummerRadicalSubgroup_le_enlargedSUnitKummerSubgroup
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.finiteKummerRadicalSubgroup
        (K := K) (L := L) n ≤
      (sUnitKummerSubgroup
        (K := K) (L := L) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := L) n hmu S)).1 := by
  intro a ha
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := L) n
  let aD : D.carrier := ⟨a, ha⟩
  let q : D.RadicalQuotient := D.radicalQuotientMk aD
  let bD : D.carrier :=
    chosenFiniteKummerRadicalRepresentative
      (K := K) (L := L) n q
  have hbclass : D.radicalQuotientMk bD =
      D.radicalQuotientMk aD := by
    exact chosenFiniteKummerRadicalRepresentative_spec
      (K := K) (L := L) n q
  have habpower : aD / bD ∈ D.ambientNthPowersSubgroup := by
    exact (D.radicalQuotientMk_eq_iff aD bD).1 hbclass.symm
  obtain ⟨z, hz⟩ :=
    (D.mem_ambientNthPowersSubgroup_iff).1 habpower
  apply Subgroup.mem_sup.mpr
  refine
    ⟨bD.1,
      ⟨chosenFiniteKummerRadicalRepresentative_mem_enlargedSUnitGroup
          (K := K) (L := L) n hmu S q,
        bD.2⟩,
      z ^ (n : ℕ),
      (KummerTheory.mem_unitNthPowersSubgroup_iff n).2
        ⟨z, rfl⟩,
      ?_⟩
  change bD.1 * z ^ (n : ℕ) = aD.1
  rw [hz]
  change bD.1 * (aD.1 / bD.1) = aD.1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- Exact radical identification after the chosen finite enlargement. -/
theorem enlargedSUnitKummerSubgroup_eq_finiteKummerRadicalSubgroup
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerSubgroup
        (K := K) (L := L) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := L) n hmu S)).1 =
      KummerTheory.finiteKummerRadicalSubgroup
        (K := K) (L := L) n :=
  le_antisymm
    (sUnitKummerSubgroup_le_finiteKummerRadicalSubgroup
      (K := K) (L := L) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := L) n hmu S))
    (finiteKummerRadicalSubgroup_le_enlargedSUnitKummerSubgroup
      (K := K) (L := L) n hmu S)

/-- The `S`-unit radical subgroup belonging to an extension is contained
in the full `S`-unit Kummer subgroup. -/
theorem sUnitKummerSubgroup_le_fullSUnitKummerSubgroup
    {L : Type*} [Field L] [Algebra K L]
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerSubgroup (K := K) (L := L) n S).1 ≤
      (fullSUnitKummerSubgroup (K := K) n S).1 := by
  apply sup_le
  · exact inf_le_left.trans le_sup_left
  · exact le_sup_right

omit numberFieldK in
/-- Monotonicity of the concrete radical-extension construction. -/
theorem kummerRadicalExtension_mono
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (n : ℕ+)
    {Delta Gamma : Subgroup Kˣ}
    (h : Delta ≤ Gamma) :
    KummerTheory.kummerRadicalExtension
        (K := K) (Omega := Omega) n Delta ≤
      KummerTheory.kummerRadicalExtension
        (K := K) (Omega := Omega) n Gamma := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro beta ⟨a, ha⟩
  apply IntermediateField.subset_adjoin K
    (KummerTheory.kummerRootSet
      (K := K) (Omega := Omega) n Gamma)
  exact ⟨⟨a.1, h a.2⟩, ha⟩

/-- Kummer generation of an abelian exponent-`n` extension from the
`S`-unit radical supplied by the chosen finite enlargement. -/
theorem kummerRadicalExtension_enlargedSUnitKummerSubgroup_eq
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    KummerTheory.kummerRadicalExtension
        (K := K) (Omega := Omega) n
        (sUnitKummerSubgroup
          (K := K) (L := E) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)).1 =
      E := by
  rw [
    enlargedSUnitKummerSubgroup_eq_finiteKummerRadicalSubgroup
      (K := K) (L := E) n hmu S]
  exact
    KummerTheory.kummerRadicalExtension_finiteKummerRadicalSubgroup_eq
      E n hmu hexponent

end KummerTheory

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.EnlargedSUnitRestriction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Restriction from an enlarged S-unit Kummer extension

The concrete embedding and Galois restriction map, its fixing subgroup, and the cyclic fixed fields attached to kernel elements.
-/

open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

/-- The actual field containment `L ≤ N` for finite S-unit preparation, after producing
the required finite enlargement of `S`. -/
theorem le_fullSUnitKummerExtension_of_enlargedS
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    E ≤
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S) := by
  have hgenerate :=
    kummerRadicalExtension_enlargedSUnitKummerSubgroup_eq
      (K := K) (Omega := Omega) E n hmu hexponent S
  have hmono := kummerRadicalExtension_mono
    (K := K) (Omega := Omega) n
    (sUnitKummerSubgroup_le_fullSUnitKummerSubgroup
      (K := K) (L := E) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S))
  intro x hx
  apply hmono
  rw [hgenerate]
  exact hx

/-- The actual inclusion algebra `E → N` supplied by the source-produced
containment above. -/
@[reducible]
noncomputable def enlargedSUnitKummerAlgebra
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Algebra E
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) :=
  (IntermediateField.inclusion
    (le_fullSUnitKummerExtension_of_enlargedS
      (K := K) (Omega := Omega) E n hmu hexponent S)).toAlgebra

/-- Restriction from the full `S`-unit Kummer extension `N` to the actual
extension `E ≤ N` produced above. -/
noncomputable def enlargedSUnitKummerRestrictionHom
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K) →*
      Gal(E/K) := by
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  letI : IsScalarTower K E N := by infer_instance
  exact
    AlgEquiv.restrictNormalHom
      (F := K) (K₁ := N) (E := E)

/-- The restriction map `Gal(N/K) → Gal(E/K)` is onto. -/
theorem enlargedSUnitKummerRestrictionHom_surjective
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu hexponent S) := by
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  let _ : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  let : IsScalarTower K E N := by infer_instance
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  simpa [enlargedSUnitKummerRestrictionHom, N] using
    (AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := E) (E := N))

/-- The actual embedded copy of `E` inside the full `S`-unit Kummer
extension `N`. -/
noncomputable def enlargedSUnitKummerEmbeddedExtension
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) := by
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  let : IsScalarTower K E N := by infer_instance
  exact (IsScalarTower.toAlgHom K E N).fieldRange

/-- The kernel of restriction is precisely the subgroup fixing the
concrete embedded copy of `E` in `N`. -/
theorem enlargedSUnitKummerRestrictionHom_ker_eq_fixingSubgroup
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (enlargedSUnitKummerRestrictionHom
      (K := K) (Omega := Omega) E n hmu hexponent S).ker =
      (enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S).fixingSubgroup := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let _ : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu hexponent S
  let _ : IsScalarTower K E N := by infer_instance
  let M : IntermediateField K N :=
    (IsScalarTower.toAlgHom K E N).fieldRange
  change
    (AlgEquiv.restrictNormalHom
      (F := K) (K₁ := N) (E := E)).ker =
        M.fixingSubgroup
  ext sigma
  rw [MonoidHom.mem_ker,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hsigma y hy
    rcases hy with ⟨x, rfl⟩
    have hx :
        sigma.restrictNormal E x = x := by
      change
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := N) (E := E) sigma) x =
            (1 : Gal(E/K)) x
      rw [hsigma]
    calc
      sigma (algebraMap E N x) =
          algebraMap E N (sigma.restrictNormal E x) :=
        (AlgEquiv.restrictNormal_commutes sigma E x).symm
      _ = algebraMap E N x :=
        congrArg (algebraMap E N) hx
  · intro hsigma
    apply AlgEquiv.ext
    intro x
    apply (algebraMap E N).injective
    change
      algebraMap E N (sigma.restrictNormal E x) =
        algebraMap E N x
    exact
      (AlgEquiv.restrictNormal_commutes sigma E x).trans
        (hsigma (algebraMap E N x) ⟨x, rfl⟩)

/-- The field fixed by the concrete restriction kernel is exactly the
embedded copy of `E`. -/
theorem fixedField_enlargedSUnitKummerRestrictionHom_ker
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField.fixedField
        (enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          hexponent S).ker =
      enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  rw [
    enlargedSUnitKummerRestrictionHom_ker_eq_fixingSubgroup
      (K := K) (Omega := Omega) E n hmu
      hexponent S]
  exact
    IsGalois.fixedField_fixingSubgroup
      (enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S)

/-- For an element `sigma` of the relative Galois subgroup
`Gal(N/E)`, this is the actual cyclic fixed field
`N_sigma = N ^ ⟨sigma⟩` used in the prime construction of the finite S-unit preparation argument. -/
noncomputable def enlargedSUnitKummerCyclicFixedField
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    IntermediateField K
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) :=
  IntermediateField.fixedField
    (Subgroup.zpowers
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)))

/-- The embedded extension `E` lies in every cyclic fixed field attached
to an element of `Gal(N/E)`. -/
theorem enlargedSUnitKummerEmbeddedExtension_le_cyclicFixedField
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    enlargedSUnitKummerEmbeddedExtension
        (K := K) (Omega := Omega) E n hmu
        hexponent S ≤
      enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        hexponent S sigma := by
  apply (IntermediateField.le_iff_le _ _).2
  rw [
    ← enlargedSUnitKummerRestrictionHom_ker_eq_fixingSubgroup
      (K := K) (Omega := Omega) E n hmu
      hexponent S]
  exact Subgroup.zpowers_le.mpr sigma.2

/-- The top Kummer field is Galois over each cyclic fixed field. -/
theorem enlargedSUnitKummerCyclicFixedField_isGalois
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    IsGalois
      (enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        hexponent S sigma)
      (fullSUnitKummerExtension
        (K := K) (Omega := Omega) n
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Finite Gal(N/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  change
    IsGalois
      (IntermediateField.fixedField
        (Subgroup.zpowers (sigma : Gal(N/K)))) N
  exact IsGalois.of_fixed_field N _

/-- The relative degree of `N/N_sigma` is the order of `sigma`. -/
theorem enlargedSUnitKummerCyclicFixedField_finrank
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    Module.finrank
        (enlargedSUnitKummerCyclicFixedField
          (K := K) (Omega := Omega) E n hmu
          hexponent S sigma)
        (fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)) =
      orderOf
        (sigma :
          Gal(fullSUnitKummerExtension
            (K := K) (Omega := Omega) n
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S)/K)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  change
    Module.finrank
        (IntermediateField.fixedField
          (Subgroup.zpowers (sigma : Gal(N/K)))) N =
      orderOf (sigma : Gal(N/K))
  rw [IntermediateField.finrank_fixedField_eq_card,
    Nat.card_zpowers]

/-- The relative Galois group `Gal(N/N_sigma)` is cyclic. -/
theorem enlargedSUnitKummerCyclicFixedField_isCyclic
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    IsCyclic
      ((fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)) ≃ₐ[
        enlargedSUnitKummerCyclicFixedField
          (K := K) (Omega := Omega) E n hmu
          hexponent S sigma]
        (fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S))) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let P : Subgroup Gal(N/K) :=
    Subgroup.zpowers (sigma : Gal(N/K))
  have hP : IsCyclic P :=
    Subgroup.isCyclic_zpowers (sigma : Gal(N/K))
  exact
    (IntermediateField.subgroupEquivAlgEquiv P).isCyclic.mp
      hP

/-- The order of every relative automorphism divides the Kummer
exponent `n`. -/
theorem orderOf_enlargedSUnitKummerRestrictionKernel_dvd
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    orderOf
        (sigma :
          Gal(fullSUnitKummerExtension
            (K := K) (Omega := Omega) n
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S)/K)) ∣
      (n : ℕ) :=
  orderOf_dvd_of_pow_eq_one
    (fullSUnitKummerExtension_galois_pow_eq_one
      (K := K) (Omega := Omega) n hmu
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S)
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)))

/-- If `n = p^v`, then the cyclic degree attached to every relative
automorphism is a power of `p`. -/
theorem exists_orderOf_enlargedSUnitKummerRestrictionKernel_eq_prime_pow
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p v : ℕ) (hp : p.Prime)
    (hn : (n : ℕ) = p ^ v)
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker) :
    ∃ k ≤ v,
      orderOf
          (sigma :
            Gal(fullSUnitKummerExtension
              (K := K) (Omega := Omega) n
              (enlargeByFiniteKummerRadicalSupport
                (K := K) (L := E) n hmu S)/K)) =
        p ^ k := by
  apply (Nat.dvd_prime_pow hp).1
  rw [← hn]
  exact
    orderOf_enlargedSUnitKummerRestrictionKernel_dvd
      (K := K) (Omega := Omega) E n hmu
      hexponent S sigma

/-- A nonidentity relative automorphism gives a genuinely nontrivial
cyclic subextension. -/
theorem enlargedSUnitKummerCyclicFixedField_ne_top
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker)
    (hsigma :
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)) ≠ 1) :
    enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        hexponent S sigma ≠ ⊤ := by
  intro htop
  have hdegree :=
    enlargedSUnitKummerCyclicFixedField_finrank
      (K := K) (Omega := Omega) E n hmu
      hexponent S sigma
  rw [htop, IntermediateField.finrank_top] at hdegree
  exact hsigma (orderOf_eq_one_iff.mp hdegree.symm)

/-- In the prime-power case, a nonidentity relative automorphism has
order `p^k` with positive exponent. -/
theorem exists_pos_orderOf_enlargedSUnitKummerRestrictionKernel_eq_prime_pow
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p v : ℕ) (hp : p.Prime)
    (hn : (n : ℕ) = p ^ v)
    (sigma :
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponent S).ker)
    (hsigma :
      (sigma :
        Gal(fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)/K)) ≠ 1) :
    ∃ k, 0 < k ∧ k ≤ v ∧
      orderOf
          (sigma :
            Gal(fullSUnitKummerExtension
              (K := K) (Omega := Omega) n
              (enlargeByFiniteKummerRadicalSupport
                (K := K) (L := E) n hmu S)/K)) =
        p ^ k := by
  obtain ⟨k, hkv, horder⟩ :=
    exists_orderOf_enlargedSUnitKummerRestrictionKernel_eq_prime_pow
      (K := K) (Omega := Omega) E n hmu
      hexponent S p v hp hn sigma
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hkzero
    apply hsigma
    apply orderOf_eq_one_iff.mp
    rw [horder, hkzero, pow_zero]
  exact ⟨k, hk, hkv, horder⟩

end KummerTheory

end

end
