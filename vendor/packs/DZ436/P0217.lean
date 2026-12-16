-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import DZ436.P0090
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import DZ436.P0193
public import DZ436.P0133
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AsSubring
public import DZ436.P0017
public import DZ436.P0061
public import DZ436.P0130
public import DZ436.P0080
public import DZ436.P0073
public import DZ436.P0200
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import DZ436.P0184
public import DZ436.P0216
public import DZ436.P0189
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.OrdinaryRayClassModulus
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup
public import Mathlib.RingTheory.ClassGroup.Basic
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeFractionalIdeal
public import DZ436.P0171
public import DZ436.P0204
public import DZ436.P0212
public import DZ436.P0112
public import DZ436.P0181
public import DZ436.P0152
public import DZ436.P0207
public import DZ436.P0187

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.RationalPrime
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Rational prime ideals

This file identifies the height-one ideal of `ℤ` attached to a positive
rational prime with its usual principal ideal.
-/

noncomputable section

namespace AlgebraicNumberTheory.Ramification

/-- The height-one ideal of `ℤ` corresponding to a positive rational prime. -/
abbrev rationalPrimeIdeal (p : Nat.Primes) : Ideal ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv.symm p).asIdeal

/-- The height-one ideal represented by a positive rational prime is its
usual principal ideal. -/
theorem rationalPrimeIdeal_eq_span (p : Nat.Primes) :
    rationalPrimeIdeal p = Ideal.span {(p.1 : ℤ)} := by
  let v : IsDedekindDomain.HeightOneSpectrum ℤ :=
    Rat.HeightOneSpectrum.primesEquiv.symm p
  have hgen : Rat.HeightOneSpectrum.natGenerator v = p.1 := by
    have h := congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply p)
    exact h
  have he : Rat.IsIntegralClosure.intEquiv ℤ = RingEquiv.refl ℤ := by
    ext z
    simp
  change v.asIdeal = Ideal.span {(p.1 : ℤ)}
  symm
  calc
    Ideal.span {(p.1 : ℤ)} =
        Ideal.span
          {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} := by rw [hgen]
    _ = v.asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ) :=
      Rat.HeightOneSpectrum.span_natGenerator v
    _ = v.asIdeal := by
      rw [he]
      change v.asIdeal.map (RingHom.id ℤ) = v.asIdeal
      exact Ideal.map_id _

end AlgebraicNumberTheory.Ramification

end

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.Dedekind.ChosenInertiaCoverage
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Global cyclotomic inertia argument: coverage by finitely many chosen inertia groups

For an abelian Galois extension of `ℚ`, all primes above one rational prime
have the same inertia group: primes above the same rational prime are conjugate, and conjugation is
trivial in an abelian group.  Consequently, if the extension is unramified
outside a finite set `S`, one chosen prime above each member of `S` supplies
all nontrivial inertia groups.
-/

noncomputable section

namespace HilbertRamification.Dedekind

open NumberField
open scoped NumberField
open AlgebraicNumberTheory.Ramification

attribute [local instance] Ideal.Quotient.field

/-- In an abelian Galois extension, primes above the same base prime have
equal inertia groups. -/
theorem inertiaGroup_eq_of_liesOver_of_commGroup
    {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommGroup G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (p : Ideal A) (P Q : Ideal B)
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p] :
    inertiaGroup P G = inertiaGroup Q G := by
  obtain ⟨σ, rfl⟩ :=
    exists_smul_eq_of_isGaloisGroup (A := A) (B := B) p P Q G
  ext τ
  rw [mem_inertiaGroup_smul_iff]
  simp [mul_comm]

variable {G M : Type*}
variable [CommGroup G]
variable [Field M] [NumberField M]
variable [MulSemiringAction G M]
variable [IsGaloisGroup G ℚ M]

/-- The global cyclotomic inertia argument, chosen-prime inertia coverage.

Let `S` be a finite set of rational primes and choose one prime of `M` above
each rational prime.  If every finite prime whose contraction is outside `S`
is unramified over `ℤ`, then every finite-prime inertia group is contained in
the supremum of the inertia groups at the chosen primes in `S`.

The choice is represented by an element of `Ideal.primesOver`, so its
primality and lies-over property are concrete data rather than assumptions. -/
theorem inertiaGroup_le_finsetSup_chosen_of_unramified_outside
    (S : Finset Nat.Primes)
    (chosen : ∀ p : Nat.Primes,
      Ideal.primesOver (rationalPrimeIdeal p) (𝓞 M))
    (hunramifiedOutside :
      ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.IsMaximal],
        (¬ ∃ p ∈ S, rationalPrimeIdeal p = Q.under ℤ) →
          Algebra.IsUnramifiedAt ℤ Q) :
    ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.IsMaximal],
      inertiaGroup Q G ≤
        S.sup (fun p => inertiaGroup (chosen p).1 G) := by
  let : Finite G := IsGaloisGroup.finite G ℚ M
  intro Q _ _
  let q : Ideal ℤ := Q.under ℤ
  let : Q.LiesOver q := ⟨rfl⟩
  by_cases hqS : ∃ p ∈ S, rationalPrimeIdeal p = q
  · obtain ⟨p, hpS, hpq⟩ := hqS
    let P : Ideal (𝓞 M) := (chosen p).1
    let : P.IsPrime := (chosen p).2.1
    let : P.LiesOver (rationalPrimeIdeal p) := (chosen p).2.2
    let : Q.LiesOver (rationalPrimeIdeal p) := ⟨hpq⟩
    have hIQ : inertiaGroup Q G = inertiaGroup P G :=
      (inertiaGroup_eq_of_liesOver_of_commGroup
        (rationalPrimeIdeal p) P Q).symm
    rw [hIQ]
    exact Finset.le_sup
      (f := fun r => inertiaGroup (chosen r).1 G) hpS
  · have hunramified : Algebra.IsUnramifiedAt ℤ Q :=
      hunramifiedOutside Q hqS
    let : Algebra.IsUnramifiedAt ℤ Q := hunramified
    have hunramified_ringOfIntegers :
        Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
      Algebra.IsUnramifiedAt.of_restrictScalars ℤ Q
    let : Finite
        ((𝓞 ℚ) ⧸ basePrime (K := ℚ) Q) :=
      inferInstance
    let : PerfectField
        ((𝓞 ℚ) ⧸ basePrime (K := ℚ) Q) :=
      PerfectField.ofFinite
    let : Algebra.IsSeparable
        ((𝓞 ℚ) ⧸ basePrime (K := ℚ) Q) ((𝓞 M) ⧸ Q) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    have hbot : inertiaGroup Q G = ⊥ :=
      (inertiaGroup_eq_bot_iff_isUnramifiedAt
        (K := ℚ) (L := M) (G := G) (P := Q)).2
        hunramified_ringOfIntegers
    rw [hbot]
    exact bot_le

end HilbertRamification.Dedekind

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.UnramifiedCompositumSupport
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Ramification support of the auxiliary compositum

Let `S` be the finite set of rational primes ramified in `L`, let
`n = ∏ p∈S, p ^ e_p`, and put `M = L(μ_n)`.  This file proves the
global ramification assertion used in the inertia count: every finite prime
of `M` outside `S` is unramified over `ℤ`.

The two factors are unramified outside `S` for different reasons.  For `L`
this is the definition of `S`; for the cyclotomic factor it is the standard
formula saying that a rational prime not dividing the conductor has
ramification index one.  An inertia automorphism of the compositum restricts
to inertia automorphisms of both factors.  Since the factors generate the
compositum, triviality of both restrictions implies triviality of the
original inertia automorphism.
-/

noncomputable section

namespace KroneckerWeber

open NumberField
open HilbertRamification.Dedekind
open AlgebraicNumberTheory.Ramification
open scoped NumberField

attribute [local instance] Ideal.Quotient.field

section ConductorSupport

variable (L : Type) [Field L] [NumberField L] [IsAbelianGalois ℚ L]

/-- A rational prime outside `S` does not divide the conductor candidate,
whose prime-power factors are supported exactly on `S`. -/
theorem kroneckerWeber_prime_not_dvd_conductorCandidate
    (p : Nat.Primes)
    (hp : p ∉ kroneckerWeberRamifiedPrimes (L := L)) :
    ¬ p.1 ∣ kroneckerWeberConductorCandidate (L := L) := by
  classical
  apply p.2.coprime_iff_not_dvd.mp
  rw [kroneckerWeberConductorCandidate,
    Nat.coprime_prod_right_iff]
  intro q hq
  apply Nat.Coprime.pow_right
  exact (Nat.coprime_primes p.2 q.2).2
    (Subtype.coe_ne_coe.mpr fun hpq => hp (hpq ▸ hq))

end ConductorSupport

section FactorRamification

variable (L : Type) [Field L] [NumberField L] [IsAbelianGalois ℚ L]

omit [IsAbelianGalois ℚ L] in
/-- The copy of `L` in any isomorphic realization has ramification index
one above a rational prime outside the defining support `S`. -/
theorem kroneckerWeber_leftFactor_ramificationIdx_eq_one
    {A : Type*} [Field A] [NumberField A]
    (eLA : L ≃ₐ[ℚ] A)
    (p : Nat.Primes)
    (hpS : p ∉ kroneckerWeberRamifiedPrimes (L := L))
    (PA : Ideal (𝓞 A)) [PA.IsPrime]
    [PA.LiesOver (rationalPrimeIdeal p)] :
    PA.ramificationIdx ℤ = 1 := by
  let eLAₒ : (𝓞 L) ≃ₐ[ℤ] (𝓞 A) :=
    (RingOfIntegers.mapAlgEquiv eLA).restrictScalars ℤ
  let PL : Ideal (𝓞 L) := PA.comap eLAₒ
  let : PL.LiesOver (rationalPrimeIdeal p) :=
    Ideal.comap_liesOver PA (rationalPrimeIdeal p) eLAₒ
  have hp0 : rationalPrimeIdeal p ≠ ⊥ :=
    (Rat.HeightOneSpectrum.primesEquiv.symm p).ne_bot
  have hPL0 : PL ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot hp0 PL
  have hPLunramified : Algebra.IsUnramifiedAt ℤ PL := by
    by_contra hram
    apply hpS
    apply (mem_kroneckerWeberRamifiedPrimes_iff
      (L := L) p).2
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
      ⟨PL, inferInstance, hPL0⟩
    exact ⟨w, inferInstance, hram⟩
  have hPLramification :
      PL.ramificationIdx ℤ = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr hPLunramified
  calc
    PA.ramificationIdx ℤ =
        (rationalPrimeIdeal p).ramificationIdx' PA :=
      (Ideal.ramificationIdx'_eq_ramificationIdx
        (rationalPrimeIdeal p) PA hp0).symm
    _ = (rationalPrimeIdeal p).ramificationIdx' PL :=
      (Ideal.ramificationIdx'_comap_eq
        (rationalPrimeIdeal p) eLAₒ PA).symm
    _ = PL.ramificationIdx ℤ :=
      Ideal.ramificationIdx'_eq_ramificationIdx
        (rationalPrimeIdeal p) PL hp0
    _ = 1 := hPLramification

/-- The conductor cyclotomic factor has ramification index one outside
`S`, since primes outside `S` do not divide the conductor candidate. -/
theorem kroneckerWeber_cyclotomicFactor_ramificationIdx_eq_one
    {B : Type*} [Field B] [NumberField B]
    (eCB :
      CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ
        ≃ₐ[ℚ] B)
    (p : Nat.Primes)
    (hpS : p ∉ kroneckerWeberRamifiedPrimes (L := L))
    (PB : Ideal (𝓞 B)) [PB.IsPrime]
    [PB.LiesOver (rationalPrimeIdeal p)] :
    PB.ramificationIdx ℤ = 1 := by
  let C : Type :=
    CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ
  let : IsCyclotomicExtension
      {kroneckerWeberConductorCandidate (L := L)} ℚ C := by
    dsimp only [C]
    exact CyclotomicField.isCyclotomicExtension
      (kroneckerWeberConductorCandidate (L := L)) ℚ
  let eCBₒ : (𝓞 C) ≃ₐ[ℤ] (𝓞 B) :=
    (RingOfIntegers.mapAlgEquiv eCB).restrictScalars ℤ
  let PC : Ideal (𝓞 C) := PB.comap eCBₒ
  let : PC.LiesOver (rationalPrimeIdeal p) :=
    Ideal.comap_liesOver PB (rationalPrimeIdeal p) eCBₒ
  let : Fact (Nat.Prime p.1) := ⟨p.2⟩
  let : PC.LiesOver (Ideal.span {(p.1 : ℤ)}) := by
    rw [← rationalPrimeIdeal_eq_span p]
    infer_instance
  have hpndvd :
      ¬ p.1 ∣ kroneckerWeberConductorCandidate (L := L) :=
    kroneckerWeber_prime_not_dvd_conductorCandidate (L := L) p hpS
  have hp0 : rationalPrimeIdeal p ≠ ⊥ :=
    (Rat.HeightOneSpectrum.primesEquiv.symm p).ne_bot
  have hPCramification :
      PC.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
      p.1 C PC hpndvd
  calc
    PB.ramificationIdx ℤ =
        (rationalPrimeIdeal p).ramificationIdx' PB :=
      (Ideal.ramificationIdx'_eq_ramificationIdx
        (rationalPrimeIdeal p) PB hp0).symm
    _ = (rationalPrimeIdeal p).ramificationIdx' PC :=
      (Ideal.ramificationIdx'_comap_eq
        (rationalPrimeIdeal p) eCBₒ PB).symm
    _ = PC.ramificationIdx ℤ :=
      Ideal.ramificationIdx'_eq_ramificationIdx
        (rationalPrimeIdeal p) PC hp0
    _ = 1 := hPCramification

end FactorRamification

section CompositumSupport

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- Ramification support of a realization of the auxiliary compositum.  If
the copies of `L` and the conductor cyclotomic field generate
`M`, every finite prime of `M` outside the ramification support of `L` is
unramified over `ℤ`. -/
theorem kroneckerWeberCompositum_isUnramifiedAt_of_not_mem
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (A B : IntermediateField ℚ M) [Normal ℚ A] [Normal ℚ B]
    (eLA : L ≃ₐ[ℚ] A)
    (eCB :
      CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ
        ≃ₐ[ℚ] B)
    (hsup : A ⊔ B = ⊤)
    (Q : Ideal (𝓞 M))
    [Q.IsPrime] [Q.IsMaximal]
    (hQoutside :
      ¬ ∃ p ∈ kroneckerWeberRamifiedPrimes (L := L),
        rationalPrimeIdeal p = Q.under ℤ) :
    Algebra.IsUnramifiedAt ℤ Q := by
  classical
  let q : Ideal ℤ := Q.under ℤ
  have hQ0 : Q ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := Q) inferInstance (RingOfIntegers.not_isField M)
  let : q.IsPrime := inferInstance
  have hq0 : q ≠ ⊥ :=
    Ideal.under_ne_bot ℤ hQ0
  let v : IsDedekindDomain.HeightOneSpectrum ℤ :=
    ⟨q, inferInstance, hq0⟩
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have hpq : rationalPrimeIdeal p = q := by
    change
      (Rat.HeightOneSpectrum.primesEquiv.symm p).asIdeal = v.asIdeal
    rw [Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply]
  have hpS : p ∉ kroneckerWeberRamifiedPrimes (L := L) := by
    intro hp
    exact hQoutside ⟨p, hp, hpq⟩

  let : Q.LiesOver (rationalPrimeIdeal p) := ⟨hpq⟩
  have hp0 : rationalPrimeIdeal p ≠ ⊥ :=
    (Rat.HeightOneSpectrum.primesEquiv.symm p).ne_bot

  let PA : Ideal (𝓞 A) := Q.under (𝓞 A)
  let PB : Ideal (𝓞 B) := Q.under (𝓞 B)
  let : Q.LiesOver PA := ⟨rfl⟩
  let : Q.LiesOver PB := ⟨rfl⟩
  let : PA.LiesOver (rationalPrimeIdeal p) :=
    Ideal.LiesOver.tower_bot Q PA (rationalPrimeIdeal p)
  let : PB.LiesOver (rationalPrimeIdeal p) :=
    Ideal.LiesOver.tower_bot Q PB (rationalPrimeIdeal p)
  have hPA0 : PA ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot hp0 PA
  have hPB0 : PB ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot hp0 PB
  let : PA.IsMaximal :=
    (inferInstance : PA.IsPrime).isMaximal hPA0
  let : PB.IsMaximal :=
    (inferInstance : PB.IsPrime).isMaximal hPB0

  have hPAramification :
      PA.ramificationIdx ℤ = 1 :=
    kroneckerWeber_leftFactor_ramificationIdx_eq_one
      (L := L) eLA p hpS PA
  have hPBramification :
      PB.ramificationIdx ℤ = 1 :=
    kroneckerWeber_cyclotomicFactor_ramificationIdx_eq_one
      (L := L) eCB p hpS PB

  let aAlg : Algebra ℚ A := inferInstance
  let hANormal : @Normal ℚ A _ _ aAlg := inferInstance
  let hAAlg : Algebra ℚ A := A.algebra'
  have hAAlg_eq : aAlg = hAAlg := Subsingleton.elim _ _
  cases hAAlg_eq
  let : Normal ℚ A := hANormal
  let bAlg : Algebra ℚ B := inferInstance
  let hBNormal : @Normal ℚ B _ _ bAlg := inferInstance
  let hBAlg : Algebra ℚ B := B.algebra'
  have hBAlg_eq : bAlg = hBAlg := Subsingleton.elim _ _
  cases hBAlg_eq
  let : Normal ℚ B := hBNormal
  let hAGalois : IsGalois ℚ A :=
    isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let hBGalois : IsGalois ℚ B :=
    isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hIA : inertiaGroup PA Gal(A/ℚ) = ⊥ :=
    @inertiaGroup_eq_bot_of_ramificationIdx_eq_one_int A _ _ hAGalois
      (rationalPrimeIdeal p) PA _ _ _ _ hp0 hPAramification
  have hIB : inertiaGroup PB Gal(B/ℚ) = ⊥ :=
    @inertiaGroup_eq_bot_of_ramificationIdx_eq_one_int B _ _ hBGalois
      (rationalPrimeIdeal p) PB _ _ _ _ hp0 hPBramification

  have hIM : inertiaGroup Q Gal(M/ℚ) = ⊥ :=
    inertiaGroup_eq_bot_of_restrictNormal_of_sup_eq_top
      A B Q hsup (by simpa only [PA] using hIA)
      (by simpa only [PB] using hIB)
  exact isUnramifiedAt_int_of_inertiaGroup_eq_bot Q hIM

end CompositumSupport

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.Dedekind.PadicValuationInertia
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# The global valuation/prime-ideal bridge in the global cyclotomic inertia argument

An extension `w` of the rational `p`-adic absolute value determines a
valuation subring of a number field `M`.  This file synchronizes that
valuation subring with a concrete prime ideal of `𝓞 M`, proves that the
prime lies over `(p)`, and identifies the valuation subring with the
localization of `𝓞 M` at that prime.

The final comparison sends ideal-theoretic inertia injectively to the
valuation-subring inertia group.  Thus the local cardinality bound furnished
by the localization and decomposition comparison applies to the chosen global prime without an extra compatibility
hypothesis.
-/

noncomputable section

namespace HilbertRamification.Dedekind

open NumberField
open AlgebraicNumberTheory.Valuations
open AlgebraicNumberTheory.Ramification
open scoped NumberField

variable (p : ℕ) [Fact p.Prime]
variable (M : Type) [Field M] [NumberField M] [IsAbelianGalois ℚ M]

/-- The localization of a Dedekind domain at a nonzero prime, realized
inside its fraction field as a valuation subring.  This construction belongs
to the ideal/localization bridge; it is kept private here until that bridge
is factored into prime-decomposition theory. -/
def dedekindAtPrimeValuationSubring
    (B : Type*) [CommRing B] [IsDedekindDomain B]
    {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
    (P : Ideal B) [P.IsPrime] (hP : P ≠ ⊥) :
    _root_.ValuationSubring L := by
  let S := Localization.subalgebra L P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  letI : IsLocalization P.primeCompl S := by
    dsimp [S]
    infer_instance
  letI : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      B hP S
  refine _root_.ValuationSubring.ofSubring S.toSubring ?_
  intro x
  obtain ⟨a, ha | ha⟩ :=
    (ValuationRing.isFractionRing_iff.mp
      (inferInstance : IsFractionRing S L)).1 x
  · left
    rw [ha]
    exact a.property
  · right
    rw [ha]
    exact a.property

/-- The valuation-subring realization of a Dedekind localization carries its
canonical algebra structure over the original domain. -/
noncomputable instance dedekindAtPrimeValuationSubringAlgebra
    (B : Type*) [CommRing B] [IsDedekindDomain B]
    {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
    (P : Ideal B) [P.IsPrime] (hP : P ≠ ⊥) :
    Algebra B (dedekindAtPrimeValuationSubring B (L := L) P hP) := by
  change Algebra B
    (Localization.subalgebra L P.primeCompl
      P.primeCompl_le_nonZeroDivisors)
  infer_instance

/-- The valuation-subring realization is the localization away from the
chosen prime. -/
instance dedekindAtPrimeValuationSubringIsLocalization
    (B : Type*) [CommRing B] [IsDedekindDomain B]
    {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
    (P : Ideal B) [P.IsPrime] (hP : P ≠ ⊥) :
    IsLocalization P.primeCompl
      (dedekindAtPrimeValuationSubring B (L := L) P hP) := by
  change IsLocalization P.primeCompl
    (Localization.subalgebra L P.primeCompl
      P.primeCompl_le_nonZeroDivisors)
  infer_instance

/-- A Dedekind localization realized as a valuation subring is again a
Dedekind domain. -/
instance dedekindAtPrimeValuationSubringIsDedekindDomain
    (B : Type*) [CommRing B] [IsDedekindDomain B]
    {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
    (P : Ideal B) [P.IsPrime] (hP : P ≠ ⊥) :
    IsDedekindDomain
      (dedekindAtPrimeValuationSubring B (L := L) P hP) :=
  IsLocalization.AtPrime.isDedekindDomain B P
    (dedekindAtPrimeValuationSubring B (L := L) P hP)

/-- The valuation-subring realization of a nonzero Dedekind localization has
Krull dimension at most one. -/
instance dedekindAtPrimeValuationSubringKrullDimLE
    (B : Type*) [CommRing B] [IsDedekindDomain B]
    {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
    (P : Ideal B) [P.IsPrime] (hP : P ≠ ⊥) :
    Ring.KrullDimLE 1
      (dedekindAtPrimeValuationSubring B (L := L) P hP) :=
  Ring.KrullDimLE.mk₁' (fun _ a _ => IsPrime.to_maximal_ideal a)

/-- The nonarchimedean extension valuation ring attached to a global
extension of the rational `p`-adic absolute value. -/
abbrev globalPadicExtensionValuationSubring
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    _root_.ValuationSubring M :=
  HilbertRamification.absoluteValueExtensionValuationSubring
    (Rat.AbsoluteValue.padic p) w
    (HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
      (Rat.AbsoluteValue.padic p) w
      (rationalPadicAbsoluteValue_nonarchimedean p))

omit [IsAbelianGalois ℚ M] in
/-- Every algebraic integer belongs to the valuation ring defined by `w`.
This is the integrally-closed valuation-ring argument, rather than an
additional boundedness assumption on algebraic integers. -/
theorem ringOfIntegers_mem_globalPadicExtensionValuationSubring
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (x : 𝓞 M) :
    (x : M) ∈ globalPadicExtensionValuationSubring p M w := by
  let A := globalPadicExtensionValuationSubring p M w
  change (x : M) ∈ A
  rw [← A.valuationSubring_valuation]
  exact Valuation.Integers.mem_of_integral
    (Valuation.valuationSubring.integers (v := A.valuation))
    (IsIntegral.tower_top
      (A := A.valuation.valuationSubring) x.property)

/-- The canonical inclusion `𝓞 M → A_w`. -/
def globalPadicRingOfIntegersToExtensionValuationSubring
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    𝓞 M →+* globalPadicExtensionValuationSubring p M w :=
  RingHom.codRestrict (algebraMap (𝓞 M) M)
    (globalPadicExtensionValuationSubring p M w).toSubring
    (ringOfIntegers_mem_globalPadicExtensionValuationSubring p M w)

omit [IsAbelianGalois ℚ M] in
/-- The canonical map from `𝓞 M` to the extension valuation ring agrees with
the usual inclusion into `M`. -/
@[simp] theorem globalPadicRingOfIntegersToExtensionValuationSubring_coe
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (x : 𝓞 M) :
    ((globalPadicRingOfIntegersToExtensionValuationSubring p M w x :
        globalPadicExtensionValuationSubring p M w) : M) = (x : M) :=
  rfl

/-- The prime ideal of `𝓞 M` which is the center of `w`. -/
def globalPadicPrimeIdeal
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    Ideal (𝓞 M) :=
  (IsLocalRing.maximalIdeal
      (globalPadicExtensionValuationSubring p M w)).comap
    (globalPadicRingOfIntegersToExtensionValuationSubring p M w)

omit [IsAbelianGalois ℚ M] in
/-- Membership in the synchronized prime is the strict `w`-adic
inequality. -/
theorem mem_globalPadicPrimeIdeal_iff
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (x : 𝓞 M) :
    x ∈ globalPadicPrimeIdeal p M w ↔ w.1 (x : M) < 1 := by
  let A := globalPadicExtensionValuationSubring p M w
  let f := globalPadicRingOfIntegersToExtensionValuationSubring p M w
  change f x ∈ IsLocalRing.maximalIdeal A ↔ w.1 (x : M) < 1
  simpa [A, f] using
    (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
      w.1
      (HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
        (Rat.AbsoluteValue.padic p) w
        (rationalPadicAbsoluteValue_nonarchimedean p))
      (f x))

omit [IsAbelianGalois ℚ M] in
/-- The center of a valuation ring is prime. -/
theorem globalPadicPrimeIdeal_isPrime
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    (globalPadicPrimeIdeal p M w).IsPrime := by
  unfold globalPadicPrimeIdeal
  exact Ideal.comap_isPrime _ _

omit [IsAbelianGalois ℚ M] in
/-- On rational integers, membership in the center is divisibility by `p`. -/
theorem int_mem_globalPadicPrimeIdeal_under_iff
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (z : ℤ) :
    algebraMap ℤ (𝓞 M) z ∈ globalPadicPrimeIdeal p M w ↔
      (p : ℤ) ∣ z := by
  rw [mem_globalPadicPrimeIdeal_iff]
  have hz :
      ((algebraMap ℤ (𝓞 M) z : 𝓞 M) : M) =
        algebraMap ℚ M (z : ℚ) := by
    simp
  rw [hz, w.2]
  change (((padicNorm p (z : ℚ) : ℚ) : ℝ) < 1) ↔ (p : ℤ) ∣ z
  exact_mod_cast padicNorm.int_lt_one_iff (p := p) z

omit [IsAbelianGalois ℚ M] in
/-- The contraction of the synchronized prime to `ℤ` is the usual
principal ideal `(p)`. -/
theorem globalPadicPrimeIdeal_under_eq_span
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    (globalPadicPrimeIdeal p M w).under ℤ =
      Ideal.span ({(p : ℤ)} : Set ℤ) := by
  ext z
  change algebraMap ℤ (𝓞 M) z ∈ globalPadicPrimeIdeal p M w ↔ _
  rw [int_mem_globalPadicPrimeIdeal_under_iff, Ideal.mem_span_singleton]

omit [IsAbelianGalois ℚ M] in
/-- The synchronized prime lies over the rational height-one prime `p`. -/
theorem globalPadicPrimeIdeal_liesOver
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    (globalPadicPrimeIdeal p M w).LiesOver
      (rationalPrimeIdeal (⟨p, Fact.out⟩ : Nat.Primes)) := by
  constructor
  exact
    (rationalPrimeIdeal_eq_span (⟨p, Fact.out⟩ : Nat.Primes)).trans
      (globalPadicPrimeIdeal_under_eq_span p M w).symm

omit [IsAbelianGalois ℚ M] in
/-- The synchronized prime is nonzero. -/
theorem globalPadicPrimeIdeal_ne_bot
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    globalPadicPrimeIdeal p M w ≠ ⊥ := by
  let : (globalPadicPrimeIdeal p M w).LiesOver
      (rationalPrimeIdeal (⟨p, Fact.out⟩ : Nat.Primes)) :=
    globalPadicPrimeIdeal_liesOver p M w
  apply Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := rationalPrimeIdeal (⟨p, Fact.out⟩ : Nat.Primes))
  exact (Rat.HeightOneSpectrum.primesEquiv.symm
    (⟨p, Fact.out⟩ : Nat.Primes)).ne_bot

omit [IsAbelianGalois ℚ M] in
/-- In the Dedekind ring `𝓞 M`, the synchronized nonzero prime is maximal. -/
theorem globalPadicPrimeIdeal_isMaximal
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    (globalPadicPrimeIdeal p M w).IsMaximal :=
  (globalPadicPrimeIdeal_isPrime p M w).isMaximal
    (globalPadicPrimeIdeal_ne_bot p M w)

/-- The center of a global `p`-adic place is a prime ideal. -/
instance instIsPrimeGlobalPadicPrimeIdeal
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    (globalPadicPrimeIdeal p M w).IsPrime :=
  globalPadicPrimeIdeal_isPrime p M w

/-- The center of a global `p`-adic place is a maximal ideal. -/
instance instIsMaximalGlobalPadicPrimeIdeal
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    (globalPadicPrimeIdeal p M w).IsMaximal :=
  globalPadicPrimeIdeal_isMaximal p M w

/-- The center of a global `p`-adic place lies over the rational prime
ideal generated by `p`. -/
instance instLiesOverGlobalPadicPrimeIdeal
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    (globalPadicPrimeIdeal p M w).LiesOver
      (rationalPrimeIdeal ⟨p, Fact.out⟩) :=
  globalPadicPrimeIdeal_liesOver p M w

/-- The height-one prime of `𝓞 M` centered at `w`. -/
def globalPadicPrimeHeightOneSpectrum
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 M) :=
  ⟨globalPadicPrimeIdeal p M w,
    globalPadicPrimeIdeal_isPrime p M w,
    globalPadicPrimeIdeal_ne_bot p M w⟩

/-- The ordinary localization of `𝓞 M` at the prime centered at `w`, viewed
as a valuation subring of `M`. -/
abbrev globalPadicPrimeLocalizationValuationSubring
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    _root_.ValuationSubring M :=
  dedekindAtPrimeValuationSubring (𝓞 M) (L := M)
    (globalPadicPrimeIdeal p M w)
    (globalPadicPrimeIdeal_ne_bot p M w)

omit [IsAbelianGalois ℚ M] in
/-- The valuation ring defined by the absolute value `w` is exactly the
ordinary localization of `𝓞 M` at its center. -/
theorem globalPadicPrime_localizationValuationSubring_eq
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    globalPadicPrimeLocalizationValuationSubring p M w =
      globalPadicExtensionValuationSubring p M w := by
  let P := globalPadicPrimeIdeal p M w
  let V := dedekindAtPrimeValuationSubring (𝓞 M) (L := M) P
    (globalPadicPrimeIdeal_ne_bot p M w)
  let A := globalPadicExtensionValuationSubring p M w
  change V = A
  have hVA : V ≤ A := by
    rintro x ⟨a, s, hs, rfl⟩
    have hs0 : s ≠ 0 := by
      intro hsZero
      apply hs
      simp [hsZero]
    have hsM0 : (s : M) ≠ 0 := by
      simpa only [map_zero] using
        (IsFractionRing.injective (𝓞 M) M).ne hs0
    have hmk :
        IsLocalization.mk' M a
            ⟨s, P.primeCompl_le_nonZeroDivisors hs⟩ =
          (a : M) / (s : M) := by
      apply (mul_right_cancel₀ hsM0)
      rw [IsLocalization.mk'_spec]
      exact (div_mul_cancel₀ _ hsM0).symm
    have haA : (a : M) ∈ A :=
      ringOfIntegers_mem_globalPadicExtensionValuationSubring p M w a
    have hsA : (s : M) ∈ A :=
      ringOfIntegers_mem_globalPadicExtensionValuationSubring p M w s
    have haLe : w.1 (a : M) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        w.1
        (HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
          (Rat.AbsoluteValue.padic p) w
          (rationalPadicAbsoluteValue_nonarchimedean p))
        (a : M)).mp haA
    have hsLe : w.1 (s : M) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        w.1
        (HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
          (Rat.AbsoluteValue.padic p) w
          (rationalPadicAbsoluteValue_nonarchimedean p))
        (s : M)).mp hsA
    have hsNotLt : ¬w.1 (s : M) < 1 := by
      intro hlt
      apply hs
      exact (mem_globalPadicPrimeIdeal_iff p M w s).mpr hlt
    have hsEq : w.1 (s : M) = 1 :=
      le_antisymm hsLe (not_lt.mp hsNotLt)
    rw [mem_absoluteValueValuationSubring_iff]
    rw [hmk, map_div₀, hsEq, div_one]
    exact haLe
  apply
    (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_eq_of_le_of_mem_maximalIdeal_iff
      V A hVA ?_).symm
  intro x
  rcases x.property with ⟨a, s, hs, hx⟩
  have hs0 : s ≠ 0 := by
    intro hsZero
    apply hs
    simp [hsZero]
  have hsM0 : (s : M) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective (𝓞 M) M).ne hs0
  have hmk :
      IsLocalization.mk' M a
          ⟨s, P.primeCompl_le_nonZeroDivisors hs⟩ =
        (a : M) / (s : M) := by
    apply (mul_right_cancel₀ hsM0)
    rw [IsLocalization.mk'_spec]
    exact (div_mul_cancel₀ _ hsM0).symm
  have hsA : (s : M) ∈ A :=
    ringOfIntegers_mem_globalPadicExtensionValuationSubring p M w s
  have hsLe : w.1 (s : M) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      w.1
      (HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
        (Rat.AbsoluteValue.padic p) w
        (rationalPadicAbsoluteValue_nonarchimedean p))
      (s : M)).mp hsA
  have hsNotLt : ¬w.1 (s : M) < 1 := by
    intro hlt
    apply hs
    exact (mem_globalPadicPrimeIdeal_iff p M w s).mpr hlt
  have hsEq : w.1 (s : M) = 1 :=
    le_antisymm hsLe (not_lt.mp hsNotLt)
  have hxmk : x = IsLocalization.mk' V a ⟨s, hs⟩ := by
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    apply V.subtype_injective
    change (x : M) * (s : M) = (a : M)
    rw [hx]
    simp [hsM0]
  have hright :
      x ∈ IsLocalRing.maximalIdeal V ↔ a ∈ P := by
    rw [hxmk]
    exact IsLocalization.AtPrime.mk'_mem_maximal_iff V P a ⟨s, hs⟩
  rw [hright]
  have hleft :
      V.inclusion A hVA x ∈ IsLocalRing.maximalIdeal A ↔
        w.1 (x : M) < 1 := by
    have hcoe :
        ((V.inclusion A hVA x : A) : M) = (x : M) := rfl
    simpa [A, hcoe] using
      (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
        w.1
        (HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
          (Rat.AbsoluteValue.padic p) w
          (rationalPadicAbsoluteValue_nonarchimedean p))
        (V.inclusion A hVA x))
  rw [hleft, hx, hmk, map_div₀, hsEq, div_one]
  exact (mem_globalPadicPrimeIdeal_iff p M w a).symm

/-! ## Comparison of ideal inertia with valuation inertia -/

omit [IsAbelianGalois ℚ M] in
private theorem globalPadicPrimeCompl_smul_of_mem_inertia
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (sigma : HilbertRamification.Dedekind.inertiaGroup
      (globalPadicPrimeIdeal p M w) (M ≃ₐ[ℚ] M))
    {s : 𝓞 M}
    (hs : s ∈ (globalPadicPrimeIdeal p M w).primeCompl) :
    (sigma : M ≃ₐ[ℚ] M) • s ∈
      (globalPadicPrimeIdeal p M w).primeCompl := by
  intro hsigma
  apply hs
  have hdiff :
      (sigma : M ≃ₐ[ℚ] M) • s - s ∈
        globalPadicPrimeIdeal p M w := sigma.property s
  have hmem :=
    (globalPadicPrimeIdeal p M w).sub_mem hsigma hdiff
  simpa using hmem

omit [IsAbelianGalois ℚ M] in
/-- An ideal-inertia automorphism preserves the localization of `𝓞 M` at
the synchronized prime. -/
 theorem globalPadicIdealInertia_maps_localization
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (sigma : HilbertRamification.Dedekind.inertiaGroup
      (globalPadicPrimeIdeal p M w) (M ≃ₐ[ℚ] M))
    {x : M}
    (hx : x ∈
      globalPadicPrimeLocalizationValuationSubring p M w) :
    (sigma : M ≃ₐ[ℚ] M) x ∈
      globalPadicPrimeLocalizationValuationSubring p M w := by
  rcases hx with ⟨a, s, hs, rfl⟩
  have hs0 : s ≠ 0 := by
    intro hsZero
    apply hs
    simp [hsZero]
  have hsM0 : (s : M) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective (𝓞 M) M).ne hs0
  have hsigmaM0 :
      (sigma : M ≃ₐ[ℚ] M) (s : M) ≠ 0 := by
    simpa only [map_zero] using
      (sigma : M ≃ₐ[ℚ] M).injective.ne hsM0
  refine ⟨(sigma : M ≃ₐ[ℚ] M) • a,
    (sigma : M ≃ₐ[ℚ] M) • s,
    globalPadicPrimeCompl_smul_of_mem_inertia p M w sigma hs, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  rw [IsFractionRing.mk'_eq_div, map_div₀]
  exact div_mul_cancel₀ _ hsigmaM0

omit [IsAbelianGalois ℚ M] in
/-- Ideal inertia at the synchronized prime maps to the decomposition group
of its localization. -/
def globalPadicIdealInertiaToLocalizationDecomposition
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    HilbertRamification.Dedekind.inertiaGroup
        (globalPadicPrimeIdeal p M w) (M ≃ₐ[ℚ] M) →
      RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup ℚ
        (globalPadicPrimeLocalizationValuationSubring p M w) := by
  intro sigma
  let V := globalPadicPrimeLocalizationValuationSubring p M w
  refine ⟨(sigma : M ≃ₐ[ℚ] M), ?_⟩
  ext x
  rw [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · intro hx
    have h := globalPadicIdealInertia_maps_localization
      p M w sigma hx
    simpa [AlgEquiv.smul_def] using h
  · intro hx
    simpa [AlgEquiv.smul_def] using
      (globalPadicIdealInertia_maps_localization p M w sigma⁻¹ hx)

omit [IsAbelianGalois ℚ M] in
private theorem
    globalPadicIdealInertiaToLocalizationDecomposition_mem_maximalIdealInertia
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (sigma : HilbertRamification.Dedekind.inertiaGroup
      (globalPadicPrimeIdeal p M w) (M ≃ₐ[ℚ] M)) :
    globalPadicIdealInertiaToLocalizationDecomposition p M w sigma ∈
      (IsLocalRing.maximalIdeal
        (globalPadicPrimeLocalizationValuationSubring p M w)).toAddSubgroup.inertia
        (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup ℚ
          (globalPadicPrimeLocalizationValuationSubring p M w)) := by
  let P := globalPadicPrimeIdeal p M w
  let V := globalPadicPrimeLocalizationValuationSubring p M w
  let delta : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup ℚ V :=
    globalPadicIdealInertiaToLocalizationDecomposition p M w sigma
  intro x
  rcases x.property with ⟨a, s, hs, hx⟩
  have hs0 : s ≠ 0 := by
    intro hsZero
    apply hs
    simp [hsZero]
  have hdeltaA : (sigma : M ≃ₐ[ℚ] M) • a - a ∈ P :=
    sigma.property a
  have hdeltaS : (sigma : M ≃ₐ[ℚ] M) • s - s ∈ P :=
    sigma.property s
  have hsigma : (sigma : M ≃ₐ[ℚ] M) • s ∈ P.primeCompl :=
    globalPadicPrimeCompl_smul_of_mem_inertia p M w sigma hs
  have hsM0 : (s : M) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (𝓞 M) M).ne hs0
  have hsigmaM0 :
      (sigma : M ≃ₐ[ℚ] M) (s : M) ≠ 0 := by
    simpa only [map_zero] using
      (sigma : M ≃ₐ[ℚ] M).injective.ne hsM0
  have hxmk : x = IsLocalization.mk' V a ⟨s, hs⟩ := by
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    apply V.subtype_injective
    change (x : M) * (s : M) = (a : M)
    rw [hx]
    simp [hsM0]
  have hdeltaxmk : delta • x =
      IsLocalization.mk' V ((sigma : M ≃ₐ[ℚ] M) • a)
        ⟨(sigma : M ≃ₐ[ℚ] M) • s, hsigma⟩ := by
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    apply V.subtype_injective
    change
      (sigma : M ≃ₐ[ℚ] M) (x : M) *
          (((sigma : M ≃ₐ[ℚ] M) • s : 𝓞 M) : M) =
        (((sigma : M ≃ₐ[ℚ] M) • a : 𝓞 M) : M)
    rw [hx, IsFractionRing.mk'_eq_div, map_div₀]
    exact div_mul_cancel₀ _ hsigmaM0
  have hnum :
      (sigma : M ≃ₐ[ℚ] M) • a * s -
          a * ((sigma : M ≃ₐ[ℚ] M) • s) ∈ P := by
    have h := P.sub_mem
      (P.mul_mem_right s hdeltaA)
      (P.mul_mem_left a hdeltaS)
    convert h using 1; ring
  let den : P.primeCompl :=
    ⟨((sigma : M ≃ₐ[ℚ] M) • s) * s,
      P.primeCompl.mul_mem hsigma hs⟩
  have hfrac : IsLocalization.mk' V
        ((sigma : M ≃ₐ[ℚ] M) • a * s -
          a * ((sigma : M ≃ₐ[ℚ] M) • s)) den ∈
      IsLocalRing.maximalIdeal V :=
    (IsLocalization.AtPrime.mk'_mem_maximal_iff V P _ den).mpr hnum
  rw [hdeltaxmk, hxmk, ← IsLocalization.mk'_sub]
  exact hfrac

omit [IsAbelianGalois ℚ M] in
 theorem
    globalPadicIdealInertiaToLocalizationDecomposition_mem_inertia
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M)
    (sigma : HilbertRamification.Dedekind.inertiaGroup
      (globalPadicPrimeIdeal p M w) (M ≃ₐ[ℚ] M)) :
    globalPadicIdealInertiaToLocalizationDecomposition p M w sigma ∈
      RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ
        (globalPadicPrimeLocalizationValuationSubring p M w) := by
  let V := globalPadicPrimeLocalizationValuationSubring p M w
  let delta : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup ℚ V :=
    globalPadicIdealInertiaToLocalizationDecomposition p M w sigma
  rw [HilbertRamification.ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits]
  intro x
  change (((delta • x - x : V) : M) ∈ V.nonunits)
  exact V.coe_mem_nonunits_iff.mpr
    (globalPadicIdealInertiaToLocalizationDecomposition_mem_maximalIdealInertia
      p M w sigma x)

omit [IsAbelianGalois ℚ M] in
/-- The canonical localization map from global ideal inertia to valuation
inertia. -/
def globalPadicIdealInertiaToLocalizationInertia
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    HilbertRamification.Dedekind.inertiaGroup
        (globalPadicPrimeIdeal p M w) (M ≃ₐ[ℚ] M) →*
      RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ
        (globalPadicPrimeLocalizationValuationSubring p M w) where
  toFun sigma :=
    ⟨globalPadicIdealInertiaToLocalizationDecomposition p M w sigma,
      globalPadicIdealInertiaToLocalizationDecomposition_mem_inertia
        p M w sigma⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' _ _ := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

omit [IsAbelianGalois ℚ M] in
/-- The localization map is injective because it does not change the
underlying `ℚ`-automorphism of `M`. -/
theorem globalPadicIdealInertiaToLocalizationInertia_injective
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    Function.Injective
      (globalPadicIdealInertiaToLocalizationInertia p M w) := by
  intro sigma tau h
  have h1 := congrArg Subtype.val h
  have h2 := congrArg Subtype.val h1
  apply Subtype.ext
  exact h2

omit [IsAbelianGalois ℚ M] in
/-- The exact cardinal comparison needed in the global cyclotomic inertia argument: the ideal inertia group
at the synchronized prime is no larger than the localization and decomposition comparison valuation inertia
group attached to `w`. -/
theorem globalPadicPrimeIdeal_inertia_natCard_le_valuationInertia
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) M) :
    Nat.card
        (HilbertRamification.Dedekind.inertiaGroup
          (globalPadicPrimeIdeal p M w) (M ≃ₐ[ℚ] M)) ≤
      Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ
          (globalPadicExtensionValuationSubring p M w)) := by
  have h := Nat.card_le_card_of_injective
    (globalPadicIdealInertiaToLocalizationInertia p M w)
    (globalPadicIdealInertiaToLocalizationInertia_injective p M w)
  rw [globalPadicPrime_localizationValuationSubring_eq p M w] at h
  exact h

end HilbertRamification.Dedekind

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RationalRayPrimeClass
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Rational prime classes in rational ray class groups

For a prime `q` away from a rational modulus `(m)`, the normalized
one-place prime idèle represents the direct residue unit `q` in
`(ZMod m)ˣ`.  This is the ideal-theoretic arithmetic input needed to
compare rational ray reciprocity with the cyclotomic character.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

/-- The canonical rational ray-class identification, with the native
quotient topology on the idèle-class quotient and the finite discrete
topology on `(ZMod m)ˣ`.  Thus this is the topological form of the
rational ray-class computation, not only an abstract finite-group
isomorphism. -/
noncomputable def rationalRayClassGroupContinuousMulEquivZModUnits
    (m : ℕ) (hm : m ≠ 0) :
    RayClass.RayClassGroup (RayClass.rationalModulus m) ≃ₜ*
      (ZMod m)ˣ := by
  letI : DiscreteTopology
      (RayClass.RayClassGroup
        (RayClass.rationalModulus m)) :=
    QuotientGroup.discreteTopology
      (RayClass.isOpen_congruenceSubgroup
        (RayClass.rationalModulus m))
  exact
    { RayClass.rationalRayClassGroupEquivZModUnits m hm with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Forgetting topology from the canonical rational ray-class
identification recovers the standard residue-class equivalence
literally. -/
@[simp]
theorem rationalRayClassGroupContinuousMulEquivZModUnits_apply
    (m : ℕ) (hm : m ≠ 0)
    (c : RayClass.RayClassGroup
      (RayClass.rationalModulus m)) :
    rationalRayClassGroupContinuousMulEquivZModUnits m hm c =
      RayClass.rationalRayClassGroupEquivZModUnits m hm c := by
  rfl

/-- A rational prime not dividing `m` is outside the finite support of
the rational modulus `(m)`. -/
theorem rationalPrime_not_mem_rationalModulus_support
    (m : ℕ) (hm : m ≠ 0)
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    RayClass.rationalPrime q ∉
      (RayClass.rationalModulus m).finitePart.support := by
  intro hmem
  apply hq
  have hdiv :=
    (RayClass.mem_rationalFiniteModulus_support_iff
      hm (RayClass.rationalPrime q)).mp (by
        simpa only [RayClass.rationalModulus,
          RayClass.Modulus.finitePart_narrowOfFinite] using hmem)
  simpa only [RayClass.natGenerator_rationalPrime] using hdiv

/-- The height-one prime of `𝓞 ℚ` indexed by `q` is generated by the
integer `q`, transported through the canonical equivalence
`𝓞 ℚ ≃+* ℤ`. -/
theorem rationalPrime_asIdeal_eq_span_integerGenerator
    (q : Nat.Primes) :
    (RayClass.rationalPrime q).asIdeal =
      Ideal.span
        {Rat.ringOfIntegersEquiv.symm (q.1 : ℤ)} := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime q
  have hIntEquiv :
      Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) =
        Rat.ringOfIntegersEquiv := by
    ext x
    exact
      Rat.IsIntegralClosure.intEquiv_apply_eq_ringOfIntegersEquiv x
  have hspan :
      Ideal.span {(q.1 : ℤ)} =
        v.asIdeal.map Rat.ringOfIntegersEquiv := by
    simpa only [v, RayClass.natGenerator_rationalPrime,
      hIntEquiv] using
      Rat.HeightOneSpectrum.span_natGenerator v
  apply
    ((RingEquiv.idealComapOrderIso
      Rat.ringOfIntegersEquiv).symm).injective
  simp only [RingEquiv.idealComapOrderIso_symm_apply]
  calc
    (RayClass.rationalPrime q).asIdeal.map
          Rat.ringOfIntegersEquiv =
        Ideal.span {(q.1 : ℤ)} := by
      simpa only [v] using hspan.symm
    _ =
      (Ideal.span
          {Rat.ringOfIntegersEquiv.symm (q.1 : ℤ)}).map
            Rat.ringOfIntegersEquiv := by
      rw [Ideal.map_span, Set.image_singleton,
        Rat.ringOfIntegersEquiv.apply_symm_apply]

/-- The fractional prime ideal indexed by `q` is literally the
principal fractional ideal generated by the positive rational integer
`q`. -/
theorem rationalPrime_fractionalIdeal_eq_toPrincipalIdeal
    (q : Nat.Primes) :
    FractionalIdealGroup.prime (RayClass.rationalPrime q) =
      toPrincipalIdeal (𝓞 ℚ) ℚ
        (Units.mk0 (q.1 : ℚ)
          (by exact_mod_cast q.2.ne_zero)) := by
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  change
    ((RayClass.rationalPrime q).asIdeal :
        FractionalIdeal
          (nonZeroDivisors (𝓞 ℚ)) ℚ) =
      FractionalIdeal.spanSingleton
        (nonZeroDivisors (𝓞 ℚ)) (q.1 : ℚ)
  rw [rationalPrime_asIdeal_eq_span_integerGenerator,
    FractionalIdeal.coeIdeal_span_singleton]
  congr 1
  exact Rat.ringOfIntegersEquiv_symm_apply_coe (q.1 : ℤ)

/-- The rational prime ideal, regarded as prime to `(m)`, written using
its positive principal generator `q`. -/
noncomputable def rationalPrimePrincipalPrimeToModulusIdeal
    (m : ℕ) (hm : m ≠ 0)
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    RayClass.primeToModulusIdeals
      (RayClass.rationalModulus m) :=
  ⟨toPrincipalIdeal (𝓞 ℚ) ℚ
      (Units.mk0 (q.1 : ℚ)
        (by exact_mod_cast q.2.ne_zero)),
    RayClass.principalNat_mem_primeToModulusIdeals
      hm q.2.ne_zero
        (q.2.coprime_iff_not_dvd.mpr hq)⟩

/-- The canonical prime-to-modulus ideal at `q` agrees with the
principal ideal represented by the positive integer `q`. -/
theorem primeToModulusIdeal_rationalPrime_eq_principal
    (m : ℕ) (hm : m ≠ 0)
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    RayClass.primeToModulusIdeal
        (RayClass.rationalModulus m)
        (RayClass.rationalPrime q)
        (rationalPrime_not_mem_rationalModulus_support
          m hm q hq) =
      rationalPrimePrincipalPrimeToModulusIdeal
        m hm q hq := by
  apply Subtype.ext
  exact rationalPrime_fractionalIdeal_eq_toPrincipalIdeal q

/-- The ideal residue homomorphism sends the rational prime ideal at
`q ∤ m` to the direct residue unit `q`. -/
@[simp]
theorem primeToIdealResidueHom_rationalPrime
    (m : ℕ) (hm : m ≠ 0)
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    RayClass.primeToIdealResidueHom m hm
        (RayClass.primeToModulusIdeal
          (RayClass.rationalModulus m)
          (RayClass.rationalPrime q)
          (rationalPrime_not_mem_rationalModulus_support
            m hm q hq)) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  rw [primeToModulusIdeal_rationalPrime_eq_principal m hm q hq]
  rw [RayClass.primeToIdealResidueHom_apply]
  apply Units.ext
  change
    (RayClass.rationalResidueUnit m
        (RayClass.positiveRationalIdealGenerator
          (toPrincipalIdeal (𝓞 ℚ) ℚ
            (Units.mk0 (q.1 : ℚ)
              (by exact_mod_cast q.2.ne_zero)))) _ _ :
      ZMod m) =
        (ZMod.unitOfCoprime q.1
          (q.2.coprime_iff_not_dvd.mpr hq) : ZMod m)
  have hgen :
      RayClass.positiveRationalIdealGenerator
          (toPrincipalIdeal (𝓞 ℚ) ℚ
            (Units.mk0 (q.1 : ℚ)
              (by exact_mod_cast q.2.ne_zero))) =
        (q.1 : ℚ) :=
    RayClass.positiveGenerator_toPrincipalIdeal_nat q.2.pos
  have hcop : Nat.Coprime q.1 m :=
    q.2.coprime_iff_not_dvd.mpr hq
  have hnum : Nat.Coprime ((q.1 : ℚ).num.natAbs) m := by
    simpa only [Rat.num_natCast, Int.natAbs_natCast] using hcop
  have hden : Nat.Coprime ((q.1 : ℚ).den) m := by
    simpa only [Rat.den_natCast] using Nat.coprime_one_left m
  calc
    (RayClass.rationalResidueUnit m
        (RayClass.positiveRationalIdealGenerator
          (toPrincipalIdeal (𝓞 ℚ) ℚ
            (Units.mk0 (q.1 : ℚ)
              (by exact_mod_cast q.2.ne_zero)))) _ _ : ZMod m) =
        (RayClass.rationalResidueUnit m (q.1 : ℚ)
          hnum hden : ZMod m) :=
      congrArg Units.val
        (RayClass.rationalResidueUnit_congr
          m hgen _ _ hnum hden)
    _ = (ZMod.unitOfCoprime q.1 hcop : ZMod m) := by
      simpa only [ZMod.coe_unitOfCoprime] using
        RayClass.rationalResidueUnit_natCast m q.1 hcop

/-- The canonical normalized finite prime idèle class at `q ∤ m` has
direct residue `q` under the rational ray-class equivalence with
`(ZMod m)ˣ`. -/
@[simp]
theorem rationalRayClassGroupEquivZModUnits_finitePrimeIdeleClass
    (m : ℕ) (hm : m ≠ 0)
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    RayClass.rationalRayClassGroupEquivZModUnits m hm
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.rationalModulus m))
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup ℚ)
            (finitePrimeIdele
              (RayClass.rationalPrime q)))) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  let hv :
      RayClass.rationalPrime q ∉
        (RayClass.rationalModulus m).finitePart.support :=
    rationalPrime_not_mem_rationalModulus_support
      m hm q hq
  let a :
      RayClass.idelePrimeToModulusSubgroup
        (RayClass.rationalModulus m) :=
    ⟨finitePrimeIdele (RayClass.rationalPrime q),
      finitePrimeIdele_mem_idelePrimeToModulusSubgroup
        (RayClass.rationalModulus m)
        (RayClass.rationalPrime q) hv⟩
  change
    RayClass.idealRayClassGroupEquivZModUnits m hm
        (RayClass.rayClassGroupEquivIdealRayClassGroup
          (RayClass.rationalModulus m)
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.rationalModulus m))
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup ℚ)
              (a : IdeleGroup ℚ)))) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq)
  rw [
    rayClassGroupEquivIdealRayClassGroup_mk_primeTo,
    idealRayProjection_finitePrimeIdele]
  change
    RayClass.primeToIdealResidueHom m hm
        (RayClass.primeToModulusIdeal
          (RayClass.rationalModulus m)
          (RayClass.rationalPrime q) hv) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq)
  exact primeToIdealResidueHom_rationalPrime m hm q hq

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.UnramifiedRationals
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# No nontrivial everywhere-unramified extension of ℚ

The global Kronecker--Weber argument forms a fixed field which is unramified
at every finite prime.  Minkowski's
discriminant bound to show that this field is ℚ.  This file records that
source theorem directly in terms of the local unramified predicates on the
prime ideals of the ring of integers.
-/

noncomputable section

namespace AlgebraicNumberTheory.Ramification

open NumberField

/-- A number field unramified at every prime over ℤ has degree one over ℚ.

The proof first shows that its different ideal is the unit ideal.  Its
absolute discriminant therefore has absolute value one, while the
Hermite--Minkowski bound says that every number field of degree greater than
one has absolute discriminant greater than two. -/
theorem numberField_finrank_eq_one_of_forall_isUnramifiedAt
    (K : Type*) [Field K] [NumberField K]
    (hunramified : ∀ (P : Ideal (𝓞 K)) [P.IsPrime],
      Algebra.IsUnramifiedAt ℤ P) :
    Module.finrank ℚ K = 1 := by
  have hdiff : differentIdeal ℤ (𝓞 K) = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal
      (differentIdeal ℤ (𝓞 K)) hne
    let : P.IsPrime := hPmax.isPrime
    have hdvd : P ∣ differentIdeal ℤ (𝓞 K) :=
      Ideal.dvd_iff_le.mpr hle
    have hramified : ¬ Algebra.IsUnramifiedAt ℤ P :=
      dvd_differentIdeal_iff.mp hdvd
    exact hramified (hunramified P)
  have hdiscr : (discr K).natAbs = 1 := by
    rw [← absNorm_differentIdeal K (𝓞 K), hdiff]
    exact Ideal.absNorm_top
  have hle : Module.finrank ℚ K ≤ 1 := by
    by_contra hnot
    have hgt := abs_discr_gt_two (K := K) (by omega)
    have habs : |discr K| = 1 := by
      rcases Int.natAbs_eq_iff.mp hdiscr with h | h
      · simp [h]
      · simp [h]
    omega
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

end AlgebraicNumberTheory.Ramification

end

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.Dedekind.InertiaGeneration
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Global cyclotomic inertia argument: completion of the inertia-generation step

The preceding fixed-field lemma shows that a subgroup containing all inertia
groups has an everywhere-unramified fixed field.  Minkowski's discriminant
bound makes that fixed field equal to `ℚ`, and Galois correspondence then
makes the subgroup equal to the full Galois group.
-/

noncomputable section

namespace HilbertRamification.Dedekind

open NumberField
open scoped NumberField
open AlgebraicNumberTheory.Ramification

variable {G M : Type*}
variable [Group G]
variable [Field M] [NumberField M]
variable [MulSemiringAction G M]
variable [IsGaloisGroup G ℚ M]

/-- The global cyclotomic inertia argument, completed global inertia-generation step.

Every subgroup of `Gal(M / ℚ)` which contains the inertia group at every
finite prime of `M` is the whole Galois group. -/
theorem subgroup_eq_top_of_forall_inertiaGroup_le
    (H : Subgroup G)
    (hI : ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.IsMaximal],
      inertiaGroup Q G ≤ H) :
    H = ⊤ := by
  let : Finite G := IsGaloisGroup.finite G ℚ M
  have hunramified :
      ∀ (P : Ideal
          (𝓞 (fixedFieldOfSubgroup (K := ℚ) (L := M) G H)))
        [P.IsPrime],
        Algebra.IsUnramifiedAt ℤ P :=
    fixedFieldOfSubgroup_forall_isUnramifiedAt_of_inertiaGroup_le H hI
  have hdegree :
      Module.finrank ℚ
        (fixedFieldOfSubgroup (K := ℚ) (L := M) G H) = 1 :=
    numberField_finrank_eq_one_of_forall_isUnramifiedAt
      (fixedFieldOfSubgroup (K := ℚ) (L := M) G H)
      hunramified
  have hfixed :
      fixedFieldOfSubgroup (K := ℚ) (L := M) G H = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp hdegree
  exact
    (fixedFieldOfSubgroup_eq_bot_iff_subgroup_eq_top
      (K := ℚ) (L := M) (G := G) (H := H)).mp hfixed

end HilbertRamification.Dedekind

end

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.Dedekind.All
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Dedekind-domain decomposition and inertia

Decomposition groups, inertia groups, fixed fields, and tower formulas for
primes in finite Galois extensions of Dedekind domains.
-/

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Ramification groups of valuation subrings

Focused aggregate for valuation-subring actions and their ramification groups.
-/

end

-- Begin source: ClassFieldTheory.RamificationTheory.All
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Ramification theory

Public root for reusable finite and profinite ramification infrastructure. It is downstream of
`ValuationTheory` and `LocalFieldTheory` and upstream of local class field theory.
-/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.OrdinaryClassGroupComparison
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The ordinary ray class group and the ideal class group

The ray modulus with zero finite part and no real conditions gives precisely
the ordinary ideal class group.  The equivalence below also identifies their
finite-prime classes.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

 theorem ordinary_rayClassPrimeToIdeals_eq_top :
    rayClassPrimeToIdeals (ordinaryRayClassModulus K) = ⊤ := by
  ext I
  simp [rayClassPrimeToIdeals, ordinaryRayClassModulus]

private theorem ordinary_rayPrincipalIdealSubgroup_eq_range :
    rayPrincipalIdealSubgroup (ordinaryRayClassModulus K) =
      (toPrincipalIdeal (𝓞 K) K).range := by
  have hSet :
      {I : NumberFieldFractionalIdealGroup K |
        ∃ x : Kˣ,
          IsRayCongruent (ordinaryRayClassModulus K) x ∧
            toPrincipalIdeal (𝓞 K) K x = I} =
        ((toPrincipalIdeal (𝓞 K) K).range : Set _) := by
    ext I
    simp [IsRayCongruent, ordinaryRayClassModulus]
  calc
    rayPrincipalIdealSubgroup (ordinaryRayClassModulus K) =
        Subgroup.closure ((toPrincipalIdeal (𝓞 K) K).range : Set _) := by
      rw [rayPrincipalIdealSubgroup, hSet]
    _ = _ := Subgroup.closure_eq _

 noncomputable def ordinaryRayIdealsEquiv :
    rayClassPrimeToIdeals (ordinaryRayClassModulus K) ≃*
      NumberFieldFractionalIdealGroup K :=
  (MulEquiv.subgroupCongr ordinary_rayClassPrimeToIdeals_eq_top).trans
    Subgroup.topEquiv

private theorem ordinaryRayIdealsEquiv_apply
    (I : rayClassPrimeToIdeals (ordinaryRayClassModulus K)) :
    ordinaryRayIdealsEquiv I = I.1 := rfl

 theorem ordinary_rayPrincipalIdealSubgroup_map :
    (rayPrincipalIdealSubgroupInPrimeTo
      (ordinaryRayClassModulus K)).map
        (ordinaryRayIdealsEquiv (K := K) : _ →* _) =
      (toPrincipalIdeal (𝓞 K) K).range := by
  ext I
  constructor
  · rintro ⟨J, hJ, rfl⟩
    change J.1 ∈ rayPrincipalIdealSubgroup (ordinaryRayClassModulus K) at hJ
    rw [ordinary_rayPrincipalIdealSubgroup_eq_range (K := K)] at hJ
    change ordinaryRayIdealsEquiv J ∈ (toPrincipalIdeal (𝓞 K) K).range
    rw [ordinaryRayIdealsEquiv_apply]
    exact hJ
  · intro hI
    let J : rayClassPrimeToIdeals (ordinaryRayClassModulus K) :=
      ⟨I, by rw [ordinary_rayClassPrimeToIdeals_eq_top]; trivial⟩
    refine ⟨J, ?_, ?_⟩
    · change I ∈ rayPrincipalIdealSubgroup (ordinaryRayClassModulus K)
      rw [ordinary_rayPrincipalIdealSubgroup_eq_range (K := K)]
      exact hI
    · exact ordinaryRayIdealsEquiv_apply J

/-- The ideal-theoretic ray class group at the trivial modulus is the
ordinary ideal class group. -/
noncomputable def ordinaryRayClassGroupEquivClassGroup :
    RayClassGroup (ordinaryRayClassModulus K) ≃* ClassGroup (𝓞 K) :=
  (QuotientGroup.congr
      (rayPrincipalIdealSubgroupInPrimeTo (ordinaryRayClassModulus K))
      (toPrincipalIdeal (𝓞 K) K).range
      ordinaryRayIdealsEquiv
      ordinary_rayPrincipalIdealSubgroup_map).trans
    (ClassGroup.equiv K).symm

/-- The equivalence takes the ordinary ray class of a finite prime to the
usual prime ideal class. -/
theorem ordinaryRayClassGroupEquivClassGroup_prime
    (v : HeightOneSpectrum (𝓞 K)) :
    ordinaryRayClassGroupEquivClassGroup
        (ordinaryRayClassOfFinitePrime v) =
      ClassGroup.mk K (finitePrimeFractionalIdeal v) := by
  apply (ClassGroup.equiv K).injective
  simp only [ordinaryRayClassGroupEquivClassGroup, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, ordinaryRayClassOfFinitePrime,
    rayClassOfFinitePrime, ClassGroup.equiv_mk]
  rw [QuotientGroup.congr_mk']
  simp only [ordinaryRayIdealsEquiv_apply]
  simp only [FractionalIdeal.canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl]
  congr 1

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.OrdinaryRayClassGroupEquivClassGroup
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The ordinary ray class group is the ideal class group

At the modulus with no finite or real conditions, the ideal-theoretic ray
class group agrees with Mathlib's ideal class group. The comparison also
preserves the class of each finite prime, fixing its arithmetic meaning.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- The ordinary ray class group is isomorphic to the ideal class group,
and the isomorphism sends each finite-prime ray class to its ideal class. -/
theorem exists_ordinaryRayClassGroupEquivClassGroup
    (K : Type) [Field K] [NumberField K] :
    ∃ e : RayClassGroup (ordinaryRayClassModulus K) ≃* ClassGroup (𝓞 K),
      ∀ v : HeightOneSpectrum (𝓞 K),
        e (ordinaryRayClassOfFinitePrime v) =
          ClassGroup.mk K (finitePrimeFractionalIdeal v) := by
  refine ⟨ordinaryRayClassGroupEquivClassGroup (K := K), ?_⟩
  intro v
  exact ordinaryRayClassGroupEquivClassGroup_prime (K := K) v

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.All
section

















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/














set_option autoImplicit false

/-!
# Ray class groups

Public aggregate for approximation, congruence subgroups, and ray class
groups of number fields.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldMathlibArtin
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Arithmetic Artin reciprocity for any small Hilbert class field

The intrinsic small Hilbert class field is unique up to a base-field
equivalence.  Therefore its actual idèle-class norm subgroup is the same as
that of the selected class field.  Arithmetic global reciprocity then gives
the Artin map, with its prime normalization obtained from the prime idèle.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory.SmallHilbertClassFieldComparison

variable {K : Type} [Field K] [NumberField K]

local instance smallHilbertArtinIdeleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- All intrinsic small Hilbert class fields have the selected field's
actual idèle-class norm subgroup. -/
theorem smallHilbertClassField_ideleClassNorm_range_of_isSmall
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E) :
    (_root_.ideleClassNorm K E).range =
      GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldNormSubgroup
        (K := K) := by
  let H := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K
  let e : E ≃ₐ[K] H := GlobalClassFieldComparison.smallHilbertClassFieldEquivOfIsSmall K E hE
  calc
    (_root_.ideleClassNorm K E).range =
        (RelativeIdeleGroup.classNorm K E).range :=
      ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := E)
    _ = (RelativeIdeleGroup.classNorm K H).range :=
      (ideleClassNorm_range_algEquiv (K := K) e).symm
    _ = (_root_.ideleClassNorm K H).range :=
      (ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := H)).symm
    _ = _ :=
      GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField_ideleClassNorm_range_over_original
        (K := K)

 noncomputable def arithmeticHilbertClassGroupEquivOfNormRange
    (E : FiniteAbelianExtension K)
    (hNorm : (_root_.ideleClassNorm K E).range =
      GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldNormSubgroup
        (K := K)) :
    (E ≃ₐ[K] E) ≃* ClassGroup (𝓞 K) := by
  let N : Subgroup (IdeleClassGroup K) := (_root_.ideleClassNorm K E).range
  let S : Subgroup (IdeleClassGroup K) :=
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldNormSubgroup
      (K := K)
  have hNS : N = S := hNorm
  let e₁ : (E ≃ₐ[K] E) ≃* (IdeleClassGroup K ⧸ N) :=
    (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv
      K E).toMulEquiv
  let e₂ : (IdeleClassGroup K ⧸ N) ≃* (IdeleClassGroup K ⧸ S) :=
    QuotientGroup.quotientMulEquivOfEq hNS
  let e₃ : (IdeleClassGroup K ⧸ S) ≃* ClassGroup (𝓞 K) :=
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)
  exact (e₁.trans e₂).trans e₃

/-- Arithmetic reciprocity identifies the Galois group of any intrinsic
small Hilbert class field with the ordinary ideal class group. -/
noncomputable def arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_of_isSmall
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E) :
    (E ≃ₐ[K] E) ≃* ClassGroup (𝓞 K) :=
  arithmeticHilbertClassGroupEquivOfNormRange E
    (smallHilbertClassField_ideleClassNorm_range_of_isSmall E hE)

/-- Intrinsic arithmetic reciprocity sends a global norm-residue symbol to
its represented class in the small-Hilbert norm quotient. -/
theorem arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_globalNormResidue
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E)
    (c : IdeleClassGroup K) :
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_of_isSmall E hE
      (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
        K E c) =
      GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (QuotientGroup.mk'
          (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldNormSubgroup
            (K := K)) c) := by
  change
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)
      (QuotientGroup.quotientMulEquivOfEq
        (smallHilbertClassField_ideleClassNorm_range_of_isSmall E hE)
        (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv
          K E
          (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
            K E c))) = _
  have hReciprocity :=
    GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv_globalNormResidue
      (K := K) (L := E) c
  calc
    _ = GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
          (K := K)
          (QuotientGroup.quotientMulEquivOfEq
            (smallHilbertClassField_ideleClassNorm_range_of_isSmall E hE)
            (QuotientGroup.mk' (_root_.ideleClassNorm K E).range c)) :=
      congrArg
        (fun q =>
          GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
            (K := K)
            (QuotientGroup.quotientMulEquivOfEq
              (smallHilbertClassField_ideleClassNorm_range_of_isSmall E hE) q))
        hReciprocity
    _ = _ := rfl

/-- At every finite prime, the arithmetic Artin symbol has the usual prime
ideal class under the intrinsic Hilbert reciprocity equivalence. -/
theorem arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_prime
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E)
    (v : HeightOneSpectrum (𝓞 K)) :
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_of_isSmall E hE
      (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := E) v) =
      ClassGroup.mk K (finitePrimeFractionalIdeal v) := by
  let c : IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
      (IdeleGroup.finitePrimeIdele v)
  have hArtin :
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := E) v =
      GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
        K E c := by
    rw [GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin]
    exact (DFunLike.congr_fun
      (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
        (K := K) (L := E))
      (IdeleGroup.finitePrimeIdele v)).symm
  rw [hArtin]
  rw [arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_globalNormResidue]
  rw [GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup_mk]
  rw [IdeleGroup.idealClass_finitePrimeIdele]
  rfl

end ClassFieldTheory.SmallHilbertClassFieldComparison

end

end
