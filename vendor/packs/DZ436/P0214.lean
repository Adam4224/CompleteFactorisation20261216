-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0193
public import DZ436.P0189
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import DZ436.P0073
public import DZ436.P0080
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import DZ436.P0116
public import DZ436.P0159
public import DZ436.P0155
public import DZ436.P0147
public import DZ436.P0110
public import DZ436.P0195
public import DZ436.P0178
public import DZ436.P0187

@[expose] public section

-- Begin source: ClassFieldTheory.KroneckerWeber.GlobalCompositumGlobalEmbedding
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The global cyclotomic factor inside the common local target

The global conductor cyclotomic field embeds, after base change and enlargement
of the order, into the common `p`-adic cyclotomic target used by the synchronized
valued compositum construction.
-/

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory
open AlgebraicNumberTheory.Valuations

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- The global conductor cyclotomic factor embedded after base change to
`ℚ_p` and enlargement of the cyclotomic order. -/
noncomputable def kroneckerWeberGlobalRightEmbeddingProperty
    (p : Nat.Primes) : Prop := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  exact Nonempty
    (CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ →ₐ[ℚ]
      CyclotomicField (kroneckerWeberLocalCompositumOrder (L := L) p)
        ℚ_[p.1])

/-- At a ramified prime, the global conductor cyclotomic field embeds into
the common local cyclotomic target. -/
theorem kroneckerWeberGlobalRightEmbedding
    (p : Nat.Primes)
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) :
    kroneckerWeberGlobalRightEmbeddingProperty (L := L) p := by
  let : Fact p.1.Prime := ⟨p.2⟩
  exact ⟨cyclotomicFieldEmbeddingOfBaseAndDvd ℚ ℚ_[p.1]
    (kroneckerWeberConductorCandidate (L := L))
    (kroneckerWeberLocalCompositumOrder (L := L) p)
    (kroneckerWeberConductorCandidate_pos (L := L))
    (kroneckerWeberLocalCompositumOrder_pos (L := L) p)
    (kroneckerWeberConductorCandidate_dvd_localCompositumOrder
      (L := L) p hp)⟩

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.GlobalCompositumValuedEmbedding
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# A valued global embedding of the auxiliary compositum

The left factor is embedded through its chosen localization.
Consequently the pullback of the canonical absolute value on the common
local cyclotomic target is exactly the chosen `p`-adic place.  The corrected
normal-compositum embedding preserves this exact left restriction.
-/

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory
open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- The value-preserving property for a global left-factor embedding.  The
finite-dimensional structure of the concrete cyclotomic target remains
internal to this named proposition. -/
noncomputable def kroneckerWeberGlobalLeftEmbeddingPreservesPadicPlace
    (p : Nat.Primes) [Fact p.1.Prime]
    (i : L →ₐ[ℚ]
      CyclotomicField (kroneckerWeberLocalCompositumOrder (L := L) p)
        ℚ_[p.1]) : Prop := by
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  have hN : 0 < N := kroneckerWeberLocalCompositumOrder_pos (L := L) p
  letI : NeZero N := ⟨hN.ne'⟩
  let T := CyclotomicField N ℚ_[p.1]
  letI : FiniteDimensional ℚ_[p.1] T :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ_[p.1] T
  let w := kroneckerWeberPadicExtension (L := L) p.1
  exact ∀ x : L,
    padicFiniteExtensionAbsoluteValue p.1 T (i x) = w.1 x

/-- A global left-factor embedding which preserves the particular `p`-adic
place used to choose the local exponent. -/
noncomputable def kroneckerWeberGlobalValuedLeftEmbeddingProperty
    (p : Nat.Primes) : Prop := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  let T :=
    CyclotomicField (kroneckerWeberLocalCompositumOrder (L := L) p) ℚ_[p.1]
  exact ∃ i : L →ₐ[ℚ] T,
    kroneckerWeberGlobalLeftEmbeddingPreservesPadicPlace (L := L) p i

/-- The global field embeds into the common local cyclotomic target while
preserving the chosen `p`-adic place. -/
theorem kroneckerWeberGlobalValuedLeftEmbedding
    (p : Nat.Primes) :
    kroneckerWeberGlobalValuedLeftEmbeddingProperty (L := L) p := by
  let : Fact p.1.Prime := ⟨p.2⟩
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  have hN : 0 < N := kroneckerWeberLocalCompositumOrder_pos (L := L) p
  let : NeZero N := ⟨hN.ne'⟩
  let T := CyclotomicField N ℚ_[p.1]
  let : FiniteDimensional ℚ_[p.1] T :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ_[p.1] T
  let w := kroneckerWeberPadicExtension (L := L) p.1
  have hi := kroneckerWeberGlobalLeftRingEmbedding (L := L) p
  change ∃ r : L →+* T, ∀ x : L,
    padicFiniteExtensionAbsoluteValue p.1 T (r x) = w.1 x at hi
  obtain ⟨r, hr⟩ := hi
  let i : L →ₐ[ℚ] T :=
    { __ := r
      commutes' := fun q ↦ map_ratCast r q }
  refine ⟨i, ?_⟩
  change ∀ x : L,
    padicFiniteExtensionAbsoluteValue p.1 T (i x) = w.1 x
  exact hr

/-- A common-target compositum embedding whose restriction to `L` induces
the chosen `p`-adic absolute value. -/
structure KroneckerWeberGlobalValuedCompositumEmbeddingData
    (p : Nat.Primes) [Fact p.1.Prime] where
  /-- The value-preserving embedding of the original global field. -/
  leftEmbedding :
    L →ₐ[ℚ]
      CyclotomicField (kroneckerWeberLocalCompositumOrder (L := L) p)
        ℚ_[p.1]
  /-- The embedding of the global compositum into the common local target. -/
  embedding :
    kroneckerWeberCompositumField L →ₐ[ℚ]
      CyclotomicField (kroneckerWeberLocalCompositumOrder (L := L) p)
        ℚ_[p.1]
  /-- The compositum embedding restricts to the chosen left-factor embedding. -/
  embedding_left : ∀ x : L,
    embedding (kroneckerWeberCompositumEmbeddingLeft (L := L) x) =
      leftEmbedding x
  /-- The left-factor embedding pulls back the canonical target absolute value
  to the chosen `p`-adic place. -/
  leftEmbedding_absoluteValue :
    kroneckerWeberGlobalLeftEmbeddingPreservesPadicPlace
      (L := L) p leftEmbedding

/-- The synchronized valued embeddings of the original field and its global
cyclotomic compositum into the common local target. -/
noncomputable def kroneckerWeberGlobalValuedCompositumEmbeddingData
    (p : Nat.Primes)
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) :
    letI : Fact p.1.Prime := ⟨p.2⟩
    KroneckerWeberGlobalValuedCompositumEmbeddingData (L := L) p := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  let hi := kroneckerWeberGlobalValuedLeftEmbedding (L := L) p
  let i := Classical.choose hi
  let hiAbs := Classical.choose_spec hi
  let j :
      CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ →ₐ[ℚ]
        CyclotomicField (kroneckerWeberLocalCompositumOrder (L := L) p)
          ℚ_[p.1] :=
    Classical.choice (kroneckerWeberGlobalRightEmbedding (L := L) p hp)
  let hex :=
    exists_finiteGaloisCompositumEmbeddingOfEmbeddings_left_eq
      ℚ L (CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ)
      (CyclotomicField (kroneckerWeberLocalCompositumOrder (L := L) p)
        ℚ_[p.1]) i j
  let g := Classical.choose hex
  let hg := Classical.choose_spec hex
  exact ⟨i, g, hg, hiAbs⟩

/-- The synchronized `p`-adic place on the global compositum, pulled back
from the canonical absolute value on the common local cyclotomic target. -/
noncomputable def kroneckerWeberGlobalCompositumCyclotomicPadicExtension
    (p : Nat.Primes) [Fact p.1.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) :
    AbsoluteValueExtension (Rat.AbsoluteValue.padic p.1)
      (kroneckerWeberCompositumField L) := by
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  have hN : 0 < N := kroneckerWeberLocalCompositumOrder_pos (L := L) p
  letI : NeZero N := ⟨hN.ne'⟩
  let T := CyclotomicField N ℚ_[p.1]
  letI : FiniteDimensional ℚ_[p.1] T :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ_[p.1] T
  let W :=
    kroneckerWeberGlobalValuedCompositumEmbeddingData (L := L) p hp
  let aT := padicFiniteExtensionAbsoluteValue p.1 T
  let aM : AbsoluteValue (kroneckerWeberCompositumField L) ℝ :=
    aT.comp W.embedding.injective
  refine ⟨aM, ?_⟩
  intro q
  change aT (W.embedding (algebraMap ℚ (kroneckerWeberCompositumField L) q)) =
    Rat.AbsoluteValue.padic p.1 q
  rw [W.embedding.commutes]
  change aT (q : T) = Rat.AbsoluteValue.padic p.1 q
  calc
    aT (q : T) = aT (algebraMap ℚ_[p.1] T (q : ℚ_[p.1])) := by
      congr 1
    _ = NormedField.toAbsoluteValue ℚ_[p.1] (q : ℚ_[p.1]) :=
      padicFiniteExtensionAbsoluteValue_extends p.1 T _
    _ = Rat.AbsoluteValue.padic p.1 q := by
      change ‖(q : ℚ_[p.1])‖ = Rat.AbsoluteValue.padic p.1 q
      simpa only [Rat.AbsoluteValue.padic_eq_padicNorm] using
        Padic.eq_padicNorm (p := p.1) q

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.GlobalCompositumLocalizationEmbedding
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Embedding the localized global compositum in the common cyclotomic target

The synchronized global embedding is an isometry for the pulled-back place.
It therefore extends to completions.  Compatibility on the completed base
identifies the restriction to the chosen localization as a genuine
`ℚ_p`-algebra embedding into the same common cyclotomic target.
-/

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- The actual embedding type, named one layer before taking `Nonempty` so
later theorem declarations do not normalize the localization construction. -/
noncomputable def kroneckerWeberGlobalCompositumLocalizationAlgHom
    (p : Nat.Primes) [Fact p.1.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) : Type := by
  let M := kroneckerWeberCompositumField L
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  exact globalPadicLocalizationCyclotomicAlgHom p.1 M wM N

/-- The localized global compositum embeds into the common local cyclotomic
target at every ramified prime. -/
theorem kroneckerWeberGlobalCompositumLocalizationEmbedding
    (p : Nat.Primes) [Fact p.1.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) :
    Nonempty
      (kroneckerWeberGlobalCompositumLocalizationAlgHom
        (L := L) p hp) := by
  let M := kroneckerWeberCompositumField L
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  have hN : 0 < N := kroneckerWeberLocalCompositumOrder_pos (L := L) p
  let _ : NeZero N := ⟨hN.ne'⟩
  let T := CyclotomicField N ℚ_[p.1]
  let _ : Field T := inferInstance
  let _ : FiniteDimensional ℚ_[p.1] T :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ_[p.1] T
  let W :=
    kroneckerWeberGlobalValuedCompositumEmbeddingData (L := L) p hp
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let vK := Rat.AbsoluteValue.padic p.1
  let aT := padicFiniteExtensionAbsoluteValue p.1 T
  have hW : ∀ x : M, aT (W.embedding x) = wM.1 x := by
    intro x
    rfl
  let _ : CompleteSpace (WithAbs aT) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue aT
      (padicFiniteExtensionAbsoluteValue_complete p.1 T)
  let F : wM.1.Completion →+* WithAbs aT :=
    AbsoluteValue.completionMapToCompleteTarget
      wM.1 aT W.embedding.toRingHom hW

  let _ : Field vK.Completion := inferInstance
  let _ : Field wM.1.Completion := inferInstance
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) wM.1
  let _ : Algebra ℚ wM.1.Completion := hK
  let _ : SMul ℚ wM.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK wM.1 wM.2
  let E := AbsoluteValue.algebraicLocalization vK wM.1 wM.2
  let hE : Field E := inferInstance
  let _ : Field E := hE
  let hBaseE : Algebra vK.Completion E := inferInstance
  let _ : Algebra vK.Completion E := hBaseE
  let e := padicAbsoluteValueCompletionRingEquiv p.1
  let _ : Algebra ℚ_[p.1] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p.1] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e

  let g : vK.Completion →+* WithAbs aT :=
    (WithAbs.equiv aT).symm.toRingHom.comp
      ((algebraMap ℚ_[p.1] T).comp e.toRingHom)
  have hgNorm (x : vK.Completion) : ‖g x‖ = ‖x‖ := by
    change aT (algebraMap ℚ_[p.1] T (e x)) = ‖x‖
    rw [padicFiniteExtensionAbsoluteValue_extends]
    change ‖padicAbsoluteValueCompletionRingHom p.1 x‖ = ‖x‖
    exact
      (padicAbsoluteValueCompletionRingHom_isometry p.1).norm_map_of_map_zero
        (map_zero (padicAbsoluteValueCompletionRingHom p.1)) x
  have hg : Isometry g :=
    AddMonoidHomClass.isometry_of_norm g hgNorm

  have hbase (x : vK.Completion) :
      F (AbsoluteValue.completionMap vK wM.1 wM.2 x) = g x := by
    have hcomp :
        F.comp (AbsoluteValue.completionMap vK wM.1 wM.2) = g := by
      change
        (AbsoluteValue.completionMapToCompleteTarget
          wM.1 aT W.embedding.toRingHom hW).comp
            (AbsoluteValue.completionMap vK wM.1 wM.2) = g
      apply
        AbsoluteValue.completionMapToCompleteTarget_comp_completionMap_eq_of_coe_eq
          vK wM.1 wM.2 aT W.embedding.toRingHom hW g hg.continuous
      intro q
      dsimp only [g, RingHom.comp_apply]
      apply congrArg (WithAbs.equiv aT).symm
      rw [← AbsoluteValue.toCompletion_eq_algebraMap vK,
        AbsoluteValue.toCompletion_apply vK]
      change W.embedding (algebraMap ℚ M q) =
        algebraMap ℚ_[p.1] T
          (e (((WithAbs.equiv vK).symm q : WithAbs vK) :
            vK.Completion))
      rw [W.embedding.commutes]
      have he : e (((WithAbs.equiv vK).symm q : WithAbs vK) :
          vK.Completion) = padicAbsoluteValueBaseMap p.1
            ((WithAbs.equiv vK).symm q) := by
        change padicAbsoluteValueCompletionRingHom p.1
            (((WithAbs.equiv vK).symm q : WithAbs vK) : vK.Completion) = _
        exact padicAbsoluteValueCompletionRingHom_coe p.1 _
      have hq : algebraMap ℚ T q =
          algebraMap ℚ_[p.1] T
            (padicAbsoluteValueBaseMap p.1 ((WithAbs.equiv vK).symm q)) := by
        simp
      exact hq.trans (congrArg (algebraMap ℚ_[p.1] T) he.symm)
    exact DFunLike.congr_fun hcomp x

  let iRing : E →+* T :=
    (WithAbs.equiv aT).toRingHom.comp
      (F.comp E.val.toRingHom)
  change Nonempty (E →ₐ[ℚ_[p.1]] T)
  refine ⟨
    { __ := iRing
      commutes' := ?_ }⟩
  intro q
  change (WithAbs.equiv aT)
      (F (AbsoluteValue.completionMap vK wM.1 wM.2 (e.symm q))) =
    algebraMap ℚ_[p.1] T q
  rw [hbase]
  change algebraMap ℚ_[p.1] T (e (e.symm q)) =
    algebraMap ℚ_[p.1] T q
  rw [e.apply_symm_apply]

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.RayClassComparison
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The rational ray-class/cyclotomic comparison

For `K = ℚ`, both the ray class quotient modulo `(m)` and the Galois
group of the `m`-th cyclotomic field are canonically `(ℤ/mℤ)ˣ`.  This
file composes the two independently constructed equivalences and verifies
the degree/index equality showing that the ray class
field is `ℚ(μ_m)`.
-/

open scoped NumberField Cyclotomic

noncomputable section

namespace KroneckerWeber

open Polynomial

/-- The rational ray class group modulo `(m)` is canonically the
automorphism group of the `m`-th cyclotomic field. -/
noncomputable def rationalRayClassGroupEquivCyclotomicAut
    (m : ℕ) (hm : m ≠ 0) :
    RayClass.RayClassGroup (RayClass.rationalModulus m) ≃*
      (CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) := by
  letI : NeZero m := ⟨hm⟩
  letI : NeZero (m : ℚ) := ⟨by exact_mod_cast hm⟩
  letI : IsCyclotomicExtension {m} ℚ
      (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  exact
    (RayClass.rationalRayClassGroupEquivZModUnits m hm).trans
      (IsCyclotomicExtension.autEquivPow
        (CyclotomicField m ℚ)
        (Polynomial.cyclotomic.irreducible_rat
          (Nat.pos_of_ne_zero hm))).symm

/-- The quotient by the rational ray-class norm subgroup is the Galois
group of the corresponding cyclotomic field. -/
noncomputable def rationalRayClassFieldQuotientEquivCyclotomicAut
    (m : ℕ) (hm : m ≠ 0) :
    IdeleClassGroup ℚ ⧸
        RayClass.Modulus.congruenceSubgroup
          (RayClass.rationalModulus m) ≃*
      (CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) :=
  rationalRayClassGroupEquivCyclotomicAut m hm

/-- The index of the rational ray congruence subgroup equals the degree
of the `m`-th cyclotomic field. -/
theorem rationalRayClassFieldQuotient_card_eq_cyclotomicDegree
    (m : ℕ) (hm : m ≠ 0) :
    Nat.card
        (IdeleClassGroup ℚ ⧸
          RayClass.Modulus.congruenceSubgroup
            (RayClass.rationalModulus m)) =
      Module.finrank ℚ (CyclotomicField m ℚ) := by
  let : NeZero m := ⟨hm⟩
  let : NeZero (m : ℚ) := ⟨by exact_mod_cast hm⟩
  let : IsCyclotomicExtension {m} ℚ
      (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ
      (CyclotomicField m ℚ)
  calc
    Nat.card
        (IdeleClassGroup ℚ ⧸
          RayClass.Modulus.congruenceSubgroup
            (RayClass.rationalModulus m)) =
        Nat.card
          (CyclotomicField m ℚ ≃ₐ[ℚ]
            CyclotomicField m ℚ) :=
      Nat.card_congr
        (rationalRayClassFieldQuotientEquivCyclotomicAut
          m hm).toEquiv
    _ = Module.finrank ℚ (CyclotomicField m ℚ) :=
      IsGalois.card_aut_eq_finrank ℚ (CyclotomicField m ℚ)

/-- Both sides of the rational ray-class/cyclotomic comparison have
Euler-totient order. -/
theorem rationalRayClassFieldQuotient_card_eq_totient
    (m : ℕ) (hm : m ≠ 0) :
    Nat.card
        (IdeleClassGroup ℚ ⧸
          RayClass.Modulus.congruenceSubgroup
            (RayClass.rationalModulus m)) =
      m.totient := by
  let : NeZero m := ⟨hm⟩
  let : NeZero (m : ℚ) := ⟨by exact_mod_cast hm⟩
  let : IsCyclotomicExtension {m} ℚ
      (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  calc
    Nat.card
        (IdeleClassGroup ℚ ⧸
          RayClass.Modulus.congruenceSubgroup
            (RayClass.rationalModulus m)) =
        Module.finrank ℚ (CyclotomicField m ℚ) :=
      rationalRayClassFieldQuotient_card_eq_cyclotomicDegree
        m hm
    _ = m.totient :=
      IsCyclotomicExtension.finrank
        (CyclotomicField m ℚ)
        (Polynomial.cyclotomic.irreducible_rat
          (Nat.pos_of_ne_zero hm))

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicRayNorm
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Rational cyclotomic ray norm groups

For a positive integer `m`, the genuine idèle-class norm range of the
actual cyclotomic level `ℚ(μ_m)` is the rational ray congruence subgroup
modulo `(m)`.

The local input is the cyclotomic higher-unit calculation: at a rational prime
`q`, an
`m.factorization q`-th higher unit has trivial Artin action on every
prime-power cyclotomic part.  On the `q`-primary part this is the actual
multiplicative Lubin--Tate norm theorem; on every other primary part it is
the unramified Artin formula together with valuation zero.  The finite
cyclotomic character then detects that the full local Artin symbol is
trivial.
-/

open scoped Classical NNReal NumberField ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open LubinTate

local instance (q : Nat.Primes) : Fact q.1.Prime :=
  ⟨q.2⟩

attribute [local instance]
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
  rationalCyclotomicPrincipalPrimeLevelIsAbelianGalois

section FinitePlaceLocalCalculation

attribute [local instance]
  rationalFinitePlaceBaseNontriviallyNormedField
  rationalFinitePlaceBaseLocallyCompactSpace
  rationalFinitePlaceBaseIsUltrametricDist
  rationalFinitePlaceBaseValued
  rationalFinitePlaceBaseValuativeRel
  rationalFinitePlaceBaseValuationIsNontrivial
  rationalFinitePlaceBaseValuationCompatible
  rationalFinitePlaceBaseValuativeRelIsNontrivial
  rationalFinitePlaceBaseIsValuativeTopology
  rationalFinitePlaceBaseIsNonarchimedeanLocalField

private theorem
    rationalRayNorm_integerUnitsMap_mem_higherPrincipalUnits_iff
    (q : Nat.Primes) (n : ℕ)
    (u : 𝒪[RationalCyclotomicPrincipalPrimeCompletion q]ˣ) :
    Units.mapEquiv
          (((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
            (padicIntEquivValuationSubring q.1)).toMulEquiv) u ∈
        higherPrincipalUnitGroup
          (padicLocalField q.1).toCompleteDVF n ↔
      u ∈ principalUnits
        (RationalCyclotomicPrincipalPrimeCompletion q) n := by
  let F := RationalCyclotomicPrincipalPrimeCompletion q
  let eO :
      𝒪[F] ≃+* (padicLocalField q.1).valuationSubring :=
    (rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
      (padicIntEquivValuationSubring q.1)
  change
    eO (u : 𝒪[F]) - 1 ∈
        (padicLocalField q.1).toCompleteDVF.maximalIdeal ^ n ↔
      (u : 𝒪[F]) - 1 ∈
        (IsLocalRing.maximalIdeal 𝒪[F]) ^ n
  simpa only [map_sub, map_one] using
    (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
      eO n ((u : 𝒪[F]) - 1))

private theorem rationalRayNorm_fieldUnitsMap_integerUnits
    (q : Nat.Primes)
    (u : 𝒪[RationalCyclotomicPrincipalPrimeCompletion q]ˣ) :
    Units.map
        (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
        (IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          (RationalCyclotomicPrincipalPrimeCompletion q) u) =
      CompleteDVF.valuationSubringUnitsToFieldUnits
        (padicLocalField q.1).toCompleteDVF
        (Units.mapEquiv
          (((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
            (padicIntEquivValuationSubring q.1)).toMulEquiv) u) := by
  let F := RationalCyclotomicPrincipalPrimeCompletion q
  let eK := rationalFinitePlaceCompletionRingEquivPadic q
  let eO :
      𝒪[F] ≃+* (padicLocalField q.1).valuationSubring :=
    (rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
      (padicIntEquivValuationSubring q.1)
  apply Units.ext
  change
    eK (algebraMap 𝒪[F] F
        ((u : 𝒪[F]ˣ) : 𝒪[F])) =
      algebraMap (padicLocalField q.1).valuationSubring ℚ_[q.1]
        (eO ((u : 𝒪[F]ˣ) : 𝒪[F]))
  calc
    eK (algebraMap 𝒪[F] F
        ((u : 𝒪[F]ˣ) : 𝒪[F])) =
      algebraMap ℤ_[q.1] ℚ_[q.1]
        ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
          ((u : 𝒪[F]ˣ) : 𝒪[F])) :=
      rationalFinitePlaceCompletionIntegerRingEquivPadicInt_coe
        q ((u : 𝒪[F]ˣ) : 𝒪[F])
    _ =
      algebraMap (padicLocalField q.1).valuationSubring ℚ_[q.1]
        (padicIntEquivValuationSubring q.1
          ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
            ((u : 𝒪[F]ˣ) : 𝒪[F]))) := by
        change
          (((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
              ((u : 𝒪[F]ˣ) : 𝒪[F]) : ℤ_[q.1]) : ℚ_[q.1]) =
            ((padicIntEquivValuationSubring q.1
              ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
                ((u : 𝒪[F]ˣ) : 𝒪[F])) :
                (padicDVRValuation q.1).valuationSubring) : ℚ_[q.1])
        exact
          (padicIntEquivValuationSubring_coe q.1
            ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
              ((u : 𝒪[F]ˣ) : 𝒪[F]))).symm
    _ =
      algebraMap (padicLocalField q.1).valuationSubring ℚ_[q.1]
        (eO ((u : 𝒪[F]ˣ) : 𝒪[F])) :=
      rfl

/-- The canonical rational-completion equivalence transports the
topology-first principal-unit subgroup to the packaged higher-principal-unit
subgroup in the standard `q`-adic field. -/
theorem
    rationalFinitePlaceFieldPrincipalUnits_map_eq_padicHigherPrincipalUnits
    (q : Nat.Primes) (n : ℕ) :
    let vQ :=
      HeightOneSpectrum.adicAbv ℚ
        (RayClass.rationalPrime q)
    let eK :=
      rationalFinitePlaceCompletionRingEquivPadic q
    (fieldPrincipalUnits vQ.Completion n).map
        (Units.map eK.toMonoidHom) =
      (higherPrincipalUnitGroup
        (padicLocalField q.1).toCompleteDVF n).map
        (CompleteDVF.valuationSubringUnitsToFieldUnits
          (padicLocalField q.1).toCompleteDVF) := by
  let vQ :=
    HeightOneSpectrum.adicAbv ℚ
      (RayClass.rationalPrime q)
  let eO :
      𝒪[vQ.Completion] ≃+*
        (padicLocalField q.1).valuationSubring :=
    (rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
      (padicIntEquivValuationSubring q.1)
  let eU :
      𝒪[vQ.Completion]ˣ ≃*
        (padicLocalField q.1).valuationSubringˣ :=
    Units.mapEquiv eO.toMulEquiv
  let jQ : 𝒪[vQ.Completion]ˣ →* vQ.Completionˣ :=
    IsNonarchimedeanLocalField.integerUnitsToFieldUnits vQ.Completion
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change
      z ∈
        (principalUnits vQ.Completion n).map jQ at hz
    obtain ⟨u, hu, rfl⟩ := hz
    refine
      ⟨eU u,
        (rationalRayNorm_integerUnitsMap_mem_higherPrincipalUnits_iff
          q n u).2 hu,
        ?_⟩
    exact (rationalRayNorm_fieldUnitsMap_integerUnits q u).symm
  · rintro ⟨u, hu, rfl⟩
    let z : 𝒪[vQ.Completion]ˣ := eU.symm u
    have hzu :
        eU z = u :=
      eU.apply_symm_apply u
    refine
      ⟨jQ z, ⟨z, ?_, rfl⟩, ?_⟩
    · apply
      (rationalRayNorm_integerUnitsMap_mem_higherPrincipalUnits_iff
          q n z).1
      exact hzu.symm ▸ hu
    · exact
        (rationalRayNorm_fieldUnitsMap_integerUnits q z).trans
          (congrArg
            (CompleteDVF.valuationSubringUnitsToFieldUnits
              (padicLocalField q.1).toCompleteDVF)
            hzu)

section PrimePowerCalculation

attribute [local instance]
  rationalCyclotomicPrincipalPrimePadicLevelFiniteDimensional

noncomputable local instance
    rationalCyclotomicRayNormPadicLevelIsAbelianGalois
    (q : Nat.Primes) (n : ℕ) :
    IsAbelianGalois ℚ_[q.1]
      (RationalCyclotomicPrincipalPrimePadicLevel q n) :=
  standardLubinTateLevelField_isAbelianGalois
    (padicLocalField q.1)
    (padicMultiplicativeLubinTateSeries_isUniformizer q.1) n

/-- A rational higher unit has trivial local Artin image in the standard
multiplicative Lubin--Tate level.  This is the purely `q`-adic part of the
prime-power argument; the semilinear transport to the localized global
cyclotomic field is handled separately below. -/
private theorem rationalPrimePowerPadicAbelianLocalArtin_eq_one
    (q : Nat.Primes) (n : ℕ)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    abelianLocalArtinMonoidHom ℚ_[q.1]
        (RationalCyclotomicPrincipalPrimePadicLevel q n)
        (Units.map
          (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm x)) = 1 := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime q
  let vQ := HeightOneSpectrum.adicAbv ℚ v
  let eK := rationalFinitePlaceCompletionRingEquivPadic q
  let eC :
      vQ.Completionˣ ≃ₜ* (v.adicCompletion ℚ)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let localInput : vQ.Completionˣ := eC.symm x
  let T := RationalCyclotomicPrincipalPrimePadicLevel q n
  have hxMap :
      x ∈
        (fieldPrincipalUnits vQ.Completion (n + 1)).map
          eC.toMonoidHom := by
    rw [
      GlobalClassFields.finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup
          (K := ℚ) v (n + 1)]
    exact hx
  have hlocalInput :
      localInput ∈
        fieldPrincipalUnits vQ.Completion (n + 1) := by
    obtain ⟨y, hy, hyx⟩ := hxMap
    have hylocal : y = localInput := by
      have hyx' : eC y = x := hyx
      apply eC.injective
      exact hyx'.trans (eC.apply_symm_apply x).symm
    rw [← hylocal]
    exact hy
  have hxMapped :
      Units.map eK.toMonoidHom localInput ∈
        (higherPrincipalUnitGroup
          (padicLocalField q.1).toCompleteDVF (n + 1)).map
          (CompleteDVF.valuationSubringUnitsToFieldUnits
            (padicLocalField q.1).toCompleteDVF) := by
    rw [←
      rationalFinitePlaceFieldPrincipalUnits_map_eq_padicHigherPrincipalUnits
        q (n + 1)]
    exact ⟨localInput, hlocalInput, rfl⟩
  obtain ⟨u, hu, hux⟩ := hxMapped
  have hPadic :
      abelianLocalArtinMonoidHom ℚ_[q.1] T
          (Units.map eK.toMonoidHom localInput) = 1 := by
    rw [← hux]
    simpa only [standardLubinTateUnitFactorFieldUnit] using
      (padicMultiplicativeAbelianLocalArtin_eq_one_of_mem_higherPrincipalUnitGroup
        q.1 n u hu)
  simpa only [T, eK, localInput, eC, vQ, v] using hPadic

/-- The chosen ramified finite-place Artin value, with the cyclotomic level
and its instance arguments frozen behind a named boundary. -/
 noncomputable def rationalPrimePowerChosenFinitePlaceArtinValue
    (q : Nat.Primes) (n : ℕ)
    (x :
      ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ) :
    KummerTheory.rationalCyclotomicLevel
          (rationalCyclotomicPrincipalPrimeModulus q n) ≃ₐ[ℚ]
        KummerTheory.rationalCyclotomicLevel
          (rationalCyclotomicPrincipalPrimeModulus q n) :=
  chosenFinitePlaceArtinMonoidHom
    (K := ℚ)
    (L :=
      KummerTheory.rationalCyclotomicLevel
        (rationalCyclotomicPrincipalPrimeModulus q n))
    (RayClass.rationalPrime q) x

/-- The standard `q`-adic calculation evaluated on the canonical input used
by the finite-place Artin construction. -/
private theorem rationalPrimePowerFinitePlaceLocalInputPadicArtin_eq_one
    (q : Nat.Primes) (n : ℕ)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    abelianLocalArtinMonoidHom ℚ_[q.1]
        (RationalCyclotomicPrincipalPrimePadicLevel q n)
        (Units.map
          (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
          (finitePlaceLocalArtinInput
            (RayClass.rationalPrime q) x)) = 1 := by
  change
    abelianLocalArtinMonoidHom ℚ_[q.1]
        (RationalCyclotomicPrincipalPrimePadicLevel q n)
        (Units.map
          (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm x)) = 1
  exact rationalPrimePowerPadicAbelianLocalArtin_eq_one q n x hx

/-- The normalized local calculation, transported through the decomposition
group inclusion.  This bridge contains no semilinear instance search. -/
private theorem rationalPrimePowerFinitePlaceArtinOfExtension_eq_one
    (q : Nat.Primes) (n : ℕ)
    (x :
      ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    finitePlaceArtinMonoidHomOfExtension
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel
          (rationalCyclotomicPrincipalPrimeModulus q n))
        (RayClass.rationalPrime q)
        (rationalCyclotomicChosenFinitePlaceExtension
          (rationalCyclotomicPrincipalPrimeModulus q n)
          (RayClass.rationalPrime q)) x = 1 := by
  exact
    rationalCyclotomicPrincipalPrime_finitePlaceArtinOfExtension_eq_one_of_padic
      q n x
      (rationalPrimePowerFinitePlaceLocalInputPadicArtin_eq_one q n x hx)

set_option maxHeartbeats 12000000 in
/-- The local semilinear calculation for a ramified prime-power level.  Its
statement only exposes the named global Artin value. -/
private theorem
    rationalPrimePowerChosenFinitePlaceArtinValue_eq_one_of_mem_localHigherUnitGroup
    (q : Nat.Primes) (n : ℕ)
    (x :
      ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    rationalPrimePowerChosenFinitePlaceArtinValue q n x = 1 := by
  unfold rationalPrimePowerChosenFinitePlaceArtinValue
    chosenFinitePlaceArtinMonoidHom
  exact rationalPrimePowerFinitePlaceArtinOfExtension_eq_one q n x hx

set_option maxHeartbeats 12000000 in
/-- A principal unit of depth `n + 1` has trivial chosen finite-place
Artin symbol in the genuine `q ^ (n + 1)`-st rational cyclotomic level. -/
theorem
    rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup
    (q : Nat.Primes) (n : ℕ)
    (x :
      ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L :=
          KummerTheory.rationalCyclotomicLevel
            (rationalCyclotomicPrincipalPrimeModulus q n))
        (RayClass.rationalPrime q) x =
      1 := by
  exact rationalPrimePowerChosenFinitePlaceArtinValue_eq_one_of_mem_localHigherUnitGroup
      q n x hx

/-- The positive-depth form of the prime-power calculation.  Eliminating
the successor before introducing a cyclotomic level avoids transporting its
dependent field and instance data later in the full-level coordinate proof. -/
private theorem
    rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup_pos
    (q : Nat.Primes) (k : ℕ) (hk : k ≠ 0)
    (mp : ℕ+) (hmp : (mp : ℕ) = q.1 ^ k)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q) k) :
    chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel mp)
        (RayClass.rationalPrime q) x = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hlevel :
      mp = rationalCyclotomicPrincipalPrimeModulus q n := by
    apply Subtype.ext
    exact hmp
  subst mp
  exact
    rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup
      q n x hx

/-- A valuation-zero input away from a named cyclotomic level has trivial
chosen Artin value.  Keeping the level as a positive-natural variable makes
the instance owner identical on both sides of the imported calculation. -/
private theorem rationalCyclotomicRayNormAwayChosenFinitePlaceArtin_eq_one
    (mp : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (mp : ℕ))
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hzero : rationalCyclotomicArtinLocalExponent q x = 0) :
    chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel mp)
        (RayClass.rationalPrime q) x = 1 := by
  exact
    chosenFinitePlaceArtinMonoidHom_eq_one_of_not_dvd_of_localExponent_eq_zero
      mp q hq x hzero

end PrimePowerCalculation

/-- Membership in a rational local higher-unit group forces the normalized
cyclotomic Artin exponent to vanish.  This boundary keeps the completion and
valuation expansion out of the full cyclotomic-coordinate calculation. -/
private theorem
    rationalCyclotomicRayNormLocalExponent_eq_zero_of_mem_localHigherUnitGroup
    (q : Nat.Primes) (n : ℕ)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q) n) :
    rationalCyclotomicArtinLocalExponent q x = 0 := by
  change
    IsNonarchimedeanLocalField.valuationMap
        (HeightOneSpectrum.adicAbv ℚ
          (RayClass.rationalPrime q)).Completion
        (Additive.ofMul
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm x)) =
      0
  exact
    _root_.GlobalClassFieldTheory.GlobalClassFields.finitePlaceCompletion_valuationMap_eq_zero_of_mem_localHigherUnitGroup
      (K := ℚ) (RayClass.rationalPrime q) n x hx

set_option maxHeartbeats 3000000 in
/-- The rational ray-class higher-unit group at `q` consists of actual
local norms from the chosen completion of the genuine cyclotomic level. -/
theorem
    rationalCyclotomicLevel_localHigherUnitGroup_le_chosenLocalNorm
    (m : ℕ+) (q : Nat.Primes) :
    RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q)
        (RayClass.rationalFiniteModulus (m : ℕ)
          (RayClass.rationalPrime q)) ≤
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel m)
        (RayClass.rationalPrime q) := by
  intro x hxMod
  rw [← chosenFinitePlaceArtinMonoidHom_ker,
    MonoidHom.mem_ker]
  have hx :
      x ∈ RayClass.localHigherUnitGroup
        (RayClass.rationalPrime q)
        ((m : ℕ).factorization q.1) := by
    simpa only [RayClass.rationalFiniteModulus_apply,
      RayClass.natGenerator_rationalPrime] using hxMod
  let L := KummerTheory.rationalCyclotomicLevel m
  let : IsCyclotomicExtension {(m : ℕ)} ℚ L := by
    simpa only [L] using
      KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension m
  let : FiniteDimensional ℚ L :=
    rationalCyclotomicLevelFiniteDimensional m
  let : IsAbelianGalois ℚ L :=
    rationalCyclotomicLevelIsAbelianGalois m
  let σ : Gal(L / ℚ) :=
    chosenFinitePlaceArtinMonoidHom
      (K := ℚ) (L := L) (RayClass.rationalPrime q) x
  apply
    (IsCyclotomicExtension.Rat.galEquivZMod
      (m : ℕ) L).injective
  apply Units.ext
  let e :=
    ZMod.equivPi (n := (m : ℕ)) m.2.ne'
  apply e.injective
  funext r
  have hrPrime : r.1.Prime :=
    Nat.prime_of_mem_primeFactors r.2
  let p : Nat.Primes := ⟨r.1, hrPrime⟩
  let k := (m : ℕ).factorization p.1
  have hpDvd :
      p.1 ∣ (m : ℕ) :=
    Nat.dvd_of_mem_primeFactors r.2
  have hkNe : k ≠ 0 :=
    (p.2.factorization_pos_of_dvd m.ne_zero hpDvd).ne'
  have hpow : p.1 ^ k ∣ (m : ℕ) :=
    (p.2.pow_dvd_iff_le_factorization m.2.ne').2 le_rfl
  let mp : ℕ+ :=
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩
  let P := KummerTheory.rationalCyclotomicLevel mp
  have hmp : (mp : ℕ) = p.1 ^ k := rfl
  have hAwayDvd (hpq : p ≠ q) : ¬ q.1 ∣ (mp : ℕ) := by
    change ¬ q.1 ∣ p.1 ^ k
    have hqNotDvdP : ¬ q.1 ∣ p.1 := by
      intro hqp
      rcases (Nat.dvd_prime p.2).1 hqp with hqOne | hqpEq
      · exact q.2.ne_one hqOne
      · exact hpq (Subtype.ext hqpEq.symm)
    have hqCoprimeP : Nat.Coprime q.1 p.1 :=
      q.2.coprime_iff_not_dvd.mpr hqNotDvdP
    exact q.2.coprime_iff_not_dvd.mp (hqCoprimeP.pow_right k)
  let : NumberField P :=
    KummerTheory.rationalCyclotomicLevel_numberField mp
  let : IsCyclotomicExtension {p.1 ^ k} ℚ P := by
    rw [← hmp]
    simpa only [P] using
      KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension mp
  let : FiniteDimensional ℚ P :=
    rationalCyclotomicLevelFiniteDimensional mp
  let : IsAbelianGalois ℚ P :=
    rationalCyclotomicLevelIsAbelianGalois mp
  let χ : Gal(P / ℚ) ≃* (ZMod (p.1 ^ k))ˣ :=
    IsCyclotomicExtension.Rat.galEquivZMod
      (p.1 ^ k) P
  have hFL : P ≤ L := by
    simpa only [P] using
      (KummerTheory.rationalCyclotomicLevel_mono
        (m := mp) (n := m) hpow)
  let algFL : Algebra P L :=
    RingHom.toAlgebra
      (IntermediateField.inclusion hFL).toRingHom
  let : SMul P L :=
    @Algebra.toSMul P L _ _ algFL
  let : Algebra P L := algFL
  let : IsScalarTower ℚ P L :=
    IsScalarTower.of_algHom (IntermediateField.inclusion hFL)
  have hrestrict :
      σ.restrictNormal P =
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel mp)
          (RayClass.rationalPrime q) x := by
    change
      (AlgEquiv.restrictNormalHom
          (KummerTheory.rationalCyclotomicLevel mp))
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ) (L := L) (RayClass.rationalPrime q) x) =
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel mp)
          (RayClass.rationalPrime q) x
    exact
      DFunLike.congr_fun
        (chosenFinitePlaceArtinMonoidHom_restrict_tower
          (K := ℚ) (L := L)
          (E := KummerTheory.rationalCyclotomicLevel mp)
          (RayClass.rationalPrime q))
        x
  have hcharacterRestrict :
      χ (σ.restrictNormal P) =
        χ (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L := KummerTheory.rationalCyclotomicLevel mp)
            (RayClass.rationalPrime q) x) :=
    congrArg χ hrestrict
  have hprojection :
      ZMod.unitsMap hpow
          (IsCyclotomicExtension.Rat.galEquivZMod
            (m : ℕ) L σ) =
        χ (σ.restrictNormal P) :=
    (IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply
      (m : ℕ) L P
      hpow σ).symm
  have hcoordinate :
      ZMod.unitsMap hpow
          (IsCyclotomicExtension.Rat.galEquivZMod
            (m : ℕ) L σ) =
        1 := by
    refine hprojection.trans ?_
    by_cases hpq : p = q
    · subst q
      have hArtinF :
          chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := KummerTheory.rationalCyclotomicLevel mp)
              (RayClass.rationalPrime p) x = 1 := by
        exact
          rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup_pos
            p k hkNe mp hmp x hx
      have hArtinCharacter :
          χ (chosenFinitePlaceArtinMonoidHom
                (K := ℚ)
                (L := KummerTheory.rationalCyclotomicLevel mp)
                (RayClass.rationalPrime p) x) = 1 := by
        calc
          χ (chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := KummerTheory.rationalCyclotomicLevel mp)
              (RayClass.rationalPrime p) x) =
              χ 1 := congrArg χ hArtinF
          _ = 1 := χ.map_one
      exact hcharacterRestrict.trans hArtinCharacter
    · have hzero : rationalCyclotomicArtinLocalExponent q x = 0 :=
        rationalCyclotomicRayNormLocalExponent_eq_zero_of_mem_localHigherUnitGroup
          q ((m : ℕ).factorization q.1) x hx
      have hArtinF :
          chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := KummerTheory.rationalCyclotomicLevel mp)
              (RayClass.rationalPrime q) x = 1 := by
        exact
          rationalCyclotomicRayNormAwayChosenFinitePlaceArtin_eq_one
            mp q (hAwayDvd hpq) x hzero
      have hArtinCharacter :
          χ (chosenFinitePlaceArtinMonoidHom
                (K := ℚ)
                (L := KummerTheory.rationalCyclotomicLevel mp)
                (RayClass.rationalPrime q) x) = 1 := by
        calc
          χ (chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := KummerTheory.rationalCyclotomicLevel mp)
              (RayClass.rationalPrime q) x) =
              χ 1 := congrArg χ hArtinF
          _ = 1 := χ.map_one
      exact hcharacterRestrict.trans hArtinCharacter
  have heval (z : ZMod (m : ℕ)) :
      e z r =
        ZMod.castHom hpow (ZMod (p.1 ^ k)) z := by
    change
      ((Pi.evalRingHom
          (fun s : (m : ℕ).primeFactors =>
            ZMod (s.1 ^ (m : ℕ).factorization s.1)) r).comp
        e.toRingHom) z =
          ZMod.castHom hpow (ZMod (p.1 ^ k)) z
    exact RingHom.congr_fun (Subsingleton.elim _ _) z
  rw [map_one, heval, heval]
  simpa only [p, k, ZMod.unitsMap_val,
    ZMod.castHom_apply, map_one, Units.val_one] using
    congrArg
      (fun u : (ZMod (p.1 ^ k))ˣ =>
        (u : ZMod (p.1 ^ k)))
      hcoordinate

end FinitePlaceLocalCalculation

/-- At every finite rational place, the local higher-unit group prescribed
by `(m)` lies in the chosen local norm subgroup of `ℚ(μ_m)`. -/
theorem rationalCyclotomicLevel_rationalModulus_localNorm
    (m : ℕ+)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    RayClass.localHigherUnitGroup v
        (RayClass.rationalFiniteModulus (m : ℕ) v) ≤
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel m) v := by
  let q : Nat.Primes :=
    Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v
  have hv :
      RayClass.rationalPrime q = v := by
    change
      (Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm
          ((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ)) v) =
        v
    exact
      (Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm_apply_apply v
  rw [← hv]
  exact
    rationalCyclotomicLevel_localHigherUnitGroup_le_chosenLocalNorm m q

/-- The rational ray congruence subgroup modulo `(m)` is contained in the
genuine idèle-class norm range from the actual cyclotomic level `ℚ(μ_m)`. -/
theorem
    rationalCongruenceSubgroup_le_rationalCyclotomicLevelIdeleClassNormRange
    (m : ℕ) (hm : m ≠ 0) :
    let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
    RayClass.Modulus.congruenceSubgroup
        (RayClass.rationalModulus m) ≤
      (_root_.ideleClassNorm ℚ
        (KummerTheory.rationalCyclotomicLevel mp)).range := by
  dsimp only
  let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
  let L := KummerTheory.rationalCyclotomicLevel mp
  have hlocal :
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        RayClass.localHigherUnitGroup v
            (RayClass.rationalFiniteModulus m v) ≤
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := ℚ) (L := L) v := by
    intro v
    change
      RayClass.localHigherUnitGroup v
          (RayClass.rationalFiniteModulus (mp : ℕ) v) ≤
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel mp) v
    exact rationalCyclotomicLevel_rationalModulus_localNorm mp v
  have hfinite :
      GlobalClassFields.ideleClassNormDefiningModulus
          (K := ℚ) (L := L) ≤
        RayClass.rationalFiniteModulus m :=
    GlobalClassFields.ideleClassNormDefiningModulus_le_of_localHigherUnitGroup_le
        (K := ℚ) (L := L)
        (RayClass.rationalFiniteModulus m) hlocal
  have hmodulus :
      RayClass.Modulus.narrowOfFinite
          (GlobalClassFields.ideleClassNormDefiningModulus
            (K := ℚ) (L := L)) ≤
        RayClass.rationalModulus m := by
    refine ⟨hfinite, ?_⟩
    change
      (Finset.univ : Finset (RayClass.RealPlace ℚ)) ⊆
        Finset.univ
    exact fun _ h => h
  exact
    (GlobalClassFields.rayClassCongruenceSubgroup_antitone
      (K := ℚ) hmodulus).trans
      (GlobalClassFields.ideleClassNormDefiningModulus_isDefiningModulus
          (K := ℚ) (L := L))

/-- The genuine idèle-class norm range from the actual finite cyclotomic
level is exactly the rational ray congruence subgroup modulo `(m)`. -/
theorem
    rationalCyclotomicLevel_ideleClassNorm_range_eq_rationalCongruenceSubgroup
    (m : ℕ) (hm : m ≠ 0) :
    let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
    (_root_.ideleClassNorm ℚ
      (KummerTheory.rationalCyclotomicLevel mp)).range =
      RayClass.Modulus.congruenceSubgroup
        (RayClass.rationalModulus m) := by
  dsimp only
  let : NeZero m := ⟨hm⟩
  let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
  let L := KummerTheory.rationalCyclotomicLevel mp
  let : IsCyclotomicExtension {m} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, Nat.pos_of_ne_zero hm⟩) :=
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      ⟨m, Nat.pos_of_ne_zero hm⟩
  let H :=
    RayClass.Modulus.congruenceSubgroup
      (RayClass.rationalModulus m)
  let N :=
    (_root_.ideleClassNorm ℚ L).range
  have hHN : H ≤ N := by
    simpa only [H, N, L, mp] using
      rationalCongruenceSubgroup_le_rationalCyclotomicLevelIdeleClassNormRange
        m hm
  have hindex : H.index = N.index := by
    calc
      H.index =
          Nat.card
            (IdeleClassGroup ℚ ⧸
              RayClass.Modulus.congruenceSubgroup
                (RayClass.rationalModulus m)) := by
        rw [Subgroup.index_eq_card]
      _ = m.totient :=
        KroneckerWeber.rationalRayClassFieldQuotient_card_eq_totient m hm
      _ = Module.finrank ℚ L := by
        simpa only [L, mp] using
          (IsCyclotomicExtension.Rat.finrank m L).symm
      _ = N.index := by
        simpa only [N] using
          (ideleClassNorm_index_eq_finrank_abelian ℚ L).symm
  apply le_antisymm
  · by_contra hNH
    have hne : H ≠ N := by
      intro hEq
      exact hNH hEq.symm.le
    have hstrict : H < N :=
      lt_of_le_of_ne hHN hne
    have hindexStrict :=
      Subgroup.index_strictAnti hstrict
    rw [hindex] at hindexStrict
    exact (Nat.lt_irrefl _ hindexStrict)
  · exact hHN

/-- The standard cyclotomic field `CyclotomicField m ℚ` has the same
actual idèle-class norm range, namely the rational ray congruence subgroup
modulo `(m)`. -/
theorem
    rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup
    (m : ℕ) (hm : m ≠ 0) :
    (_root_.ideleClassNorm ℚ
      (CyclotomicField m ℚ)).range =
      RayClass.Modulus.congruenceSubgroup
        (RayClass.rationalModulus m) := by
  let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
  let L := KummerTheory.rationalCyclotomicLevel mp
  let C := CyclotomicField m ℚ
  let : NeZero m := ⟨hm⟩
  let : IsCyclotomicExtension {m} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, Nat.pos_of_ne_zero hm⟩) :=
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      ⟨m, Nat.pos_of_ne_zero hm⟩
  let : IsCyclotomicExtension {m} ℚ C :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let e : L ≃ₐ[ℚ] C :=
    IsCyclotomicExtension.algEquiv {m} ℚ L C
  calc
    (_root_.ideleClassNorm ℚ C).range =
        (_root_.ideleClassNorm ℚ L).range := by
      simpa only [ordinaryIdeleClassNorm_range_eq_relative] using
        (ideleClassNorm_range_algEquiv
          (K := ℚ) e)
    _ =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.rationalModulus m) := by
      simpa only [L, mp] using
        rationalCyclotomicLevel_ideleClassNorm_range_eq_rationalCongruenceSubgroup
          m hm

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.RationalRayClassFieldCyclotomic
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# The rational ray class field as an actual cyclotomic field

For a nonzero natural number `m`, the selected ray class field for the
rational modulus `(m)` is isomorphic over `ℚ` to the actual cyclotomic
field `CyclotomicField m ℚ`.

The field comparison is obtained from the exact idèle-class norm-range
equality.  We also retain the topological content of global reciprocity:

`Gal(ℚ(μ_m) / ℚ) ≃ₜ* C_ℚ / C_ℚ^m`.

Thus the result is an equality of actual class fields and not merely an
equality of degrees or an abstract comparison of finite groups.
-/

open scoped Classical IsMulCommutative NumberField Cyclotomic

noncomputable section

namespace KroneckerWeber

open GlobalClassFieldTheory
open GlobalClassFieldTheory.GlobalClassFields
open GlobalClassFieldTheory.Reciprocity
open NumberField IsDedekindDomain

noncomputable local instance rationalCyclotomicLevelIsAbelianGalois
    (n : ℕ+) :
    IsAbelianGalois ℚ (KummerTheory.rationalCyclotomicLevel n) :=
  IsCyclotomicExtension.isAbelianGalois {(n : ℕ)} ℚ
    (KummerTheory.rationalCyclotomicLevel n)

 noncomputable def
    galoisContinuousMulEquivRayClassGroupOfNormRangeEq
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L]
    (r : RayClass.Modulus ℚ)
    (h : (_root_.ideleClassNorm ℚ L).range =
      RayClass.Modulus.congruenceSubgroup r) :
    Gal(L / ℚ) ≃ₜ* RayClass.RayClassGroup r := by
  letI : (_root_.ideleClassNorm ℚ L).range.Normal :=
    h ▸ inferInstance
  letI : DiscreteTopology (RayClass.RayClassGroup r) :=
    QuotientGroup.discreteTopology
      (RayClass.isOpen_congruenceSubgroup r)
  let reciprocity :
      Gal(L / ℚ) ≃*
        (IdeleClassGroup ℚ ⧸
          (_root_.ideleClassNorm ℚ L).range) :=
    AddEquiv.toMultiplicative (globalReciprocityEquiv ℚ L)
  exact
    { reciprocity.trans
        (QuotientGroup.quotientMulEquivOfEq h) with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

private theorem quotientMulEquivOfNormRangeEq_globalNormResidue
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L]
    (H : Subgroup (IdeleClassGroup ℚ))
    [(_root_.ideleClassNorm ℚ L).range.Normal] [H.Normal]
    (h : (_root_.ideleClassNorm ℚ L).range = H)
    (c : IdeleClassGroup ℚ) :
    QuotientGroup.quotientMulEquivOfEq h
        (Additive.toMul
          ((globalNormResidueEquiv ℚ L).symm
            (Additive.ofMul
              (globalNormResidueMonoidHom ℚ L c)))) =
      QuotientGroup.mk' H c := by
  have hNormResidue :
      Additive.ofMul (globalNormResidueMonoidHom ℚ L c) =
        globalNormResidueEquiv ℚ L
          (Additive.ofMul
            (QuotientGroup.mk'
              (_root_.ideleClassNorm ℚ L).range c)) :=
    congrArg (fun σ => Additive.ofMul σ)
      (globalNormResidueMonoidHom_apply ℚ L c)
  calc
    _ = QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            ((globalNormResidueEquiv ℚ L).symm
              (globalNormResidueEquiv ℚ L
                (Additive.ofMul
                  (QuotientGroup.mk'
                    (_root_.ideleClassNorm ℚ L).range c))))) :=
      congrArg
        (fun τ =>
          QuotientGroup.quotientMulEquivOfEq h
            (Additive.toMul
              ((globalNormResidueEquiv ℚ L).symm τ)))
        hNormResidue
    _ = QuotientGroup.mk' H c := by
      rw [AddEquiv.symm_apply_apply]
      exact QuotientGroup.quotientMulEquivOfEq_mk h c

private theorem
    galoisContinuousMulEquivRayClassGroupOfNormRangeEq_globalNormResidue
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L]
    (r : RayClass.Modulus ℚ)
    (h : (_root_.ideleClassNorm ℚ L).range =
      RayClass.Modulus.congruenceSubgroup r)
    (c : IdeleClassGroup ℚ) :
    galoisContinuousMulEquivRayClassGroupOfNormRangeEq L r h
        (globalNormResidueMonoidHom ℚ L c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup r) c := by
  let : (_root_.ideleClassNorm ℚ L).range.Normal :=
    h ▸ inferInstance
  change
    QuotientGroup.quotientMulEquivOfEq h
        (Additive.toMul
          ((globalNormResidueEquiv ℚ L).symm
            (Additive.ofMul
              (globalNormResidueMonoidHom ℚ L c)))) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup r) c
  exact
    quotientMulEquivOfNormRangeEq_globalNormResidue
      L (RayClass.Modulus.congruenceSubgroup r) h c

/-- Conjugating an automorphism between two actual singleton
cyclotomic extensions preserves its exponent on primitive roots. -/
theorem galEquivZMod_autCongr
    (m : ℕ) [NeZero m]
    (A B : Type*) [Field A] [NumberField A]
    [Field B] [NumberField B]
    [IsCyclotomicExtension {m} ℚ A]
    [IsCyclotomicExtension {m} ℚ B]
    (e : A ≃ₐ[ℚ] B)
    (σ : Gal(A / ℚ)) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m B (AlgEquiv.autCongr e σ) =
      IsCyclotomicExtension.Rat.galEquivZMod
        m A σ := by
  let ζ : A :=
    IsCyclotomicExtension.zeta m ℚ A
  have hζ : IsPrimitiveRoot ζ m :=
    IsCyclotomicExtension.zeta_spec m ℚ A
  have hζB : IsPrimitiveRoot (e ζ) m :=
    hζ.map_of_injective e.injective
  suffices
      (e ζ) ^
          (IsCyclotomicExtension.Rat.galEquivZMod
            m B (AlgEquiv.autCongr e σ)).val.val =
        (e ζ) ^
          (IsCyclotomicExtension.Rat.galEquivZMod
            m A σ).val.val by
    rw [
      (hζB.isOfFinOrder (NeZero.ne m)).pow_inj_mod,
      ← hζB.eq_orderOf,
      ← ZMod.natCast_eq_natCast_iff',
      ZMod.natCast_val,
      ZMod.natCast_val,
      ZMod.cast_id'] at this
    rwa [Units.ext_iff]
  calc
    (e ζ) ^
          (IsCyclotomicExtension.Rat.galEquivZMod
            m B (AlgEquiv.autCongr e σ)).val.val =
        (AlgEquiv.autCongr e σ) (e ζ) := by
      symm
      exact
        IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
          m B (AlgEquiv.autCongr e σ) hζB.pow_eq_one
    _ = e (σ ζ) := by
      simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
        e.symm_apply_apply]
    _ =
        e
          (ζ ^
            (IsCyclotomicExtension.Rat.galEquivZMod
              m A σ).val.val) := by
      rw [
        IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
          m A σ hζ.pow_eq_one]
    _ =
        (e ζ) ^
          (IsCyclotomicExtension.Rat.galEquivZMod
            m A σ).val.val := by
      rw [map_pow]

section NonzeroOrder

variable (m : ℕ) [NeZero m]

local instance : NeZero (m : ℚ) :=
  ⟨by exact_mod_cast (NeZero.ne m)⟩

noncomputable local instance :
    NumberField
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨m, NeZero.pos m⟩

noncomputable local instance :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩) :=
  rationalCyclotomicLevelIsAbelianGalois
    ⟨m, NeZero.pos m⟩

noncomputable local instance rationalCyclotomicLevelIsCyclotomicExtensionAtOrder :
    IsCyclotomicExtension {m} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩) := by
  change
    IsCyclotomicExtension
      {((⟨m, NeZero.pos m⟩ : ℕ+) : ℕ)} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩)
  exact
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      ⟨m, NeZero.pos m⟩

noncomputable local instance rationalCyclotomicFieldIsCyclotomicExtension :
    IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
  CyclotomicField.isCyclotomicExtension m ℚ

noncomputable local instance rationalCyclotomicFieldIsAbelianGalois :
    IsAbelianGalois ℚ (CyclotomicField m ℚ) :=
  IsCyclotomicExtension.isAbelianGalois {m} ℚ
    (CyclotomicField m ℚ)

noncomputable local instance rationalCyclotomicLevelIdeleClassNormRangeNormal :
    (_root_.ideleClassNorm ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩)).range.Normal := by
  rw [
    rationalCyclotomicLevel_ideleClassNorm_range_eq_rationalCongruenceSubgroup
      m (NeZero.ne m)]
  infer_instance

noncomputable local instance rationalCyclotomicFieldIdeleClassNormRangeNormal :
    (_root_.ideleClassNorm ℚ (CyclotomicField m ℚ)).range.Normal := by
  rw [
    rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup
      m (NeZero.ne m)]
  infer_instance

/-- The internal finite level of the rational cyclotomic closure is
isomorphic over `ℚ` to mathlib's concrete cyclotomic field of the same
order. -/
noncomputable def rationalCyclotomicLevelAlgEquivCyclotomicField
    :
    KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩ ≃ₐ[ℚ]
      CyclotomicField m ℚ := by
  exact
    IsCyclotomicExtension.algEquiv {m} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩)
      (CyclotomicField m ℚ)

/-- A normalized local element of order one at the rational prime `q`.
It is the inverse of the rational uniformizer in the absolute-value
completion, transported to the adic-completion model used by idèles. -/
noncomputable def rationalPrimeArithmeticFrobeniusLocalInput
    (q : Nat.Primes) :
    ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ :=
  finitePlaceCompletionUnitsContinuousMulEquiv
      (RayClass.rationalPrime q)
    ((rationalPrimeFinitePlaceFieldUnit q)⁻¹)

/-- The normalized local input for prime-ideal Artin reciprocity has
inverse-standard valuation exponent one. -/
theorem rationalPrimeArithmeticFrobeniusLocalInput_valuationMap
    (q : Nat.Primes) :
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
        (HeightOneSpectrum.adicAbv ℚ
          (RayClass.rationalPrime q)).Completion
        (Additive.ofMul
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm
            (rationalPrimeArithmeticFrobeniusLocalInput q))) =
      1 := by
  rw [
    rationalPrimeArithmeticFrobeniusLocalInput,
    (finitePlaceCompletionUnitsContinuousMulEquiv
      (RayClass.rationalPrime q)).symm_apply_apply,
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_inv,
    rationalPrimeFinitePlaceFieldUnit_valuationMap]
  norm_num

private theorem
    rationalCyclotomicLevel_chosenFinitePlaceArtin_at_unramifiedPrime
    (m : ℕ) [NeZero m]
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        (chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩)
          (RayClass.rationalPrime q)
          (rationalPrimeArithmeticFrobeniusLocalInput q)) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  calc
    IsCyclotomicExtension.Rat.galEquivZMod
        m
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        (chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩)
          (RayClass.rationalPrime q)
          (rationalPrimeArithmeticFrobeniusLocalInput q)) =
        (ZMod.unitOfCoprime q.1
          (q.2.coprime_iff_not_dvd.mpr hq)) ^
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
            (HeightOneSpectrum.adicAbv ℚ
              (RayClass.rationalPrime q)).Completion
            (Additive.ofMul
              ((finitePlaceCompletionUnitsContinuousMulEquiv
                (RayClass.rationalPrime q)).symm
                (rationalPrimeArithmeticFrobeniusLocalInput q))) := by
      apply
        galEquivZMod_chosenFinitePlaceArtinMonoidHom_of_not_dvd
      change ¬ q.1 ∣ m
      exact hq
    _ = ZMod.unitOfCoprime q.1
          (q.2.coprime_iff_not_dvd.mpr hq) := by
      rw [
        rationalPrimeArithmeticFrobeniusLocalInput_valuationMap,
        zpow_one]

/-- At an unramified rational prime `q ∤ m`, the actual global
norm-residue symbol on the normalized one-place prime idèle acts on the
internal `m`-th cyclotomic level by the direct exponent `q`. -/
theorem
    rationalCyclotomicLevel_globalNormResidue_at_unramifiedPrime
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        (globalNormResidueMonoidHom
          ℚ
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩)
          (IdeleGroup.finitePlaceIdeleClass
            (RayClass.rationalPrime q)
            (rationalPrimeArithmeticFrobeniusLocalInput q))) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  have hglobal :
      globalNormResidueMonoidHom ℚ
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩)
          (IdeleGroup.finitePlaceIdeleClass
            (RayClass.rationalPrime q)
            (rationalPrimeArithmeticFrobeniusLocalInput q)) =
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩)
          (RayClass.rationalPrime q)
          (rationalPrimeArithmeticFrobeniusLocalInput q) :=
    DFunLike.congr_fun
      (globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        (RayClass.rationalPrime q))
      (rationalPrimeArithmeticFrobeniusLocalInput q)
  calc
    _ = IsCyclotomicExtension.Rat.galEquivZMod
          m
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L := KummerTheory.rationalCyclotomicLevel
              ⟨m, NeZero.pos m⟩)
            (RayClass.rationalPrime q)
            (rationalPrimeArithmeticFrobeniusLocalInput q)) :=
      congrArg
        (IsCyclotomicExtension.Rat.galEquivZMod
          m
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩))
        hglobal
    _ = ZMod.unitOfCoprime q.1
          (q.2.coprime_iff_not_dvd.mpr hq) :=
      rationalCyclotomicLevel_chosenFinitePlaceArtin_at_unramifiedPrime
        m q hq

/-- Topological global reciprocity for the actual finite level inside the
rational cyclotomic closure.  The target is the idelic rational ray class
group modulo `(m)`, transported along the exact norm-range equality. -/
noncomputable def
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup
    :
    Gal(
        KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩ / ℚ) ≃ₜ*
      RayClass.RayClassGroup (RayClass.rationalModulus m) :=
  galoisContinuousMulEquivRayClassGroupOfNormRangeEq
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩)
      (RayClass.rationalModulus m)
      (rationalCyclotomicLevel_ideleClassNorm_range_eq_rationalCongruenceSubgroup
        m (NeZero.ne m))

/-- Evaluation of finite-level rational cyclotomic reciprocity is inverse
global norm-residue reciprocity followed by the exact ray norm-range
transport. -/
@[simp]
theorem
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup_apply
    (σ :
      Gal(
        KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩ / ℚ)) :
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup
        m σ =
      QuotientGroup.quotientMulEquivOfEq
          (rationalCyclotomicLevel_ideleClassNorm_range_eq_rationalCongruenceSubgroup
            m (NeZero.ne m))
        (Additive.toMul
          ((globalNormResidueEquiv
              ℚ
              (KummerTheory.rationalCyclotomicLevel
                ⟨m, NeZero.pos m⟩)).symm
            (Additive.ofMul σ))) := by
  rfl

/-- On an idèle-class representative, finite-level cyclotomic reciprocity
is the actual global norm-residue symbol followed by its rational ray
class modulo `(m)`. -/
theorem
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup_globalNormResidue
    (c : IdeleClassGroup ℚ) :
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup
        m
        (globalNormResidueMonoidHom
          ℚ
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩) c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.rationalModulus m)) c := by
  rw [
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup_apply]
  apply
    quotientMulEquivOfNormRangeEq_globalNormResidue

/-- Inverse finite-level cyclotomic reciprocity sends the ray class of an
idèle class back to its genuine global norm-residue symbol. -/
theorem
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup_symm_mk
    (c : IdeleClassGroup ℚ) :
    (rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup
        m).symm
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.rationalModulus m)) c) =
      globalNormResidueMonoidHom
        ℚ
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩) c := by
  apply
    (rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup
      m).injective
  rw [
    (rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup
      m).apply_symm_apply,
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup_globalNormResidue]

/-- The inverse ray reciprocity image of the normalized one-place class at
an unramified rational prime has direct cyclotomic exponent `q`.  This
places the actual global map, its ray quotient, and the Frobenius
normalization on one literal finite cyclotomic field. -/
theorem
    rationalCyclotomicLevel_rayReciprocity_at_unramifiedPrime
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        ((rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup
            m).symm
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.rationalModulus m))
            (IdeleGroup.finitePlaceIdeleClass
              (RayClass.rationalPrime q)
              (rationalPrimeArithmeticFrobeniusLocalInput q)))) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  rw [
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup_symm_mk,
    rationalCyclotomicLevel_globalNormResidue_at_unramifiedPrime
      m q hq]

/-- The actual arithmetic Frobenius at `q` on the concrete cyclotomic
field, obtained by transporting the genuine global one-place Artin
symbol from the internal cyclotomic level. -/
noncomputable def rationalCyclotomicPrimeArithmeticFrobenius
    (q : Nat.Primes) :
    Gal(CyclotomicField m ℚ / ℚ) := by
  let mp : ℕ+ := ⟨m, NeZero.pos m⟩
  let L : Type := KummerTheory.rationalCyclotomicLevel mp
  let : NumberField L :=
    KummerTheory.rationalCyclotomicLevel_numberField mp
  let : FiniteDimensional ℚ L :=
    rationalCyclotomicPrincipalPrimeLevelFiniteDimensional mp
  let : IsAbelianGalois ℚ L :=
    rationalCyclotomicLevelIsAbelianGalois mp
  exact
    AlgEquiv.autCongr
      (rationalCyclotomicLevelAlgEquivCyclotomicField m)
      (globalNormResidueMonoidHom
        ℚ L
        (IdeleGroup.finitePlaceIdeleClass
          (RayClass.rationalPrime q)
          (rationalPrimeArithmeticFrobeniusLocalInput q)))

/-- For `q ∤ m`, the actual arithmetic Frobenius on
`CyclotomicField m ℚ` is the direct-`q` automorphism
`ζ ↦ ζ ^ q`; no inverse appears. -/
theorem rationalCyclotomicPrimeArithmeticFrobenius_galEquivZMod
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m (CyclotomicField m ℚ)
        (rationalCyclotomicPrimeArithmeticFrobenius m q) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  let mp : ℕ+ := ⟨m, NeZero.pos m⟩
  let L : Type := KummerTheory.rationalCyclotomicLevel mp
  let : NumberField L :=
    KummerTheory.rationalCyclotomicLevel_numberField mp
  let : IsCyclotomicExtension {m} ℚ L := by
    change
      IsCyclotomicExtension {m} ℚ
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
    exact rationalCyclotomicLevelIsCyclotomicExtensionAtOrder m
  let : FiniteDimensional ℚ L :=
    rationalCyclotomicPrincipalPrimeLevelFiniteDimensional mp
  let : IsAbelianGalois ℚ L :=
    rationalCyclotomicLevelIsAbelianGalois mp
  change
    IsCyclotomicExtension.Rat.galEquivZMod
        m (CyclotomicField m ℚ)
        (AlgEquiv.autCongr
          (rationalCyclotomicLevelAlgEquivCyclotomicField m)
          (globalNormResidueMonoidHom
            ℚ L
            (IdeleGroup.finitePlaceIdeleClass
              (RayClass.rationalPrime q)
              (rationalPrimeArithmeticFrobeniusLocalInput q)))) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq)
  rw [
    galEquivZMod_autCongr,
    rationalCyclotomicLevel_globalNormResidue_at_unramifiedPrime
      m q hq]

/-- The selected rational ray class field is the actual cyclotomic field
of the same modulus, as an equivalence of fields over `ℚ`. -/
 noncomputable def rationalRayClassFieldCyclotomicRingEquiv
    :
    rayClassField ℚ (RayClass.rationalModulus m) ≃+*
      CyclotomicField m ℚ := by
  letI : Algebra ℚ
      (rayClassField ℚ (RayClass.rationalModulus m)) :=
    rayClassFieldAlgebraOverOriginal (RayClass.rationalModulus m)
  exact
    (Classical.choice
      ((nonempty_algEquiv_rayClassField_iff_ideleClassNorm_range_eq
          (K := ℚ)
          (CyclotomicField m ℚ)
          (RayClass.rationalModulus m)).2
        (rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup
          m (NeZero.ne m)))).symm.toRingEquiv

/-- A chosen `ℚ`-algebra equivalence from the selected rational ray class
field to the cyclotomic field of the same modulus. -/
noncomputable def rationalRayClassFieldCyclotomicAlgEquiv
    :
    rayClassField ℚ (RayClass.rationalModulus m) ≃ₐ[ℚ]
      CyclotomicField m ℚ := by
  let e := rationalRayClassFieldCyclotomicRingEquiv m
  refine { e with commutes' := ?_ }
  intro q
  exact map_ratCast e q

noncomputable local instance rationalRayClassFieldIsCyclotomicExtension :
    IsCyclotomicExtension {m} ℚ
      (rayClassField ℚ (RayClass.rationalModulus m)) :=
  IsCyclotomicExtension.equiv {m} ℚ (CyclotomicField m ℚ)
    (rationalRayClassFieldCyclotomicAlgEquiv m).symm

noncomputable local instance rationalRayClassFieldIsAbelianGalois :
    IsAbelianGalois ℚ
      (rayClassField ℚ (RayClass.rationalModulus m)) :=
  IsCyclotomicExtension.isAbelianGalois {m} ℚ
    (rayClassField ℚ (RayClass.rationalModulus m))

/-- Transporting the actual norm-residue symbol of the selected rational
ray class field to the concrete cyclotomic realization preserves its
cyclotomic character.  The left side uses the literal conjugation map on
Galois automorphisms, not an abstract identification of finite groups. -/
theorem
    rationalRayClassFieldCyclotomicAlgEquiv_autCongr_globalNormResidue_character
    (c : IdeleClassGroup ℚ) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m (CyclotomicField m ℚ)
        (AlgEquiv.autCongr
          (rationalRayClassFieldCyclotomicAlgEquiv m)
          (globalNormResidueMonoidHom
            ℚ (rayClassField ℚ (RayClass.rationalModulus m)) c)) =
      IsCyclotomicExtension.Rat.galEquivZMod
        m (rayClassField ℚ (RayClass.rationalModulus m))
        (globalNormResidueMonoidHom
          ℚ (rayClassField ℚ (RayClass.rationalModulus m)) c) := by
  let e := rationalRayClassFieldCyclotomicAlgEquiv m
  exact galEquivZMod_autCongr m
    (rayClassField ℚ (RayClass.rationalModulus m))
    (CyclotomicField m ℚ) e
    (globalNormResidueMonoidHom
      ℚ (rayClassField ℚ (RayClass.rationalModulus m)) c)

/-- Monoid-hom form of cyclotomic-character invariance under the selected
ray-class-field/cyclotomic-field realization. -/
theorem
    rationalRayClassFieldCyclotomicAlgEquiv_autCongr_globalNormResidue_character_hom
    :
    ((IsCyclotomicExtension.Rat.galEquivZMod
        m (CyclotomicField m ℚ)).toMonoidHom.comp
      ((AlgEquiv.autCongr
        (rationalRayClassFieldCyclotomicAlgEquiv m)).toMonoidHom.comp
        (globalNormResidueMonoidHom
          ℚ (rayClassField ℚ (RayClass.rationalModulus m))))) =
      ((IsCyclotomicExtension.Rat.galEquivZMod
        m (rayClassField ℚ (RayClass.rationalModulus m))).toMonoidHom.comp
        (globalNormResidueMonoidHom
          ℚ (rayClassField ℚ (RayClass.rationalModulus m)))) := by
  apply MonoidHom.ext
  intro c
  exact
    rationalRayClassFieldCyclotomicAlgEquiv_autCongr_globalNormResidue_character
      m c

/-- Topological global reciprocity for the actual rational cyclotomic
field, with target the rational ray class group modulo `(m)`. -/
noncomputable def
    rationalCyclotomicGaloisContinuousMulEquivRayClassGroup
    :
    Gal(CyclotomicField m ℚ / ℚ) ≃ₜ*
      RayClass.RayClassGroup (RayClass.rationalModulus m) :=
  galoisContinuousMulEquivRayClassGroupOfNormRangeEq
      (CyclotomicField m ℚ) (RayClass.rationalModulus m)
      (rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup
        m (NeZero.ne m))

/-- The ordinary cyclotomic character, retaining the finite Krull
topology on the actual Galois group and the discrete topology on
`(ℤ/mℤ)ˣ`. -/
noncomputable def
    rationalCyclotomicGaloisContinuousMulEquivZModUnits
    :
    Gal(CyclotomicField m ℚ / ℚ) ≃ₜ*
      (ZMod m)ˣ := by
  exact
    { IsCyclotomicExtension.Rat.galEquivZMod
        m (CyclotomicField m ℚ) with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Forgetting topology from the cyclotomic character recovers the
standard `galEquivZMod` map literally. -/
@[simp]
theorem
    rationalCyclotomicGaloisContinuousMulEquivZModUnits_apply
    (σ : Gal(CyclotomicField m ℚ / ℚ)) :
    rationalCyclotomicGaloisContinuousMulEquivZModUnits
        m σ =
      IsCyclotomicExtension.Rat.galEquivZMod
        m (CyclotomicField m ℚ) σ := by
  rfl

/-- Evaluation of rational cyclotomic reciprocity is inverse global
norm-residue reciprocity followed by transport along the exact
cyclotomic norm-range equality. -/
@[simp]
theorem
    rationalCyclotomicGaloisContinuousMulEquivRayClassGroup_apply
    (σ : Gal(CyclotomicField m ℚ / ℚ)) :
    rationalCyclotomicGaloisContinuousMulEquivRayClassGroup
        m σ =
      QuotientGroup.quotientMulEquivOfEq
          (rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup
            m (NeZero.ne m))
        (Additive.toMul
          ((globalNormResidueEquiv
              ℚ (CyclotomicField m ℚ)).symm
            (Additive.ofMul σ))) := by
  rfl

/-- On an idèle-class representative, rational cyclotomic reciprocity
sends the actual global norm-residue symbol to its ray class modulo
`(m)`. -/
theorem
    rationalCyclotomicGaloisContinuousMulEquivRayClassGroup_globalNormResidue
    (c : IdeleClassGroup ℚ) :
    rationalCyclotomicGaloisContinuousMulEquivRayClassGroup
        m
        (globalNormResidueMonoidHom
          ℚ (CyclotomicField m ℚ) c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.rationalModulus m)) c := by
  rw [rationalCyclotomicGaloisContinuousMulEquivRayClassGroup_apply]
  apply
    quotientMulEquivOfNormRangeEq_globalNormResidue

end NonzeroOrder

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.RationalCyclotomicArithmeticReciprocity
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Arithmetic reciprocity for rational cyclotomic ray class fields

This module uses an ordinary rational uniformizer, not its inverse, and
the arithmetic global norm-residue map.  Consequently an unramified
prime `q` acts on roots of unity by the direct power `q`.  The finite
Galois/ray-class comparison is retained as a `ContinuousMulEquiv` with
the native quotient and finite Krull topologies.
-/

open scoped Classical IsMulCommutative NumberField Cyclotomic

noncomputable section

namespace KroneckerWeber

open GlobalClassFieldTheory
open GlobalClassFieldTheory.GlobalClassFields
open GlobalClassFieldTheory.Reciprocity

/-- The ordinary rational uniformizer at `q`, transported to the
adic-completion model used by idèles. -/
noncomputable def rationalPrimeUniformizerLocalInput
    (q : Nat.Primes) :
    ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ :=
  finitePlaceCompletionUnitsContinuousMulEquiv
      (RayClass.rationalPrime q)
    (rationalPrimeFinitePlaceFieldUnit q)

/-- In the absolute-value logarithmic coordinate, an ordinary
uniformizer has value `-1`. -/
theorem rationalPrimeUniformizerLocalInput_valuationMap
    (q : Nat.Primes) :
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
        (NumberField.HeightOneSpectrum.adicAbv ℚ
          (RayClass.rationalPrime q)).Completion
        (Additive.ofMul
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm
            (rationalPrimeUniformizerLocalInput q))) =
      -1 := by
  rw [rationalPrimeUniformizerLocalInput,
    (finitePlaceCompletionUnitsContinuousMulEquiv
      (RayClass.rationalPrime q)).symm_apply_apply,
    rationalPrimeFinitePlaceFieldUnit_valuationMap]

/-- The previously used value-one absolute-logarithmic input is the
inverse of the ordinary uniformizer. -/
theorem rationalPrimeArithmeticFrobeniusLocalInput_eq_inv_uniformizer
    (q : Nat.Primes) :
    rationalPrimeArithmeticFrobeniusLocalInput q =
      (rationalPrimeUniformizerLocalInput q)⁻¹ := by
  rw [rationalPrimeArithmeticFrobeniusLocalInput,
    rationalPrimeUniformizerLocalInput, map_inv]

section NonzeroOrder

variable (m : ℕ) [NeZero m]

local instance : NeZero (m : ℚ) :=
  ⟨by exact_mod_cast (NeZero.ne m)⟩

noncomputable local instance :
    NumberField
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨m, NeZero.pos m⟩

noncomputable local instance
    rationalCyclotomicArithmeticLevelIsCyclotomicExtension :
    IsCyclotomicExtension {m} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩) := by
  change
    IsCyclotomicExtension
      {((⟨m, NeZero.pos m⟩ : ℕ+) : ℕ)} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩)
  exact
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension _

noncomputable local instance
    rationalCyclotomicArithmeticLevelIsAbelianGalois :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, NeZero.pos m⟩) :=
  IsCyclotomicExtension.isAbelianGalois {m} ℚ _

/-- Arithmetic reciprocity on the ordinary uniformizer agrees
literally with geometric reciprocity on its inverse.  This equality
fixes the normalization independently of the cyclotomic character. -/
theorem
    arithmeticGlobalNormResidue_uniformizer_eq_globalNormResidue_inverseUniformizer
    (q : Nat.Primes) :
    arithmeticGlobalNormResidueMonoidHom
        ℚ
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        (IdeleGroup.finitePlaceIdeleClass
          (RayClass.rationalPrime q)
          (rationalPrimeUniformizerLocalInput q)) =
      globalNormResidueMonoidHom
        ℚ
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        (IdeleGroup.finitePlaceIdeleClass
          (RayClass.rationalPrime q)
          (rationalPrimeArithmeticFrobeniusLocalInput q)) := by
  let n : ℕ+ := ⟨m, NeZero.pos m⟩
  let g : IdeleClassGroup ℚ →*
      Gal(KummerTheory.rationalCyclotomicLevel n / ℚ) :=
    globalNormResidueMonoidHom ℚ (KummerTheory.rationalCyclotomicLevel n)
  let i : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ →*
      IdeleClassGroup ℚ :=
    IdeleGroup.finitePlaceIdeleClass (RayClass.rationalPrime q)
  let u : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ :=
    rationalPrimeUniformizerLocalInput q
  calc
    arithmeticGlobalNormResidueMonoidHom
        ℚ (KummerTheory.rationalCyclotomicLevel n) (i u) =
        (g (i u))⁻¹ :=
      arithmeticGlobalNormResidueMonoidHom_apply
        ℚ (KummerTheory.rationalCyclotomicLevel n) (i u)
    _ = g (i (u⁻¹)) := (map_inv (g.comp i) u).symm
    _ = g (i (rationalPrimeArithmeticFrobeniusLocalInput q)) :=
      congrArg (g.comp i)
        (rationalPrimeArithmeticFrobeniusLocalInput_eq_inv_uniformizer q).symm

/-- At `q ∤ m`, the arithmetic global norm-residue symbol of the
ordinary one-place uniformizer is arithmetic Frobenius `ζ ↦ ζ ^ q`. -/
theorem
    rationalCyclotomicLevel_arithmeticGlobalNormResidue_at_unramifiedPrime
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        (arithmeticGlobalNormResidueMonoidHom
          ℚ
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩)
          (IdeleGroup.finitePlaceIdeleClass
            (RayClass.rationalPrime q)
            (rationalPrimeUniformizerLocalInput q))) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  rw [
    arithmeticGlobalNormResidue_uniformizer_eq_globalNormResidue_inverseUniformizer
      m,
    rationalCyclotomicLevel_globalNormResidue_at_unramifiedPrime
      m q hq]

/-- Arithmetic-Frobenius-normalized topological reciprocity for the actual finite
cyclotomic level inside the fixed rational separable closure. -/
noncomputable def
    rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup
    :
    Gal(
        KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩ / ℚ) ≃ₜ*
      RayClass.RayClassGroup (RayClass.rationalModulus m) := by
  exact
    (commutativeGroupInversionContinuousMulEquiv
      (Gal(
        KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩ / ℚ))).trans
      (rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup m)

/-- Arithmetic reciprocity sends the arithmetic norm-residue symbol
of an idèle class to its genuine rational ray class. -/
theorem
    rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup_arithmeticGlobalNormResidue
    (c : IdeleClassGroup ℚ) :
    rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup
        m
        (arithmeticGlobalNormResidueMonoidHom
          ℚ
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩) c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.rationalModulus m)) c := by
  change
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup m
        ((arithmeticGlobalNormResidueMonoidHom
          ℚ
          (KummerTheory.rationalCyclotomicLevel
            ⟨m, NeZero.pos m⟩) c)⁻¹) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.rationalModulus m)) c
  rw [
    arithmeticGlobalNormResidueMonoidHom_apply,
    inv_inv,
    rationalCyclotomicLevelGaloisContinuousMulEquivRayClassGroup_globalNormResidue]

/-- Inverse arithmetic ray reciprocity sends the ray class of an
idèle class back to its arithmetic global norm-residue symbol. -/
theorem
    rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup_symm_mk
    (c : IdeleClassGroup ℚ) :
    (rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup
        m).symm
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.rationalModulus m)) c) =
      arithmeticGlobalNormResidueMonoidHom
        ℚ
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩) c := by
  apply
    (rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup
      m).injective
  rw [
    (rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup
      m).apply_symm_apply,
    rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup_arithmeticGlobalNormResidue]

/-- The inverse arithmetic ray reciprocity image of the ordinary
uniformizer class at `q ∤ m` has direct cyclotomic exponent `q`. -/
theorem
    rationalCyclotomicLevel_arithmeticRayReciprocity_at_unramifiedPrime
    (q : Nat.Primes) (hq : ¬ q.1 ∣ m) :
    IsCyclotomicExtension.Rat.galEquivZMod
        m
        (KummerTheory.rationalCyclotomicLevel
          ⟨m, NeZero.pos m⟩)
        ((rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup
            m).symm
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.rationalModulus m))
            (IdeleGroup.finitePlaceIdeleClass
              (RayClass.rationalPrime q)
              (rationalPrimeUniformizerLocalInput q)))) =
      ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq) := by
  rw [
    rationalCyclotomicLevelArithmeticGaloisContinuousMulEquivRayClassGroup_symm_mk,
    rationalCyclotomicLevel_arithmeticGlobalNormResidue_at_unramifiedPrime
      m q hq]

end NonzeroOrder

end KroneckerWeber

end

end
