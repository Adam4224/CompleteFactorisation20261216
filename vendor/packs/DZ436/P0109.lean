-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0002
public import DZ436.P0104
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import DZ436.P0054

@[expose] public section

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Basic
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Basic topological product equivalences for profinite units

This module contains the reusable, inexpensive product equivalences used by
the compiled stages of the profinite-unit decomposition.
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.Padic

namespace ProfiniteUnitDecomposition.Internal

/-- The prime certificate shared by every compiled stage of the profinite
unit decomposition. -/
instance primeFact (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

end ProfiniteUnitDecomposition.Internal

/-- Coordinatewise product of topological multiplicative equivalences. -/
noncomputable def continuousMulEquivPiCongr
    {ι : Type*} {A B : ι → Type*}
    [(i : ι) → TopologicalSpace (A i)]
    [(i : ι) → TopologicalSpace (B i)]
    [(i : ι) → Mul (A i)] [(i : ι) → Mul (B i)]
    (e : (i : ι) → A i ≃ₜ* B i) :
    ((i : ι) → A i) ≃ₜ* ((i : ι) → B i) :=
  { MulEquiv.piCongrRight fun i => (e i).toMulEquiv with
    continuous_toFun :=
      continuous_pi fun i =>
        (e i).continuous_toFun.comp (continuous_apply i)
    continuous_invFun :=
      continuous_pi fun i =>
        (e i).continuous_invFun.comp (continuous_apply i) }

/-- A product of pairs is topologically equivalent to the pair of products. -/
noncomputable def continuousMulEquivPiProd
    {ι : Type*} (A B : ι → Type*)
    [(i : ι) → TopologicalSpace (A i)]
    [(i : ι) → TopologicalSpace (B i)]
    [(i : ι) → Mul (A i)] [(i : ι) → Mul (B i)] :
    ((i : ι) → A i × B i) ≃ₜ*
      ((i : ι) → A i) × ((i : ι) → B i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun i =>
      continuous_fst.comp (continuous_apply i)).prodMk
        (continuous_pi fun i =>
          continuous_snd.comp (continuous_apply i))
  continuous_invFun :=
    continuous_pi fun i =>
      ((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)

/-- Multiplicative tagging commutes with topological products. -/
noncomputable def continuousPiMultiplicative
    {ι : Type*} (A : ι → Type*)
    [(i : ι) → TopologicalSpace (A i)]
    [(i : ι) → Add (A i)] :
    Multiplicative ((i : ι) → A i) ≃ₜ*
      ((i : ι) → Multiplicative (A i)) :=
  { MulEquiv.piMultiplicative A with
    continuous_toFun :=
      continuous_pi fun i => continuous_apply i
    continuous_invFun :=
      continuous_pi fun i => continuous_apply i }

/-- The product of all finite factors in the local unit decompositions. -/
noncomputable abbrev CyclotomicFinitePart :=
  (p : Nat.Primes) → padicUnitFiniteFactor p.1

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Local
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Compiled local stage of the profinite-unit decomposition
-/

open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open LocalFieldTheory.Padic

/-- The product of the local finite/free decompositions, compiled separately
from the global coordinate-reassembly stages. -/
noncomputable def localDecomposition :
    ((p : Nat.Primes) →
      padicUnitFiniteFactor p.1 × Multiplicative ℤ_[p.1]) ≃ₜ*
    ((p : Nat.Primes) → ℤ_[p.1]ˣ) :=
  continuousMulEquivPiCongr fun p =>
    padicUnitDecomposition p.1

end KummerTheory.ProfiniteUnitDecomposition.Internal

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.FiniteFree
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Compiled finite/free collection stage of the profinite-unit decomposition
-/

open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open LocalFieldTheory.Padic

/-- Collect the finite and torsion-free coordinates of the local product. -/
noncomputable def finiteFreeSplit :
    ((p : Nat.Primes) →
      padicUnitFiniteFactor p.1 × Multiplicative ℤ_[p.1]) ≃ₜ*
    ((p : Nat.Primes) → Multiplicative ℤ_[p.1]) ×
      CyclotomicFinitePart where
  toFun x := (fun p => (x p).2, fun p => (x p).1)
  invFun x p := (x.2 p, x.1 p)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun p =>
      continuous_snd.comp (continuous_apply p)).prodMk
        (continuous_pi fun p =>
          continuous_fst.comp (continuous_apply p))
  continuous_invFun :=
    continuous_pi fun p =>
      ((continuous_apply p).comp continuous_snd).prodMk
        ((continuous_apply p).comp continuous_fst)

end KummerTheory.ProfiniteUnitDecomposition.Internal

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Gather
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Compiled free-coordinate gathering stage of the profinite-unit decomposition
-/

open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open ClassFormation
open LocalFieldTheory.Padic

/-- Reassemble the family of local additive coordinates into `ℤ̂`. -/
noncomputable def gatherFree :
    ((p : Nat.Primes) → Multiplicative ℤ_[p.1]) ≃ₜ*
      Multiplicative ZHat :=
  (continuousPiMultiplicative
      (fun p : Nat.Primes => ℤ_[p.1])).symm.trans
    (continuousMultiplicativeEquivOfAddEquiv
      zHatContinuousAddEquivPrimeProduct).symm

end KummerTheory.ProfiniteUnitDecomposition.Internal

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Decomposition
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The profinite-unit product decomposition
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.Padic

/-- Topological decomposition
`ℤ̂ˣ ≃ Multiplicative ℤ̂ × finite-product` used in the rational cyclotomic
calculation. -/
noncomputable def zHatUnitsDecomposition :
    ZHatˣ ≃ₜ* Multiplicative ZHat × CyclotomicFinitePart :=
  zHatUnitsContinuousMulEquivPrimeProduct.trans <|
    ProfiniteUnitDecomposition.Internal.localDecomposition.symm.trans <|
      ProfiniteUnitDecomposition.Internal.finiteFreeSplit.trans <|
        continuousMulEquivProdCongr
          ProfiniteUnitDecomposition.Internal.gatherFree
          (ContinuousMulEquiv.refl CyclotomicFinitePart)

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Swap
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Compiled final swap stage of the profinite-unit decomposition
-/

open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open ClassFormation

/-- Swap the collected free and finite coordinates. -/
noncomputable def freeFiniteSwap :
    CyclotomicFinitePart × Multiplicative ZHat ≃ₜ*
      Multiplicative ZHat × CyclotomicFinitePart :=
  LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivProdComm
    CyclotomicFinitePart (Multiplicative ZHat)

end KummerTheory.ProfiniteUnitDecomposition.Internal

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.DenseTorsion
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Density of torsion in the finite profinite-unit factor
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open LocalFieldTheory.Padic

/-- The torsion elements are dense in an arbitrary product of finite
commutative groups. -/
theorem dense_torsion_pi_of_finite
    {ι : Type*} (G : ι → Type*)
    [(i : ι) → CommGroup (G i)]
    [(i : ι) → TopologicalSpace (G i)]
    [(i : ι) → Finite (G i)] :
    Dense
      (CommGroup.torsion ((i : ι) → G i) :
        Set ((i : ι) → G i)) := by
  classical
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  obtain ⟨S, u, hu, hSu⟩ :=
    isOpen_pi_iff.mp hU x hx
  let y : (i : ι) → G i :=
    fun i => if hi : i ∈ S then x i else 1
  refine ⟨y, hSu ?_, ?_⟩
  · intro i hi
    have hiS : i ∈ S := hi
    change (if _ : i ∈ S then x i else 1) ∈ u i
    simp only [hiS, ↓reduceDIte]
    exact (hu i hi).2
  · change IsOfFinOrder y
    let N := ∏ i ∈ S, orderOf (x i)
    have hN : 0 < N := by
      dsimp only [N]
      exact Finset.prod_pos fun i _ => orderOf_pos (x i)
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨N, hN, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · rw [Pi.pow_apply]
      dsimp only [y]
      rw [dite_eq_left hi]
      exact orderOf_dvd_iff_pow_eq_one.mp
        (Finset.dvd_prod_of_mem
          (fun j => orderOf (x j)) hi)
    · simp [y, hi]

/-- The torsion subgroup of the finite cyclotomic factor is dense. -/
theorem dense_torsion_cyclotomicFinitePart :
    Dense
      (CommGroup.torsion CyclotomicFinitePart :
        Set CyclotomicFinitePart) :=
  dense_torsion_pi_of_finite
    (fun p : Nat.Primes => padicUnitFiniteFactor p.1)

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.TorsionQuotientEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Torsion quotients of a profinite-integer product decomposition
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation

/-- A topological decomposition `G ≃ ℤ̂ × T` with dense torsion in `T`
identifies the quotient of `G` by the closure of its torsion with `ℤ̂`. -/
noncomputable def torsionQuotientEquivOfZHatMulDecomposition
    (G T : Type*) [CommGroup G] [CommGroup T]
    [TopologicalSpace G] [TopologicalSpace T]
    [IsTopologicalGroup G] [IsTopologicalGroup T]
    [CompactSpace G]
    (E : G ≃ₜ* Multiplicative ZHat × T)
    (hT : Dense (CommGroup.torsion T : Set T)) :
    G ⧸ (CommGroup.torsion G).topologicalClosure ≃ₜ*
      Multiplicative ZHat := by
  let fstHom :
      Multiplicative ZHat × T →*
        Multiplicative ZHat :=
    MonoidHom.fst _ _
  let freePart : G →* Multiplicative ZHat :=
    fstHom.comp E.toMonoidHom
  have hpreTorsion :
      E ⁻¹'
          (CommGroup.torsion
              (Multiplicative ZHat × T) :
            Set (Multiplicative ZHat × T)) =
        (CommGroup.torsion G : Set G) := by
    ext x
    change IsOfFinOrder (E x) ↔ IsOfFinOrder x
    exact Function.Injective.isOfFinOrder_iff
      (f := E.toMonoidHom) E.injective
  have hpreClosure :
      E ⁻¹'
          closure
            (CommGroup.torsion
                (Multiplicative ZHat × T) :
              Set (Multiplicative ZHat × T)) =
        closure (CommGroup.torsion G : Set G) := by
    calc
      E ⁻¹'
          closure
            (CommGroup.torsion
                (Multiplicative ZHat × T) :
              Set (Multiplicative ZHat × T)) =
          closure
            (E ⁻¹'
              (CommGroup.torsion
                  (Multiplicative ZHat × T) :
                Set (Multiplicative ZHat × T))) :=
        E.toHomeomorph.preimage_closure _
      _ = closure (CommGroup.torsion G : Set G) := by
        rw [hpreTorsion]
  have hkerFst :
      fstHom.ker =
        (CommGroup.torsion
          (Multiplicative ZHat × T)).topologicalClosure := by
    rw [ClassFormation.topologicalClosure_torsion_zHatMul_prod T hT]
    ext x
    rcases x with ⟨x, y⟩
    change x = 1 ↔
      x ∈ (⊥ : Subgroup (Multiplicative ZHat)) ∧
        y ∈ (⊤ : Subgroup T)
    simp
  have hker :
      freePart.ker =
        (CommGroup.torsion G).topologicalClosure := by
    ext x
    change fstHom (E x) = 1 ↔
      x ∈ closure (CommGroup.torsion G : Set G)
    rw [← MonoidHom.mem_ker, hkerFst]
    exact Set.ext_iff.mp hpreClosure x
  have hsurj : Function.Surjective freePart := by
    intro z
    refine ⟨E.symm (z, 1), ?_⟩
    change fstHom (E (E.symm (z, 1))) = z
    rw [E.apply_symm_apply]
    rfl
  let e :
      G ⧸ (CommGroup.torsion G).topologicalClosure ≃*
        Multiplicative ZHat :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        freePart hsurj)
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
        e
        (by
          rw [←
            QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
          exact continuous_fst.comp E.continuous_toFun)

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.TorsionQuotientMk
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Evaluation of the torsion-quotient equivalence
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation

/-- The torsion-quotient equivalence evaluates a quotient class by
taking the genuine torsion-free coordinate of the chosen product
decomposition.  This is the commuting square needed to pass between an
actual cyclotomic character and the `ZHat`-coordinate of its torsion
fixed field. -/
@[simp]
theorem torsionQuotientEquivOfZHatMulDecomposition_mk
    (G T : Type*) [CommGroup G] [CommGroup T]
    [TopologicalSpace G] [TopologicalSpace T]
    [IsTopologicalGroup G] [IsTopologicalGroup T]
    [CompactSpace G]
    (E : G ≃ₜ* Multiplicative ZHat × T)
    (hT : Dense (CommGroup.torsion T : Set T))
    (g : G) :
    torsionQuotientEquivOfZHatMulDecomposition
        G T E hT (QuotientGroup.mk g) =
      (E g).1 := by
  rfl

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.CyclotomicQuotient
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The cyclotomic profinite-unit torsion quotient
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation

/-- Cyclotomic-character form of the torsion decomposition: quotienting `ℤ̂ˣ` by
the closure of its torsion subgroup leaves one copy of `ℤ̂`. -/
noncomputable def zHatUnitsTorsionQuotientEquiv :
    ZHatˣ ⧸ (CommGroup.torsion ZHatˣ).topologicalClosure ≃ₜ*
      Multiplicative ZHat :=
  torsionQuotientEquivOfZHatMulDecomposition
    ZHatˣ CyclotomicFinitePart
      zHatUnitsDecomposition
        dense_torsion_cyclotomicFinitePart

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.FreeCoordinate
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Local coordinates of the profinite-unit decomposition
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.Padic

/-- The `p`-adic coordinate of the global free factor in
`zHatUnitsDecomposition` is exactly the free factor in the genuine
local decomposition of the `p`-adic unit coordinate. -/
@[simp]
theorem zHatUnitsDecomposition_freeCoordinate
    (u : ZHatˣ) (p : Nat.Primes) :
    zHatToPadicInt p
        (Multiplicative.toAdd
          (zHatUnitsDecomposition u).1) =
      Multiplicative.toAdd
        (((padicUnitDecomposition p.1).symm
          (zHatUnitsContinuousMulEquivPrimeProduct u p)).2) := by
  let y : ProfiniteIntegerPrimeProduct :=
    fun q =>
      Multiplicative.toAdd
        (((padicUnitDecomposition q.1).symm
          (zHatUnitsContinuousMulEquivPrimeProduct u q)).2)
  change
    zHatToPadicInt p
        (zHatContinuousAddEquivPrimeProduct.symm y) =
      y p
  exact
    congrFun
      (zHatContinuousAddEquivPrimeProduct.apply_symm_apply y) p

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.FiniteOrder
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite-order local coordinates of profinite units
-/

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.Padic

/-- If the free `p`-adic coordinate of a profinite unit vanishes, its
actual `p`-adic unit coordinate has finite order. -/
theorem zHatUnit_padicCoordinate_isOfFinOrder_of_freeCoordinate_eq_zero
    (u : ZHatˣ) (p : Nat.Primes)
    (hfree :
      zHatToPadicInt p
          (Multiplicative.toAdd
            (zHatUnitsDecomposition u).1) = 0) :
    IsOfFinOrder
      (zHatUnitsContinuousMulEquivPrimeProduct u p) := by
  let a :=
    ((padicUnitDecomposition p.1).symm
      (zHatUnitsContinuousMulEquivPrimeProduct u p)).1
  have hsecond :
      ((padicUnitDecomposition p.1).symm
        (zHatUnitsContinuousMulEquivPrimeProduct u p)).2 = 1 := by
    apply Multiplicative.ext
    simpa using
      (zHatUnitsDecomposition_freeCoordinate u p).symm.trans hfree
  have hpair :
      IsOfFinOrder
        (a, (1 : Multiplicative ℤ_[p.1])) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨orderOf a, orderOf_pos a, ?_⟩
    ext
    · exact pow_orderOf_eq_one a
    · simp
  have hsource :
      (a, (1 : Multiplicative ℤ_[p.1])) =
        (padicUnitDecomposition p.1).symm
          (zHatUnitsContinuousMulEquivPrimeProduct u p) := by
    apply Prod.ext
    · rfl
    · exact hsecond.symm
  have himage :
      IsOfFinOrder
        (padicUnitDecomposition p.1
          (a, (1 : Multiplicative ℤ_[p.1]))) :=
    (Function.Injective.isOfFinOrder_iff
      (f := (padicUnitDecomposition p.1).toMonoidHom)
      (padicUnitDecomposition p.1).injective).2 hpair
  rw [hsource,
    (padicUnitDecomposition p.1).apply_symm_apply] at himage
  exact himage

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.FiniteSupport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# finite radical support

Membership in `K(√[n]{Δ})` uses only finitely many of the adjoined roots.
For such a finite root set this file chooses the corresponding coefficients
in `Δ`, records them in a finite subset of `Kˣ`, and forms the subgroup they
generate.  The resulting subgroup lies in `Δ`, and every selected root has
its `n`-th power in that finitely generated subgroup.

These are the concrete finite-support data needed for the later reduction to
finite Kummer theory; no finite Kummer endpoint is assumed here.
-/

noncomputable section

namespace KummerTheory

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

/-- An element of a radical extension belongs to the field generated by a
finite subset of the full Kummer root set. -/
theorem exists_finset_kummerRootSet_of_mem_kummerRadicalExtension
    (n : ℕ+) (Delta : Subgroup Kˣ) {beta : Omega}
    (hbeta : beta ∈ kummerRadicalExtension (K := K) (Omega := Omega) n Delta) :
    ∃ T : Finset Omega,
      (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta ∧
      beta ∈ IntermediateField.adjoin K (T : Set Omega) := by
  exact IntermediateField.exists_finset_of_mem_adjoin hbeta

/-- For each member of a finite Kummer root set, choose its coefficient in
`Delta`.  This choice is made only after the finite root set is known. -/
def chosenFiniteSupportCoefficient
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) : Delta :=
  Classical.choose (hT beta.property)

/-- The chosen coefficient really is the `n`-th power of its root. -/
theorem chosenFiniteSupportCoefficient_pow
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    (beta.1 : Omega) ^ (n : ℕ) =
      algebraMap K Omega ((chosenFiniteSupportCoefficient n Delta T hT beta).1 : K) :=
  Classical.choose_spec (hT beta.property)

/-- The finite set of base-field coefficients used by the selected roots. -/
def chosenFiniteSupportCoefficientSet
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    Finset Kˣ := by
  classical
  exact Finset.univ.image fun beta : T => (chosenFiniteSupportCoefficient n Delta T hT beta).1

/-- The subgroup `Delta₀` generated by the finitely many selected
coefficients. -/
def chosenFiniteSupportCoefficientSubgroup
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    Subgroup Kˣ :=
  Subgroup.closure
    (chosenFiniteSupportCoefficientSet (K := K) (Omega := Omega) n Delta T hT : Set Kˣ)

/-- The selected nonzero coefficient belongs to the finite support set. -/
theorem chosenFiniteSupportCoefficient_mem_set
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    (chosenFiniteSupportCoefficient n Delta T hT beta).1 ∈
      chosenFiniteSupportCoefficientSet (K := K) (Omega := Omega) n Delta T hT := by
  classical
  rw [chosenFiniteSupportCoefficientSet]
  apply Finset.mem_image.2
  exact ⟨beta, Finset.mem_univ beta, rfl⟩

/-- The finitely generated coefficient subgroup is a subgroup of the
original radical subgroup `Delta`. -/
theorem chosenFiniteSupportCoefficientSubgroup_le
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT ≤ Delta := by
  classical
  rw [chosenFiniteSupportCoefficientSubgroup, Subgroup.closure_le]
  intro a ha
  change a ∈ chosenFiniteSupportCoefficientSet (K := K) (Omega := Omega) n Delta T hT at ha
  rw [chosenFiniteSupportCoefficientSet] at ha
  obtain ⟨beta, _, rfl⟩ := Finset.mem_image.1 ha
  exact (chosenFiniteSupportCoefficient n Delta T hT beta).property

/-- Each chosen coefficient belongs to the generated subgroup `Delta₀`. -/
theorem chosenFiniteSupportCoefficient_mem_subgroup
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    (chosenFiniteSupportCoefficient n Delta T hT beta).1 ∈
      chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT := by
  apply Subgroup.subset_closure
  exact chosenFiniteSupportCoefficient_mem_set n Delta T hT beta

/-- Every selected root is an `n`-th root of an actual element of the
finite-support subgroup `Delta₀`. -/
theorem finiteSupportRoot_pow_from_coefficientSubgroup
    (n : ℕ+) (Delta : Subgroup Kˣ) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta)
    (beta : T) :
    ∃ a : chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT,
      (beta.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  let a : chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT :=
    ⟨(chosenFiniteSupportCoefficient n Delta T hT beta).1,
      chosenFiniteSupportCoefficient_mem_subgroup n Delta T hT beta⟩
  refine ⟨a, ?_⟩
  exact chosenFiniteSupportCoefficient_pow n Delta T hT beta

/-- Complete finite-support data extracted from one element of
`K(√[n]{Delta})`: finite roots generating the element, a concrete finite
coefficient set, its generated subgroup `Delta₀ ≤ Delta`, and an
`n`-th-power equation over `Delta₀` for every selected root. -/
theorem exists_finiteKummerSupport
    (n : ℕ+) (Delta : Subgroup Kˣ) {beta : Omega}
    (hbeta : beta ∈ kummerRadicalExtension (K := K) (Omega := Omega) n Delta) :
    ∃ (T : Finset Omega)
      (hT : (T : Set Omega) ⊆ kummerRootSet (K := K) (Omega := Omega) n Delta),
      beta ∈ IntermediateField.adjoin K (T : Set Omega) ∧
      chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta T hT ≤ Delta ∧
      ∀ root : T,
        ∃ a : chosenFiniteSupportCoefficientSubgroup
            (K := K) (Omega := Omega) n Delta T hT,
          (root.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  obtain ⟨T, hT, hbetaT⟩ :=
    exists_finset_kummerRootSet_of_mem_kummerRadicalExtension n Delta hbeta
  refine ⟨T, hT, hbetaT, chosenFiniteSupportCoefficientSubgroup_le n Delta T hT, ?_⟩
  exact finiteSupportRoot_pow_from_coefficientSubgroup n Delta T hT


/-- Add all ambient `n`-th powers to the finite coefficient subgroup.  The
result is an admissible subgroup-side object for the Kummer correspondence. -/
def admissibleFiniteSupportSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    KummerSubgroup K n :=
  ⟨unitNthPowersSubgroup K n ⊔
      chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta.1 T hT,
    le_sup_left⟩

/-- The admissible finite-support subgroup still lies in the original
admissible subgroup `Delta`. -/
theorem admissibleFiniteSupportSubgroup_le
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 ≤ Delta.1 := by
  apply sup_le Delta.2
  exact chosenFiniteSupportCoefficientSubgroup_le n Delta.1 T hT

/-- The copy of `Kˣⁿ` inside the admissible finite-support subgroup. -/
def finiteSupportNthPowersSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Subgroup (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 :=
  (unitNthPowersSubgroup K n).comap
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1.subtype

/-- The finite-support quotient `Delta₀ / Kˣⁿ`. -/
def FiniteSupportKummerQuotient
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :=
  (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 ⧸
    finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT

/-- The commutative group structure on the named finite-support Kummer
quotient. -/
instance finiteSupportKummerQuotient_commGroupInstance
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    CommGroup (FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT) := by
  change CommGroup
    ((admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1 ⧸
      finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT)
  infer_instance

/-- Comparison with the group-library presentation of the finite-support
Kummer quotient. -/
def finiteSupportKummerQuotientMulEquiv
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    FiniteSupportKummerQuotient (K := K) (Omega := Omega) n Delta T hT ≃*
      ((admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1 ⧸
        finiteSupportNthPowersSubgroup
          (K := K) (Omega := Omega) n Delta T hT) :=
  MulEquiv.refl _

/-- The canonical projection to the named finite-support Kummer quotient. -/
def finiteSupportKummerQuotientMk
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1 →*
      FiniteSupportKummerQuotient
        (K := K) (Omega := Omega) n Delta T hT :=
  QuotientGroup.mk'
    (finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT)

/-- A finite-support Kummer class is trivial exactly when its representative lies
in the defining subgroup. -/
@[simp]
theorem finiteSupportKummerQuotientMk_eq_one_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (a : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1) :
    finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT a = 1 ↔
      a ∈ finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT := by
  change
    (QuotientGroup.mk'
      (finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT)) a = 1 ↔ _
  exact QuotientGroup.eq_one_iff a

/-- Equality of finite-support Kummer classes is characterized by their quotient
lying in the defining subgroup. -/
@[simp]
theorem finiteSupportKummerQuotientMk_eq_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (a b : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1) :
    finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT a =
      finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT b ↔
      a / b ∈ finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT := by
  change
    (QuotientGroup.mk'
      (finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT)) a =
      (QuotientGroup.mk'
        (finiteSupportNthPowersSubgroup
          (K := K) (Omega := Omega) n Delta T hT)) b ↔ _
  exact QuotientGroup.eq_iff_div_mem

/-- Every finite-support Kummer class has a representative. -/
theorem finiteSupportKummerQuotientMk_surjective
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Function.Surjective
      (finiteSupportKummerQuotientMk
        (K := K) (Omega := Omega) n Delta T hT) := by
  change Function.Surjective
    (QuotientGroup.mk'
      (finiteSupportNthPowersSubgroup
        (K := K) (Omega := Omega) n Delta T hT))
  exact QuotientGroup.mk'_surjective _

/-- Eliminate a finite-support Kummer quotient through canonical
representatives. -/
theorem finiteSupportKummerQuotient_inductionOn
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    {motive : FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT → Prop}
    (q : FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT)
    (mk : ∀ a, motive (finiteSupportKummerQuotientMk
      (K := K) (Omega := Omega) n Delta T hT a)) :
    motive q := by
  exact QuotientGroup.induction_on' q mk

/-- Descend a homomorphism through the named finite-support quotient. -/
def finiteSupportKummerQuotientLift {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (f : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 →* M)
    (hf : finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT ≤ MonoidHom.ker f) :
    FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT →* M :=
  (QuotientGroup.lift
    (finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT) f hf).comp
    (finiteSupportKummerQuotientMulEquiv
      (K := K) (Omega := Omega) n Delta T hT).toMonoidHom

/-- The finite-support quotient lift evaluates on a representative by the chosen lift. -/
@[simp]
theorem finiteSupportKummerQuotientLift_mk {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (f : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 →* M)
    (hf : finiteSupportNthPowersSubgroup
      (K := K) (Omega := Omega) n Delta T hT ≤ MonoidHom.ker f)
    (a : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1) :
    finiteSupportKummerQuotientLift
        (K := K) (Omega := Omega) n Delta T hT f hf
        (finiteSupportKummerQuotientMk
          (K := K) (Omega := Omega) n Delta T hT a) = f a :=
  rfl

/-- A selected root still has its `n`-th power in the enlarged admissible
subgroup `Delta₀`. -/
theorem finiteSupportRoot_pow_from_admissibleSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (root : T) :
    ∃ a : (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1,
      (root.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  let coefficient := chosenFiniteSupportCoefficient n Delta.1 T hT root
  let a : (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 :=
    ⟨coefficient.1, Subgroup.mem_sup_right
      (chosenFiniteSupportCoefficient_mem_subgroup n Delta.1 T hT root)⟩
  exact ⟨a, chosenFiniteSupportCoefficient_pow n Delta.1 T hT root⟩

/-- The quotient map restricted to the finitely generated coefficient
subgroup. -/
def chosenFiniteSupportCoefficientToQuotient
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    chosenFiniteSupportCoefficientSubgroup (K := K) (Omega := Omega) n Delta.1 T hT →*
      FiniteSupportKummerQuotient (K := K) (Omega := Omega) n Delta T hT :=
  (finiteSupportKummerQuotientMk
    (K := K) (Omega := Omega) n Delta T hT).comp
    (Subgroup.inclusion le_sup_right)

/-- The finite coefficient subgroup generates `Delta₀ / Kˣⁿ`. -/
theorem chosenFiniteSupportCoefficientToQuotient_surjective
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Function.Surjective
      (chosenFiniteSupportCoefficientToQuotient
        (K := K) (Omega := Omega) n Delta T hT) := by
  intro q
  obtain ⟨x, rfl⟩ := finiteSupportKummerQuotientMk_surjective
    (K := K) (Omega := Omega) n Delta T hT q
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.1 x.property
  let zH : chosenFiniteSupportCoefficientSubgroup
      (K := K) (Omega := Omega) n Delta.1 T hT := ⟨z, hz⟩
  refine ⟨zH, ?_⟩
  change finiteSupportKummerQuotientMk
      (K := K) (Omega := Omega) n Delta T hT
        ⟨z, Subgroup.mem_sup_right hz⟩ =
    finiteSupportKummerQuotientMk
      (K := K) (Omega := Omega) n Delta T hT x
  symm
  apply (finiteSupportKummerQuotientMk_eq_iff
    (K := K) (Omega := Omega) n Delta T hT _ _).2
  change (x.1 / z) ∈ unitNthPowersSubgroup K n
  rw [← hyz]
  simpa using hy

/-- Every element of `Delta₀ / Kˣⁿ` is killed by `n`. -/
theorem finiteSupportKummerQuotient_pow_eq_one
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (q : FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT) :
    q ^ (n : ℕ) = 1 := by
  refine finiteSupportKummerQuotient_inductionOn
    (K := K) (Omega := Omega)
    (motive := fun q => q ^ (n : ℕ) = 1)
    n Delta T hT q ?_
  intro x
  rw [← map_pow]
  apply (finiteSupportKummerQuotientMk_eq_one_iff
    (K := K) (Omega := Omega) n Delta T hT (x ^ (n : ℕ))).2
  change (x.1 ^ (n : ℕ)) ∈ unitNthPowersSubgroup K n
  exact ⟨x.1, rfl⟩

/-- The restricted radical quotient `Delta₀ / Kˣⁿ` is finite: it is a
finitely generated commutative group, generated by the selected
coefficients, and every element is killed by `n`. -/
theorem finiteSupportKummerQuotient_finite
    (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
    (hT : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) :
    Finite (FiniteSupportKummerQuotient
      (K := K) (Omega := Omega) n Delta T hT) := by
  let H := chosenFiniteSupportCoefficientSubgroup
    (K := K) (Omega := Omega) n Delta.1 T hT
  let Q := FiniteSupportKummerQuotient
    (K := K) (Omega := Omega) n Delta T hT
  let : Group.FG H := by
    dsimp only [H, chosenFiniteSupportCoefficientSubgroup]
    exact Subgroup.isMulFG_iff.mpr
      ⟨chosenFiniteSupportCoefficientSet (K := K) (Omega := Omega) n Delta.1 T hT, rfl⟩
  let : Group.FG Q :=
    Group.fg_of_surjective
      (chosenFiniteSupportCoefficientToQuotient_surjective
        (K := K) (Omega := Omega) n Delta T hT)
  apply CommGroup.finite_of_fg_isMulTorsion
  intro q
  apply isOfFinOrder_iff_pow_eq_one.2
  exact ⟨(n : ℕ), n.pos,
    finiteSupportKummerQuotient_pow_eq_one n Delta T hT q⟩

/-- Full admissible finite-support package extracted from one element of
`K(√[n]{Delta})`.  In addition to the finite root support, it produces the
admissible subgroup `Delta₀ ≤ Delta`, power equations over `Delta₀`, and the
finiteness of `Delta₀ / Kˣⁿ`. -/
theorem exists_admissibleFiniteKummerSupport
    (n : ℕ+) (Delta : KummerSubgroup K n) {beta : Omega}
    (hbeta : beta ∈
      kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1) :
    ∃ (T : Finset Omega)
      (hT : (T : Set Omega) ⊆
        kummerRootSet (K := K) (Omega := Omega) n Delta.1),
      beta ∈ IntermediateField.adjoin K (T : Set Omega) ∧
      (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1 ≤ Delta.1 ∧
      (∀ root : T,
        ∃ a : (admissibleFiniteSupportSubgroup
            (K := K) (Omega := Omega) n Delta T hT).1,
          (root.1 : Omega) ^ (n : ℕ) = algebraMap K Omega (a.1 : K)) ∧
      Finite (FiniteSupportKummerQuotient
        (K := K) (Omega := Omega) n Delta T hT) := by
  obtain ⟨T, hT, hbetaT⟩ :=
    exists_finset_kummerRootSet_of_mem_kummerRadicalExtension n Delta.1 hbeta
  refine ⟨T, hT, hbetaT,
    admissibleFiniteSupportSubgroup_le n Delta T hT, ?_,
    finiteSupportKummerQuotient_finite n Delta T hT⟩
  exact finiteSupportRoot_pow_from_admissibleSubgroup n Delta T hT


end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.InfiniteInverse
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# infinite inverse inclusion

Any radical appearing in `K(√[n]{Δ})` uses only finitely many of the
adjoined roots.  The corresponding admissible finite-support subgroup
`Δ₀ ≤ Δ` gives a finite Galois Kummer stage.  Applying the finite inverse
theorem at that stage shows that the original radical already belongs to
`Δ₀`, hence to `Δ`.
-/

noncomputable section

namespace KummerTheory

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

section FiniteSupportField

variable (n : ℕ+) (Delta : KummerSubgroup K n) (T : Finset Omega)
  (hT : (T : Set Omega) ⊆
    kummerRootSet (K := K) (Omega := Omega) n Delta.1)

/-- The finite field generated by the selected radical roots. -/
def finiteSupportField : IntermediateField K Omega :=
  IntermediateField.adjoin K (T : Set Omega)

/-- The admissible finite-support subgroup has all of its prescribed roots
in the field generated by `T`. -/
theorem admissibleFiniteSupportSubgroup_le_finiteKummerRadicalSubgroup :
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT).1 ≤
      finiteKummerRadicalSubgroup
        (K := K) (L := finiteSupportField (K := K) T) n := by
  apply sup_le
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_unitNthPowersSubgroup_iff n).1 ha
    refine ⟨Units.map
      (algebraMap K (finiteSupportField (K := K) T)).toMonoidHom b, ?_⟩
    rw [← map_pow, hb]
  · rw [chosenFiniteSupportCoefficientSubgroup, Subgroup.closure_le]
    intro a ha
    change a ∈ chosenFiniteSupportCoefficientSet
      (K := K) (Omega := Omega) n Delta.1 T hT at ha
    classical
    rw [chosenFiniteSupportCoefficientSet] at ha
    obtain ⟨root, _, rfl⟩ := Finset.mem_image.1 ha
    let rootL : finiteSupportField (K := K) T :=
      ⟨root.1, IntermediateField.subset_adjoin K (T : Set Omega) root.property⟩
    have hroot_ne : rootL ≠ 0 := by
      intro hzero
      apply kummerRootSet_ne_zero n Delta.1 (hT root.property)
      exact congrArg Subtype.val hzero
    refine ⟨Units.mk0 rootL hroot_ne, ?_⟩
    apply Units.ext
    apply Subtype.ext
    exact chosenFiniteSupportCoefficient_pow n Delta.1 T hT root

/-- A finite set of integral radical roots generates a finite-dimensional
extension. -/
theorem finiteSupportField_finiteDimensional :
    ((T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1) →
      FiniteDimensional K (finiteSupportField (K := K) T) := by
  intro hT'
  apply IntermediateField.finiteDimensional_adjoin
  intro root hroot
  apply IsIntegral.of_pow n.pos
  obtain ⟨a, ha⟩ := hT' hroot
  rw [ha]
  exact isIntegral_algebraMap

/-- Every global root belonging to the finite-support subgroup already lies
in the field generated by `T`.  The ratio with a root in that field is an
`n`-th root of unity and hence lies in `K`. -/
theorem kummerRootSet_admissibleFiniteSupport_subset
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    kummerRootSet (K := K) (Omega := Omega) n
        (admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1 ≤
      finiteSupportField (K := K) T := by
  intro beta hbeta
  let Delta0 := admissibleFiniteSupportSubgroup
    (K := K) (Omega := Omega) n Delta T hT
  let L0 := finiteSupportField (K := K) T
  have hbeta_ne : beta ≠ 0 :=
    kummerRootSet_ne_zero n Delta0.1 hbeta
  obtain ⟨a, hbeta_pow⟩ := hbeta
  have ha_radical : a.1 ∈ finiteKummerRadicalSubgroup (K := K) (L := L0) n :=
    admissibleFiniteSupportSubgroup_le_finiteKummerRadicalSubgroup n Delta T hT a.property
  obtain ⟨gamma, hgamma_pow⟩ := ha_radical
  let gammaOmega : Omegaˣ := Units.map L0.val.toMonoidHom gamma
  let betaUnit : Omegaˣ := Units.mk0 beta hbeta_ne
  have hbetaUnit_pow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact hbeta_pow
  have hgammaOmega_pow : gammaOmega ^ (n : ℕ) =
      Units.map (algebraMap K Omega).toMonoidHom a.1 := by
    apply Units.ext
    exact congrArg L0.val (congrArg Units.val hgamma_pow)
  have hratio_pow : (betaUnit / gammaOmega) ^ (n : ℕ) = 1 := by
    rw [div_pow, hbetaUnit_pow, hgammaOmega_pow]
    exact div_self' _
  let hbase : NthRootsOfUnityInBase (K := K) (L := Omega) n :=
    nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := Omega) n hmu
  obtain ⟨zeta, hzeta⟩ := hbase (betaUnit / gammaOmega) hratio_pow
  have hbeta_eq : betaUnit =
      Units.map (algebraMap K Omega).toMonoidHom zeta * gammaOmega := by
    rw [hzeta]
    exact (div_mul_cancel betaUnit gammaOmega).symm
  have hbeta_val := congrArg Units.val hbeta_eq
  change (betaUnit : Omega) ∈ L0
  rw [hbeta_val]
  exact L0.mul_mem (L0.algebraMap_mem (zeta : K)) gamma.1.property

/-- The full radical extension attached to the finite-support subgroup is
exactly the field generated by the selected roots. -/
theorem kummerRadicalExtension_admissibleFiniteSupport_eq
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    kummerRadicalExtension (K := K) (Omega := Omega) n
        (admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1 =
      finiteSupportField (K := K) T := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr
      (kummerRootSet_admissibleFiniteSupport_subset n Delta T hT hmu)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro root hroot
    apply IntermediateField.subset_adjoin K
    exact finiteSupportRoot_pow_from_admissibleSubgroup n Delta T hT ⟨root, hroot⟩

/-- Over a separable closure, the finite-support field is Galois. -/
theorem finiteSupportField_isGalois
    [IsSepClosure K Omega]
    (hT' : (T : Set Omega) ⊆
      kummerRootSet (K := K) (Omega := Omega) n Delta.1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    IsGalois K (finiteSupportField (K := K) T) := by
  rw [← kummerRadicalExtension_admissibleFiniteSupport_eq n Delta T hT' hmu]
  exact kummerRadicalExtension_isGalois n
    (admissibleFiniteSupportSubgroup
      (K := K) (Omega := Omega) n Delta T hT').1

/-- The internal Kummer root set of the finite-support subgroup generates
the finite-support field. -/
theorem finiteSupportField_internalRoots_adjoin_eq_top :
    IntermediateField.adjoin K
      (kummerRootSet
        (K := K) (Omega := finiteSupportField (K := K) T) n
        (admissibleFiniteSupportSubgroup
          (K := K) (Omega := Omega) n Delta T hT).1) = ⊤ := by
  let L0 := finiteSupportField (K := K) T
  let R : IntermediateField K L0 := IntermediateField.adjoin K
    (kummerRootSet (K := K) (Omega := L0) n
      (admissibleFiniteSupportSubgroup
        (K := K) (Omega := Omega) n Delta T hT).1)
  apply top_unique
  intro x _
  have hall : ∀ y : Omega, ∀ hy : y ∈ L0, (⟨y, hy⟩ : L0) ∈ R := by
    intro y hy
    change y ∈ IntermediateField.adjoin K (T : Set Omega) at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem root hroot =>
        apply IntermediateField.subset_adjoin K
        obtain ⟨a, ha⟩ :=
          finiteSupportRoot_pow_from_admissibleSubgroup n Delta T hT ⟨root, hroot⟩
        refine ⟨a, ?_⟩
        apply Subtype.ext
        exact ha
    | algebraMap a => exact R.algebraMap_mem a
    | add x y hx hy ihx ihy => exact R.add_mem ihx ihy
    | inv x hx ihx => exact R.inv_mem ihx
    | mul x y hx hy ihx ihy => exact R.mul_mem ihx ihy
  exact hall x.1 x.property

end FiniteSupportField

section InfiniteInverse

variable [IsSepClosure K Omega]

/-- **the Kummer correspondence, inverse inclusion for an arbitrary admissible
subgroup.**  Any base-field radical in `K(√[n]{Delta})` is already in
`Delta`.  The root is first descended to a finite-support Kummer stage,
where the finite inverse theorem applies. -/
theorem finiteKummerRadicalSubgroup_kummerRadicalExtension_le
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    finiteKummerRadicalSubgroup
        (K := K)
        (L := kummerRadicalExtension
          (K := K) (Omega := Omega) n Delta.1) n ≤
      Delta.1 := by
  intro a ha
  let E := kummerRadicalExtension
    (K := K) (Omega := Omega) n Delta.1
  obtain ⟨betaE, hbetaE_pow⟩ := ha
  let beta : Omega := (betaE.1 : Omega)
  have hbeta_mem : beta ∈ E := betaE.1.property
  obtain ⟨T, hT, hbetaT, hDelta0, _, _⟩ :=
    exists_admissibleFiniteKummerSupport n Delta hbeta_mem
  let L0 := finiteSupportField (K := K) T
  let Delta0 := admissibleFiniteSupportSubgroup
    (K := K) (Omega := Omega) n Delta T hT
  let betaL0 : L0 := ⟨beta, hbetaT⟩
  have hbeta_ne : beta ≠ 0 := by
    intro hzero
    apply betaE.ne_zero
    apply Subtype.ext
    exact hzero
  have hbetaL0_ne : betaL0 ≠ 0 := by
    intro hzero
    apply hbeta_ne
    exact congrArg Subtype.val hzero
  have haL0 : a ∈ finiteKummerRadicalSubgroup (K := K) (L := L0) n := by
    refine ⟨Units.mk0 betaL0 hbetaL0_ne, ?_⟩
    apply Units.ext
    apply Subtype.ext
    have hpowOmega := congrArg E.val (congrArg Units.val hbetaE_pow)
    change beta ^ (n : ℕ) = algebraMap K Omega (a : K)
    simpa [beta, E] using hpowOmega
  let : FiniteDimensional K L0 :=
    finiteSupportField_finiteDimensional n Delta T hT
  let : IsGalois K L0 :=
    finiteSupportField_isGalois n Delta T hT hmu
  have hradical :
      finiteKummerRadicalSubgroup (K := K) (L := L0) n = Delta0.1 :=
    finiteKummerRadicalSubgroup_eq_of_adjoin
      (K := K) (L := L0) n hmu Delta0
      (admissibleFiniteSupportSubgroup_le_finiteKummerRadicalSubgroup n Delta T hT)
      (finiteSupportField_internalRoots_adjoin_eq_top n Delta T hT)
  apply hDelta0
  rw [← hradical]
  exact haL0

/-- **the Kummer correspondence, subgroup round trip.**  Under the standard
characteristic and roots-of-unity hypotheses, adjoining all prescribed
radicals and then taking the actual radical subgroup recovers `Delta`. -/
theorem finiteKummerRadicalSubgroup_kummerRadicalExtension_eq
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n) :
    finiteKummerRadicalSubgroup
        (K := K)
        (L := kummerRadicalExtension
          (K := K) (Omega := Omega) n Delta.1) n =
      Delta.1 := by
  apply le_antisymm
  · exact finiteKummerRadicalSubgroup_kummerRadicalExtension_le
      n hmu Delta
  · exact le_finiteKummerRadicalSubgroup_kummerRadicalExtension
      n hn Delta.1

end InfiniteInverse

end KummerTheory

end

end
