-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0117
public import DZ436.P0110
public import Mathlib.Combinatorics.Hall.Finite
public import DZ436.P0124
public import DZ436.P0119
public import DZ436.P0083
public import DZ436.P0054
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.Core
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Rank and kernel coordinates for S-unit preparation

The endpoint of the S-unit preparation construction: the rank bound, the exact restriction-kernel cardinality, and prime-power coordinates.
-/

open scoped NumberField Classical IsMulCommutative NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace KummerTheory

variable {K : Type*} [Field K]
    [numberFieldK : NumberField K]

/-- The cardinal comparison in the finite S-unit preparation argument: if
`Gal(E/K) ≃ (Z/nZ)^r`, then `r ≤ s` for the source-produced enlarged
set of places. -/
theorem galoisRank_le_totalPlaceCard_enlargedS
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+) (hn : 1 < (n : ℕ))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    r ≤
      totalPlaceCard (K := K)
        (enlargeByFiniteKummerRadicalSupport
          (K := K) (L := E) n hmu S) := by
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
  have hcardE :
      Nat.card Gal(E/K) = (n : ℕ) ^ r := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
    simp
  have hcardN :
      Nat.card Gal(N/K) =
        (n : ℕ) ^ totalPlaceCard (K := K) S' :=
    card_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  have hexponentE :
      ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod E n r eG
  have hcardLe :
      Nat.card Gal(E/K) ≤ Nat.card Gal(N/K) :=
    Nat.card_le_card_of_surjective
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        hexponentE S)
      (enlargedSUnitKummerRestrictionHom_surjective
        (K := K) (Omega := Omega) E n hmu
        hexponentE S)
  rw [hcardE, hcardN] at hcardLe
  exact (Nat.pow_le_pow_iff_right hn).mp hcardLe

/-- The restriction kernel in the finite S-unit preparation argument has the expected
cardinality `n ^ (s - r)`.  Both fields and the restriction map are the
concrete objects constructed above. -/
theorem card_enlargedSUnitKummerRestrictionHom_ker
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+) (hn : 1 < (n : ℕ))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod E n r eG)
          S).ker =
      (n : ℕ) ^
        (totalPlaceCard (K := K)
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S) - r) := by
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
  have hexponentE :
      ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod E n r eG
  let f : Gal(N/K) →* Gal(E/K) :=
    enlargedSUnitKummerRestrictionHom
      (K := K) (Omega := Omega) E n hmu hexponentE S
  have hf :
      Function.Surjective f :=
    enlargedSUnitKummerRestrictionHom_surjective
      (K := K) (Omega := Omega) E n hmu hexponentE S
  have hcardE :
      Nat.card Gal(E/K) = (n : ℕ) ^ r := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
    simp
  have hcardN :
      Nat.card Gal(N/K) =
        (n : ℕ) ^ totalPlaceCard (K := K) S' :=
    card_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  have hquotient :
      Nat.card (Gal(N/K) ⧸ f.ker) =
        Nat.card Gal(E/K) :=
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective
        f hf).toEquiv
  have hfactor :
      (n : ℕ) ^ totalPlaceCard (K := K) S' =
        (n : ℕ) ^ r * Nat.card f.ker := by
    rw [← hcardN, ← hcardE, ← hquotient]
    exact
      Subgroup.card_eq_card_quotient_mul_card_subgroup
        f.ker
  have hr :
      r ≤ totalPlaceCard (K := K) S' :=
    galoisRank_le_totalPlaceCard_enlargedS
      (K := K) (Omega := Omega) E n hn hmu r eG S
  have hsplit :
      (n : ℕ) ^ totalPlaceCard (K := K) S' =
        (n : ℕ) ^ r *
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hcancel :
      (n : ℕ) ^ r * Nat.card f.ker =
        (n : ℕ) ^ r *
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) :=
    hfactor.symm.trans hsplit
  exact Nat.eq_of_mul_eq_mul_left
    (pow_pos n.pos r) hcancel

/-- In the prime-power case, the actual relative Galois group
`Gal(N/E)` is a free `ZMod n`-module of rank `s - r`.  This is the
concrete basis source used to choose the fields `N_i` in the finite S-unit preparation argument. -/
theorem
    exists_enlargedSUnitKummerRestrictionKernelEquivPiZMod
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nonempty
      ((enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod E n r eG)
          S).ker ≃*
        (Fin
            (totalPlaceCard (K := K)
              (enlargeByFiniteKummerRadicalSupport
                (K := K) (L := E) n hmu S) - r) →
          Multiplicative (ZMod (n : ℕ)))) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let G := Gal(N/K)
  let H := Gal(E/K)
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have hexponentE :
      ∀ sigma : H, sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod E n r eG
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Finite G :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n hnK hmu S'
  let : IsMulCommutative G :=
    KummerTheory.kummerRadicalExtension_isMulCommutative
      n hmu (fullSUnitKummerSubgroup (K := K) n S').1
  let : Module (ZMod (n : ℕ)) (Additive G) :=
    additiveZModModuleOfPowEqOne (n : ℕ)
      (fullSUnitKummerExtension_galois_pow_eq_one
        (K := K) (Omega := Omega) n hmu S')
  let : Module (ZMod (n : ℕ)) (Additive H) :=
    additiveZModModuleOfPowEqOne (n : ℕ) hexponentE
  have hfreeG : Module.Free (ZMod (n : ℕ)) (Additive G) :=
    fullSUnitKummerExtension_galois_moduleFree
      (K := K) (Omega := Omega) n hnK hmu S'
  let eH :
      Additive H ≃ₗ[ZMod (n : ℕ)]
        (Fin r → ZMod (n : ℕ)) :=
    additivePiLinearEquiv (n : ℕ) eG
  have hfreeH : Module.Free (ZMod (n : ℕ)) (Additive H) :=
    Module.Free.of_equiv eH.symm
  let f : G →* H :=
    enlargedSUnitKummerRestrictionHom
      (K := K) (Omega := Omega) E n hmu
        hexponentE S
  have hf : Function.Surjective f :=
    enlargedSUnitKummerRestrictionHom_surjective
      (K := K) (Omega := Omega) E n hmu
        hexponentE S
  have hcard :
      Nat.card f.ker =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) :=
    card_enlargedSUnitKummerRestrictionHom_ker
      (K := K) (Omega := Omega) E n hnOne
        hmu r eG S
  exact
    exists_kernelMulEquiv_pi_zmod_of_primePower
      (G := G) (H := H)
      (n : ℕ) p v
      (totalPlaceCard (K := K) S' - r)
      hp hv hn hfreeG hfreeH f hf hcard

/-- A chosen coordinate equivalence for the actual relative Galois
group in the finite S-unit preparation argument. -/
noncomputable def
    chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod E n r eG)
        S).ker ≃*
      (Fin
          (totalPlaceCard (K := K)
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := E) n hmu S) - r) →
        Multiplicative (ZMod (n : ℕ))) :=
  Classical.choice
    (exists_enlargedSUnitKummerRestrictionKernelEquivPiZMod
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)

end KummerTheory

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.All
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.RestrictionKernel
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Restriction kernels of S-unit Kummer extensions

This file specializes the chosen restriction-kernel coordinates of an
enlarged S-unit Kummer extension to coordinate generators, their required
number, and their cyclic fixed fields.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section GeneralKummer

variable {K : Type*} [Field K]
    [NumberField K]

/-- The number `s-r` of finite places required to detect the restriction
kernel for the chosen source-produced enlargement of `S`. -/
def sUnitKummerPrimeCount
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (r : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) : ℕ :=
  totalPlaceCard (K := K)
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S) - r

/-- The `i`-th standard generator of the actual restriction kernel
`Gal(N/E)`. -/
noncomputable def sUnitKummerKernelGenerator
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :=
  (chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
    (K := K) (Omega := Omega) E n hmu
    p v hp hv hn r eG S).symm
      (Pi.mulSingle i
        (Multiplicative.ofAdd (1 : ZMod (n : ℕ))))

/-- The standard coordinate generators span the actual restriction kernel
`Gal(N / E)`. -/
theorem iSup_zpowers_sUnitKummerKernelGenerator_eq_top
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (⨆ i :
        Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S),
      Subgroup.zpowers
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)) =
      ⊤ := by
  let e :=
    chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let P :
      Subgroup
        (enlargedSUnitKummerRestrictionHom
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod
            (K := K) E n r eG) S).ker :=
    ⨆ i,
      Subgroup.zpowers
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
  change P = ⊤
  apply top_unique
  intro sigma _
  have hsingle
      (i :
        Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S))
      (z : Multiplicative (ZMod (n : ℕ))) :
      e.symm (Pi.mulSingle i z) ∈ P := by
    obtain ⟨m, hm⟩ :=
      ZMod.natCast_zmod_surjective z.toAdd
    have hz :
        z =
          (Multiplicative.ofAdd
            (1 : ZMod (n : ℕ))) ^ m := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      simpa using hm.symm
    have hpower : e.symm (Pi.mulSingle i z) =
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) ^ m :=
      (congrArg (fun t : Multiplicative (ZMod (n : ℕ)) =>
        e.symm (Pi.mulSingle i t)) hz).trans
        ((congrArg e.symm
          (Pi.mulSingle_pow i (Multiplicative.ofAdd (1 : ZMod (n : ℕ))) m)).trans
          (map_pow e.symm
            (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n : ℕ)))) m))
    have hmem :=
      P.pow_mem
        ((le_iSup
          (fun i =>
            Subgroup.zpowers
              (sUnitKummerKernelGenerator
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S i)) i)
          (Subgroup.mem_zpowers
            (sUnitKummerKernelGenerator
              (K := K) (Omega := Omega) E n hmu
              p v hp hv hn r eG S i)))
        m
    exact hpower.symm ▸ hmem
  have hesigma :
      e sigma ∈ P.map e.toMonoidHom := by
    apply Subgroup.pi_mem_of_mulSingle_mem (e sigma)
    intro i
    refine
      ⟨e.symm (Pi.mulSingle i (e sigma i)),
        hsingle i (e sigma i), ?_⟩
    exact e.apply_symm_apply _
  obtain ⟨tau, htau, htauSigma⟩ := hesigma
  have htauEq : tau = sigma :=
    e.injective htauSigma
  exact show sigma ∈ (P : Set _) from htauEq ▸ htau

/-- Every standard restriction-kernel generator has exact order `n`. -/
theorem orderOf_sUnitKummerKernelGenerator
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    orderOf
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      (n : ℕ) := by
  let e :=
    chosenEnlargedSUnitKummerRestrictionKernelEquivPiZMod
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let I := Fin
    (totalPlaceCard (K := K)
      (enlargeByFiniteKummerRadicalSupport (K := K) (L := E) n hmu S) - r)
  let j : I := i
  let c : I → Multiplicative (ZMod (n : ℕ)) :=
    Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (n : ℕ)))
  change orderOf (e.symm c) = (n : ℕ)
  have hone : orderOf (Multiplicative.ofAdd (1 : ZMod (n : ℕ))) = (n : ℕ) :=
    (orderOf_ofAdd_eq_addOrderOf (1 : ZMod (n : ℕ))).trans
      (ZMod.addOrderOf_one (n : ℕ))
  have hc : orderOf c = (n : ℕ) :=
    (orderOf_piMulSingle
      (M := fun _ : I => Multiplicative (ZMod (n : ℕ)))
      j (Multiplicative.ofAdd (1 : ZMod (n : ℕ)))).trans hone
  exact (e.symm.orderOf_eq c).trans hc

/-- The cyclic fixed field attached to the `i`-th coordinate of the
actual relative Galois group `Gal(N/E)`. -/
noncomputable def sUnitKummerCoordinateFixedField
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :=
  enlargedSUnitKummerCyclicFixedField
    (K := K) (Omega := Omega) E n hmu
    (galois_pow_eq_one_of_equiv_pi_zmod
      (K := K) E n r eG) S
    (sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)

/-- Each coordinate fixed field has relative degree exactly `n` in
the full `S`-unit Kummer field. -/
theorem sUnitKummerCoordinateFixedField_finrank
    {Omega : Type*} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    Module.finrank
        (sUnitKummerCoordinateFixedField
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
        (fullSUnitKummerExtension
          (K := K) (Omega := Omega) n
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S)) =
      (n : ℕ) := by
  unfold sUnitKummerCoordinateFixedField
  rw [enlargedSUnitKummerCyclicFixedField_finrank
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i),
    Subgroup.orderOf_coe,
    orderOf_sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i]

end GeneralKummer

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.BasePlaceSelection
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Base-place selection for S-unit Kummer extensions

This file constructs infinite full-decomposition candidate sets and chooses
pairwise distinct base places outside the finite avoidance set. Distinctness
is obtained from Mathlib's Hall marriage theorem.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

/-- Base finite places lying below a full-decomposition place for the
cyclic coordinate extension `N/N_i`. -/
noncomputable def sUnitKummerCoordinateBasePlaceCandidates
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    Set (HeightOneSpectrum (𝓞 K)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  letI : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let Ni :=
    enlargedSUnitKummerCyclicFixedField
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  letI : NumberField Ni :=
    NumberField.of_module_finite K Ni
  let _ : IsGalois Ni N :=
    enlargedSUnitKummerCyclicFixedField_isGalois
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  exact
    {w | ∃ q : HeightOneSpectrum (𝓞 Ni),
      _root_.finitePlaceBelow (K := K) q = w ∧
      _root_.finitePlaceDecompositionGroup
        (K := Ni) (L := N) q = ⊤}

/-- Each cyclic coordinate extension supplies infinitely many base
finite places below completely decomposed places. -/
theorem sUnitKummerCoordinateBasePlaceCandidates_infinite
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    (sUnitKummerCoordinateBasePlaceCandidates
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i).Infinite := by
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
  let : NumberField N :=
    NumberField.of_module_finite K N
  let Ni :=
    sUnitKummerCoordinateFixedField
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let : NumberField Ni :=
    NumberField.of_module_finite K Ni
  let : IsGalois Ni N :=
    enlargedSUnitKummerCyclicFixedField_isGalois
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  let : IsCyclic (N ≃ₐ[Ni] N) :=
    enlargedSUnitKummerCyclicFixedField_isCyclic
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  have hdegree : Module.finrank Ni N = (n : ℕ) := by
    simpa only [Ni, N, S'] using
      sUnitKummerCoordinateFixedField_finrank
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i
  have hcard : Nat.card (N ≃ₐ[Ni] N) = p ^ v := by
    calc
      Nat.card (N ≃ₐ[Ni] N) = Module.finrank Ni N :=
        IsGalois.card_aut_eq_finrank Ni N
      _ = (n : ℕ) := hdegree
      _ = p ^ v := hn
  have hfull :=
    Cohomology.cyclic_prime_power_infinite_fullDecompositionPlaces
      (K := Ni) (L := N) hp hv hcard
  intro hfinite
  have hpre :=
    _root_.Set.Finite.preimage_finitePlaceBelow
      (K := K) (L := Ni) hfinite
  apply hfull
  apply hpre.subset
  intro q hq
  change _root_.finitePlaceBelow (K := K) q ∈
    sUnitKummerCoordinateBasePlaceCandidates
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  change ∃ q' : HeightOneSpectrum (𝓞 Ni),
    _root_.finitePlaceBelow (K := K) q' =
      _root_.finitePlaceBelow (K := K) q ∧
    _root_.finitePlaceDecompositionGroup
      (K := Ni) (L := N) q' = ⊤
  exact ⟨q, rfl, hq⟩

/-- The finite set avoided in the prime choice: the enlarged support,
all base primes ramified in the full Kummer extension, and the support of
the exponent `n`. -/
noncomputable def sUnitKummerAvoidedBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  letI : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  letI : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  letI : NumberField N :=
    NumberField.of_module_finite K N
  exact
    (S' ∪
      _root_.ramifiedBaseFinitePlaces
        (K := K) (L := N)) ∪
      chosenUnitFiniteSupport (K := K)
        (Units.mk0 ((n : ℕ) : K) hnK)

/-- The enlarged support is contained in the finite avoidance set. -/
theorem
    enlargeByFiniteKummerRadicalSupport_subset_sUnitKummerAvoidedBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S ⊆
      sUnitKummerAvoidedBasePlaces
        (K := K) (Omega := Omega) E n hmu S := by
  unfold sUnitKummerAvoidedBasePlaces
  dsimp only
  intro w hw
  exact
    Finset.mem_union_left _
      (Finset.mem_union_left _ hw)

/-- Simultaneously choose distinct full-decomposition candidates outside
the enlarged support, the ramified primes of `N/K`, and the support of `n`. -/
theorem exists_sUnitKummerChosenBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ f :
        Fin
            (sUnitKummerPrimeCount
              (K := K) E n hmu r S) →
          HeightOneSpectrum (𝓞 K),
      Function.Injective f ∧
        ∀ i,
          f i ∈
              sUnitKummerCoordinateBasePlaceCandidates
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S i ∧
            f i ∉
              sUnitKummerAvoidedBasePlaces
                (K := K) (Omega := Omega) E n hmu S := by
  let q :=
    sUnitKummerPrimeCount
      (K := K) E n hmu r S
  let A :
      Fin q → Set (HeightOneSpectrum (𝓞 K)) :=
    fun i =>
      sUnitKummerCoordinateBasePlaceCandidates
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i \
        (sUnitKummerAvoidedBasePlaces
          (K := K) (Omega := Omega) E n hmu S : Set _)
  have hA : ∀ i, (A i).Infinite := by
    intro i
    exact
      (sUnitKummerCoordinateBasePlaceCandidates_infinite
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i).sdiff
        (sUnitKummerAvoidedBasePlaces
          (K := K) (Omega := Omega) E n hmu S).finite_toSet
  classical
  choose B hBsub hBcard using
    fun i => (hA i).exists_subset_card_eq q
  have hHall :
      ∀ t : Finset (Fin q),
        t.card ≤ (t.biUnion B).card := by
    intro t
    by_cases ht : t.Nonempty
    · obtain ⟨i, hi⟩ := ht
      calc
        t.card ≤ q := by
          simpa using t.card_le_univ
        _ = (B i).card := (hBcard i).symm
        _ ≤ (t.biUnion B).card :=
          Finset.card_le_card
            (Finset.subset_biUnion_of_mem B hi)
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨f, hf, hfB⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp
      hHall
  refine ⟨f, hf, ?_⟩
  intro i
  exact hBsub i (hfB i)

/-- The chosen ordered family of base primes. -/
noncomputable def sUnitKummerChosenBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Fin
        (sUnitKummerPrimeCount
          (K := K) E n hmu r S) →
      HeightOneSpectrum (𝓞 K) :=
  Classical.choose
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)

/-- The chosen base primes are pairwise distinct. -/
theorem sUnitKummerChosenBasePlaces_injective
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S) :=
  (Classical.choose_spec
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)).1

/-- Each chosen base prime lies below a completely decomposed place in
its coordinate fixed field. -/
theorem
    sUnitKummerChosenBasePlaces_mem_coordinateBasePlaceCandidates
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i ∈
      sUnitKummerCoordinateBasePlaceCandidates
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i :=
  ((Classical.choose_spec
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)).2 i).1

/-- Every chosen base prime avoids the enlarged support, the ramified
primes of the full Kummer extension, and the support of `n`. -/
theorem sUnitKummerChosenBasePlaces_not_mem_avoided
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i ∉
      sUnitKummerAvoidedBasePlaces
        (K := K) (Omega := Omega) E n hmu S :=
  ((Classical.choose_spec
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)).2 i).2

/-- The exponent `n` is a unit at every chosen base prime. -/
theorem sUnitKummerChosenBasePlaces_valuation_natCast_eq_one
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i).valuation K
          ((n : ℕ) : K) =
      1 := by
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ :=
    Units.mk0 ((n : ℕ) : K) hnK
  have hnotSupport :
      sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i ∉
        chosenUnitFiniteSupport (K := K) nUnit := by
    intro hmem
    apply
      sUnitKummerChosenBasePlaces_not_mem_avoided
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i
    unfold sUnitKummerAvoidedBasePlaces
    dsimp only
    exact Finset.mem_union_right _ hmem
  have hunit :=
    (mem_SUnitGroup_iff
      (K := K) (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
      (mem_sUnitGroup_chosenUnitFiniteSupport (K := K) nUnit)
      (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
      hnotSupport
  simpa [nUnit] using hunit

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.CoordinatePlaces
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Coordinate places in an S-unit Kummer extension

This file lifts the chosen base places to coordinate places in the full
Kummer extension and proves the required decomposition and unramifiedness
properties.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

/-- A completely decomposed coordinate place above the `i`-th chosen
base prime. -/
theorem exists_sUnitKummerCoordinatePlace
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    let Ni :=
      enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
    letI : NumberField Ni :=
      NumberField.of_module_finite K Ni
    letI : IsGalois Ni N :=
      enlargedSUnitKummerCyclicFixedField_isGalois
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
    ∃ q : HeightOneSpectrum (𝓞 Ni),
      _root_.finitePlaceBelow (K := K) q =
          sUnitKummerChosenBasePlaces
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i ∧
        _root_.finitePlaceDecompositionGroup
            (K := Ni) (L := N) q =
          ⊤ := by
  dsimp only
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
  let Ni :=
    enlargedSUnitKummerCyclicFixedField
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  let : NumberField Ni :=
    NumberField.of_module_finite K Ni
  let : IsGalois Ni N :=
    enlargedSUnitKummerCyclicFixedField_isGalois
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  have h :=
    sUnitKummerChosenBasePlaces_mem_coordinateBasePlaceCandidates
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  change ∃ q : HeightOneSpectrum (𝓞 Ni),
    _root_.finitePlaceBelow (K := K) q =
        sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i ∧
      _root_.finitePlaceDecompositionGroup
          (K := Ni) (L := N) q =
        ⊤ at h
  exact h

/-- The selected coordinate place above the `i`-th chosen base prime. -/
noncomputable def sUnitKummerCoordinatePlace
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :=
  Classical.choose
    (exists_sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)

/-- The selected coordinate place lies over the corresponding chosen
base prime. -/
@[simp]
theorem sUnitKummerCoordinatePlace_below
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    let Ni :=
      enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
    letI : NumberField Ni :=
      NumberField.of_module_finite K Ni
    _root_.finitePlaceBelow (K := K)
        (sUnitKummerCoordinatePlace
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i :=
  (Classical.choose_spec
    (exists_sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)).1

/-- The selected coordinate place is completely decomposed in the full
Kummer extension over its coordinate fixed field. -/
@[simp]
theorem sUnitKummerCoordinatePlace_decompositionGroup
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    let Ni :=
      enlargedSUnitKummerCyclicFixedField
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
    letI : NumberField Ni :=
      NumberField.of_module_finite K Ni
    letI : IsGalois Ni N :=
      enlargedSUnitKummerCyclicFixedField_isGalois
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S
        (sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i)
    _root_.finitePlaceDecompositionGroup
        (K := Ni) (L := N)
        (sUnitKummerCoordinatePlace
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      ⊤ :=
  (Classical.choose_spec
    (exists_sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i)).2

/-- The `i`-th selected base prime is unramified in the full Kummer
extension. -/
theorem sUnitKummerChosenBasePlace_not_mem_ramified
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i ∉
      _root_.ramifiedBaseFinitePlaces
        (K := K) (L := N) := by
  dsimp only
  intro hram
  apply
    sUnitKummerChosenBasePlaces_not_mem_avoided
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  unfold sUnitKummerAvoidedBasePlaces
  dsimp only
  exact
    Finset.mem_union_left _
      (Finset.mem_union_right _ hram)

/-- The chosen completed place at `p_i` is unramified in `N/K`. -/
theorem sUnitKummerChosenBasePlace_isUnramified
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    _root_.ChosenFinitePlaceIsUnramified
      (K := K) (L := N)
      (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i) := by
  dsimp only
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
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  apply
    _root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
  by_contra hram
  apply
    sUnitKummerChosenBasePlace_not_mem_ramified
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
  exact
    ⟨_,
      _root_.finitePlaceExtensionCentre_liesOver
        (K := K)
        (L := N)
        _
        (_root_.chosenFinitePlaceExtension
          (L := N) _),
      hram⟩

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.PrimeSet
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The finite prime set for an S-unit Kummer extension

This file packages the chosen base places as a finite set and proves its
cardinality and disjointness properties.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

/-- The finite set `T` of primes chosen for the coordinate cyclic extensions
that detect the enlarged `S`-unit Kummer radical. -/
noncomputable def sUnitKummerPrimeSet
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  Finset.univ.image
    (sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)

/-- The chosen prime set has the required cardinality `s-r`. -/
@[simp]
theorem sUnitKummerPrimeSet_card
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S).card =
        sUnitKummerPrimeCount
          (K := K) E n hmu r S := by
  rw [sUnitKummerPrimeSet,
    Finset.card_image_of_injective Finset.univ
      (sUnitKummerChosenBasePlaces_injective
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S),
    Finset.card_univ, Fintype.card_fin]

/-- The chosen prime set is disjoint from the enlarged finite Kummer-radical support. -/
theorem sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Disjoint
      (sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S)
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S) := by
  rw [Finset.disjoint_left]
  intro w hwT hwS
  rw [sUnitKummerPrimeSet, Finset.mem_image] at hwT
  obtain ⟨i, -, hi⟩ := hwT
  subst w
  exact
    sUnitKummerChosenBasePlaces_not_mem_avoided
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
      (enlargeByFiniteKummerRadicalSupport_subset_sUnitKummerAvoidedBasePlaces
        (K := K) (Omega := Omega) E n hmu S hwS)

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.DecompositionFields
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Decomposition groups and fields for S-unit Kummer prime selection

This file identifies the chosen decomposition groups with the cyclic
coordinate subgroups, proves complete splitting in the prescribed extension,
and identifies the associated decomposition fields.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

/-- The coordinate generator lies in the chosen global decomposition
group. -/
theorem sUnitKummerKernelGenerator_mem_decompositionGroup
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    ((sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i :
          (enlargedSUnitKummerRestrictionHom
            (K := K) (Omega := Omega) E n hmu
            (galois_pow_eq_one_of_equiv_pi_zmod
              (K := K) E n r eG) S).ker) :
        Gal(N/K)) ∈
      _root_.finitePlaceDecompositionGroup
        (K := K) (L := N)
        (sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) := by
  dsimp only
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
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  let sigmaKer :=
    sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let sigma : Gal(N/K) :=
    sigmaKer.1
  let P : Subgroup Gal(N/K) :=
    Subgroup.zpowers sigma
  let Ni := IntermediateField.fixedField P
  let : NumberField Ni :=
    NumberField.of_module_finite K Ni
  let : IsGalois Ni N :=
    enlargedSUnitKummerCyclicFixedField_isGalois
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG)
      S sigmaKer
  let : IsScalarTower K Ni N :=
    IntermediateField.isScalarTower_mid Ni
  let : IsMulCommutative Gal(N/K) :=
    KummerTheory.kummerRadicalExtension_isMulCommutative
      n hmu (fullSUnitKummerSubgroup (K := K) n S').1
  let q : HeightOneSpectrum (𝓞 Ni) :=
    sUnitKummerCoordinatePlace
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let tau : N ≃ₐ[Ni] N :=
    IntermediateField.subgroupEquivAlgEquiv P
      ⟨sigma, Subgroup.mem_zpowers sigma⟩
  have hq :
      _root_.finitePlaceBelow (K := K) q =
        sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i :=
    sUnitKummerCoordinatePlace_below
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  have hfull :
      _root_.finitePlaceDecompositionGroup
          (K := Ni) (L := N) q =
        ⊤ :=
    sUnitKummerCoordinatePlace_decompositionGroup
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  have hmem :=
    restrictAutomorphismScalars_mem_finitePlaceDecompositionGroup_of_relative_eq_top
      (F := K) (M := Ni) (L := N)
      _ q hq hfull tau
  have htau :
      sigma =
        RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := K) (M := Ni) tau := by
    apply AlgEquiv.ext
    intro x
    rfl
  change
    sigma ∈ finitePlaceDecompositionGroup
      (sUnitKummerChosenBasePlaces E n hmu p v hp hv hn r eG S i)
  rw [htau]
  exact hmem

/-- The chosen global decomposition group is exactly the cyclic
coordinate subgroup generated by `σᵢ`. -/
theorem sUnitKummerChosenDecompositionGroup_eq_zpowers
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    _root_.finitePlaceDecompositionGroup
        (K := K) (L := N)
        (sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i) =
      Subgroup.zpowers
        ((sUnitKummerKernelGenerator
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i :
              (enlargedSUnitKummerRestrictionHom
                (K := K) (Omega := Omega) E n hmu
                (galois_pow_eq_one_of_equiv_pi_zmod
                  (K := K) E n r eG) S).ker) :
          Gal(N/K)) := by
  dsimp only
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
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  let D :=
    _root_.finitePlaceDecompositionGroup
      (K := K) (L := N)
      (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  let sigmaKer :=
    sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let sigma : Gal(N/K) :=
    sigmaKer.1
  let : Finite Gal(N/K) :=
    finite_fullSUnitKummerExtension_galois
      (K := K) (Omega := Omega) n
      (by
        exact_mod_cast n.ne_zero)
      hmu S'
  let : IsCyclic D :=
    finitePlaceDecompositionGroup_isCyclic_of_chosenUnramified
      (F := K) (L := N)
      _
      (sUnitKummerChosenBasePlace_isUnramified
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  have hsigma : sigma ∈ D :=
    sUnitKummerKernelGenerator_mem_decompositionGroup
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let sigmaD : D := ⟨sigma, hsigma⟩
  have horderD : orderOf sigmaD = (n : ℕ) := by
    calc
      orderOf sigmaD = orderOf sigma := by
        simpa only [sigmaD] using
          Subgroup.orderOf_mk sigma hsigma
      _ = orderOf sigmaKer := by
        simpa only [sigma] using
          Subgroup.orderOf_coe sigmaKer
      _ = (n : ℕ) :=
        orderOf_sUnitKummerKernelGenerator
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i
  have hlower : (n : ℕ) ≤ Nat.card D := by
    rw [← horderD]
    exact orderOf_le_card
  let := Fintype.ofFinite D
  have hpow (g : D) : g ^ (n : ℕ) = 1 := by
    apply Subtype.ext
    exact
      fullSUnitKummerExtension_galois_pow_eq_one
        (K := K) (Omega := Omega) n hmu S' g.1
  have hupper : Nat.card D ≤ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card D =
          (Finset.univ.filter
            (fun g : D => g ^ (n : ℕ) = 1)).card := by
        simp only [hpow, Finset.filter_true, Finset.card_univ]
      _ ≤ (n : ℕ) :=
        IsCyclic.card_pow_eq_one_le n.pos
  have hcard : Nat.card D = (n : ℕ) :=
    le_antisymm hupper hlower
  have hgen :
      Subgroup.zpowers sigmaD = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, horderD, hcard]
  calc
    D = (⊤ : Subgroup D).map D.subtype := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    _ = (Subgroup.zpowers sigmaD).map D.subtype := by
      rw [hgen]
    _ = Subgroup.zpowers sigma := by
      rw [MonoidHom.map_zpowers]
      congr 1

/-- Every prime selected by the Kummer construction splits completely in the
prescribed extension `E / K`.  The selected decomposition group
upstairs is generated by an element of the kernel of restriction to
`E`, so complete splitting follows from the actual tower restriction
formula. -/
theorem finitePlaceSplitsCompletely_of_mem_sUnitKummerPrimeSet
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∀ w,
      w ∈ sUnitKummerPrimeSet
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := E) w := by
  intro w hw
  rw [sUnitKummerPrimeSet, Finset.mem_image] at hw
  obtain ⟨i, -, rfl⟩ := hw
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let _ : NumberField N :=
    NumberField.of_module_finite K N
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
  let : IsScalarTower K E N := by
    infer_instance
  apply
    finitePlaceSplitsCompletely_of_decompositionGroup_le_restrictNormalHom_ker
      (K := K) (E := E) (N := N)
  rw [
    sUnitKummerChosenDecompositionGroup_eq_zpowers
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i]
  apply Subgroup.zpowers_le.mpr
  simpa only [enlargedSUnitKummerRestrictionHom, N, S'] using
    (sUnitKummerKernelGenerator
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i).property

/-- The decomposition field of the chosen base place is the coordinate fixed
field used in the Kummer prime-selection construction. -/
theorem sUnitKummerChosenDecompositionField_eq_coordinateFixedField
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let N :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    letI : FiniteDimensional K N :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hnK hmu S'
    letI : IsGalois K N :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S'
    letI : NumberField N :=
      NumberField.of_module_finite K N
    IntermediateField.fixedField
        (_root_.finitePlaceDecompositionGroup
          (K := K) (L := N)
          (sUnitKummerChosenBasePlaces
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i)) =
      sUnitKummerCoordinateFixedField
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i := by
  dsimp only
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
  let _ : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  rw [
    sUnitKummerChosenDecompositionGroup_eq_zpowers
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i]
  rfl

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.FinitePlaceDecomposition
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Kummer radicals and finite-place decomposition fields

For a finite Galois extension containing an `n`-th root `β` of a
base-field unit `a`, this file identifies the local `n`-th-power
condition on `a` with membership of `β` in the decomposition field.

The proof uses the canonical comparison between the two models of the
finite-place completion and the algebraic localization realization of
the decomposition field.  The only Kummer input is the usual fact that
two roots with the same `n`-th power differ by an `n`-th root of unity.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory

noncomputable section

namespace KummerTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField K] [FiniteDimensional K L] in
/-- If a Kummer radicand is an `n`-th power in an absolute-value
completion, its chosen root lies in the corresponding decomposition
field.  This is the completion-level source behind both the finite and
archimedean localization arguments. -/
theorem
    kummerRadicand_root_mem_decompositionFixedField_of_mem_nthPowerSubgroup
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (beta : Lˣ)
    (hbeta :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom a)
    (ha :
      Units.map
            (algebraMap K vK.Completion).toMonoidHom a ∈
        (powMonoidHom (n : ℕ) :
          vK.Completionˣ →* vK.Completionˣ).range) :
    (beta : L) ∈
      IntermediateField.fixedField
        (absoluteValueDecompositionGroup K w.1) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let C := vK.Completion
  let E := LocalizedCompletion vK w
  let toE :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let aC : Cˣ :=
    Units.map (algebraMap K C).toMonoidHom a
  have hbeta_val :
      (beta : L) ^ (n : ℕ) =
        algebraMap K L (a : K) := by
    simpa using congrArg Units.val hbeta
  obtain ⟨yC, hyC⟩ :=
    (MonoidHom.mem_range
      (G := Cˣ)).mp ha
  rw [powMonoidHom_apply] at hyC
  let betaE : Eˣ :=
    Units.map toE.toMonoidHom beta
  let yE : Eˣ :=
    Units.map (algebraMap C E).toMonoidHom yC
  have hbetaE :
      betaE ^ (n : ℕ) =
        Units.map (algebraMap C E).toMonoidHom aC := by
    apply Units.ext
    change
      toE (beta : L) ^ (n : ℕ) =
        algebraMap C E (algebraMap K C (a : K))
    calc
      toE (beta : L) ^ (n : ℕ) =
          toE ((beta : L) ^ (n : ℕ)) := by
        exact
          (map_pow toE (beta : L) (n : ℕ)).symm
      _ = toE (algebraMap K L (a : K)) := by
        rw [hbeta_val]
      _ = algebraMap C E (algebraMap K C (a : K)) :=
        AbsoluteValue.toAlgebraicLocalization_algebraMap
          vK w.1 w.2 (a : K)
  have hyE :
      yE ^ (n : ℕ) =
        Units.map (algebraMap C E).toMonoidHom aC := by
    calc
      yE ^ (n : ℕ) =
          Units.map (algebraMap C E).toMonoidHom
            (yC ^ (n : ℕ)) := by
        exact
          (map_pow
            (Units.map (algebraMap C E).toMonoidHom)
            yC (n : ℕ)).symm
      _ = Units.map (algebraMap C E).toMonoidHom aC := by
        rw [hyC]
  let q : Eˣ := betaE / yE
  have hq : q ^ (n : ℕ) = 1 :=
    KummerTheory.div_pow_eq_one_of_pow_eq_pow
      (hbetaE.trans hyE.symm)
  obtain ⟨zeta, hzeta_mem⟩ := hmu
  have hzeta :
      IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).mp hzeta_mem
  have hzetaE :
      IsPrimitiveRoot
        (algebraMap C E (algebraMap K C zeta))
        (n : ℕ) :=
    (hzeta.map_of_injective
        (algebraMap K C).injective).map_of_injective
      (algebraMap C E).injective
  have hq_val :
      (q : E) ^ (n : ℕ) = 1 := by
    simpa using congrArg Units.val hq
  obtain ⟨i, _hi, hzetaq⟩ :=
    hzetaE.eq_pow_of_pow_eq_one hq_val
  have hbeta_base :
      toE (beta : L) ∈
        Set.range (algebraMap C E) := by
    refine
      ⟨(algebraMap K C zeta) ^ i * (yC : C), ?_⟩
    calc
      algebraMap C E
            ((algebraMap K C zeta) ^ i * (yC : C)) =
          (algebraMap C E (algebraMap K C zeta)) ^ i *
            algebraMap C E (yC : C) := by
        rw [map_mul, map_pow]
      _ = (q : E) * (yE : E) := by
        rw [hzetaq]
        rfl
      _ = toE (beta : L) := by
        simpa [betaE] using
          congrArg Units.val
            (show q * yE = betaE by simp [q])
  have hcomap :
      (beta : L) ∈
        ((algebraMap C E).fieldRange).comap toE :=
    hbeta_base
  rw [
    localizedCompletion_baseField_comap_eq_fixedField_decompositionGroup
      vK hvK w] at hcomap
  simpa [C, E, toE] using hcomap

omit [FiniteDimensional K L] in
/-- A Kummer radicand is an `n`-th power in the finite-place completion
exactly when its chosen root belongs to the decomposition field at the
chosen extension of that place. -/
theorem
    finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
    (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (beta : Lˣ)
    (hbeta :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom a) :
    Units.map
          (algebraMap K (v.adicCompletion K)).toMonoidHom a ∈
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion K)ˣ →*
            (v.adicCompletion K)ˣ).range ↔
      (beta : L) ∈
        IntermediateField.fixedField
          (absoluteValueDecompositionGroup K
            (chosenFinitePlaceExtension (L := L) v).1) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let C := vK.Completion
  let E := LocalizedCompletion vK w
  let toE :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let e :
      Cˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let aC : Cˣ :=
    Units.map (algebraMap K C).toMonoidHom a
  have he_base (u : Kˣ) :
      e (Units.map (algebraMap K C).toMonoidHom u) =
        Units.map
          (algebraMap K (v.adicCompletion K)).toMonoidHom u := by
    apply Units.ext
    change finitePlaceCompletionRingHom v (algebraMap K C (u : K)) =
      algebraMap K (v.adicCompletion K) (u : K)
    rw [← AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.toCompletion_apply,
      finitePlaceCompletionRingHom_coe]
    rfl
  have hbeta_val :
      (beta : L) ^ (n : ℕ) =
        algebraMap K L (a : K) := by
    simpa using congrArg Units.val hbeta
  constructor
  · intro ha
    apply
      kummerRadicand_root_mem_decompositionFixedField_of_mem_nthPowerSubgroup
        (K := K) (L := L) vK hvK w n hmu a beta hbeta
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mp ha
    rw [powMonoidHom_apply] at hy
    apply
      (MonoidHom.mem_range
        (G := Cˣ)).mpr
    refine ⟨e.symm y, ?_⟩
    rw [powMonoidHom_apply]
    apply e.injective
    calc
      e ((e.symm y) ^ (n : ℕ)) =
          (e (e.symm y)) ^ (n : ℕ) :=
        map_pow e (e.symm y) (n : ℕ)
      _ = y ^ (n : ℕ) := by
        rw [e.apply_symm_apply]
      _ =
          Units.map
            (algebraMap K
              (v.adicCompletion K)).toMonoidHom a := hy
      _ = e aC := (he_base a).symm
  · intro hfixed
    have hcomap :
        (beta : L) ∈
          ((algebraMap C E).fieldRange).comap toE := by
      rw [
        localizedCompletion_baseField_comap_eq_fixedField_decompositionGroup
          vK hvK w]
      simpa [vK, w] using hfixed
    change
      toE (beta : L) ∈ Set.range (algebraMap C E)
      at hcomap
    obtain ⟨y, hy⟩ := hcomap
    have hy_ne : y ≠ 0 := by
      intro hy_zero
      have hbeta_zero : (beta : L) = 0 := by
        apply toE.injective
        calc
          toE (beta : L) =
              algebraMap C E y := hy.symm
          _ = 0 := by rw [hy_zero, map_zero]
          _ = toE 0 := (map_zero toE).symm
      exact beta.ne_zero hbeta_zero
    let yC : Cˣ := Units.mk0 y hy_ne
    have hyC : yC ^ (n : ℕ) = aC := by
      apply Units.ext
      apply (algebraMap C E).injective
      change
        algebraMap C E (y ^ (n : ℕ)) =
          algebraMap C E (algebraMap K C (a : K))
      calc
        algebraMap C E (y ^ (n : ℕ)) =
            (algebraMap C E y) ^ (n : ℕ) := by
          exact
            map_pow (algebraMap C E) y (n : ℕ)
        _ = toE (beta : L) ^ (n : ℕ) := by
          rw [hy]
        _ = toE ((beta : L) ^ (n : ℕ)) := by
          exact
            (map_pow toE (beta : L) (n : ℕ)).symm
        _ = toE (algebraMap K L (a : K)) := by
          rw [hbeta_val]
        _ = algebraMap C E (algebraMap K C (a : K)) :=
          AbsoluteValue.toAlgebraicLocalization_algebraMap
            vK w.1 w.2 (a : K)
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mpr
    refine ⟨e yC, ?_⟩
    rw [powMonoidHom_apply]
    calc
      (e yC) ^ (n : ℕ) =
          e (yC ^ (n : ℕ)) := by
        exact
          (map_pow e yC (n : ℕ)).symm
      _ = e aC := by rw [hyC]
      _ =
          Units.map
            (algebraMap K
              (v.adicCompletion K)).toMonoidHom a :=
        he_base a

end KummerTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.Conclusion
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The conclusion of S-unit Kummer prime selection

This file proves that the selected local power conditions cut out exactly
the finite Kummer radical and records the support-enlargement consequence
used by the global reciprocity argument.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

/-- The chosen primes cut out exactly the Kummer radical of `E / K`: an
enlarged `S`-unit is a local `n`-th power at every chosen
prime if and only if it has an `n`-th root in `E`. -/
theorem
    sUnitLocalPowerKernel_sUnitKummerPrimeSet_eq_comap_sUnitFiniteKummerRadical
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S
    sUnitLocalPowerKernel (K := K) n S' T =
      (sUnitFiniteKummerRadical
        (K := K) (L := E) n S').comap
          (SUnitGroup (K := K) S').subtype := by
  dsimp only
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  let : Algebra E N :=
    enlargedSUnitKummerAlgebra
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
  let : IsScalarTower K E N := by
    infer_instance
  change
    sUnitLocalPowerKernel (K := K) n S' T =
      (sUnitFiniteKummerRadical
        (K := K) (L := E) n S').comap
          (SUnitGroup (K := K) S').subtype
  ext x
  constructor
  · intro hx
    have hxLocal :
        ∀ w : T,
          Units.map
                (algebraMap K
                  ((w : HeightOneSpectrum (𝓞 K)).adicCompletion K)).toMonoidHom
                (x : Kˣ) ∈
            (powMonoidHom (n : ℕ) :
              ((w : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ →*
                ((w : HeightOneSpectrum (𝓞 K)).adicCompletion K)ˣ).range :=
      (mem_sUnitLocalPowerKernel_iff
        (K := K) n S' T x).mp hx
    let aFull :
        (fullSUnitKummerSubgroup (K := K) n S').1 :=
      sUnitToFullSUnitKummerSubgroup
        (K := K) n S' x
    have haN :
        (x : Kˣ) ∈
          KummerTheory.finiteKummerRadicalSubgroup
            (K := K) (L := N) n :=
      KummerTheory.le_finiteKummerRadicalSubgroup_kummerRadicalExtension
        (K := K) (Omega := Omega) n hnK
        (fullSUnitKummerSubgroup (K := K) n S').1
        aFull.property
    obtain ⟨beta, hbeta⟩ :=
      (KummerTheory.mem_finiteKummerRadicalSubgroup_iff
        (K := K) (L := N) n).mp haN
    have hbetaCoordinate
        (i : Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S)) :
        (beta : N) ∈
          sUnitKummerCoordinateFixedField
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i := by
      let wi :=
        sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i
      have hwiT : wi ∈ T := by
        change
          wi ∈
            Finset.univ.image
              (sUnitKummerChosenBasePlaces
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S)
        exact
          Finset.mem_image.mpr
            ⟨i, Finset.mem_univ i, rfl⟩
      let wT : T := ⟨wi, hwiT⟩
      have hlocal :
              Units.map
                (algebraMap K (wi.adicCompletion K)).toMonoidHom
                (x : Kˣ) ∈
            (powMonoidHom (n : ℕ) :
              (wi.adicCompletion K)ˣ →*
                (wi.adicCompletion K)ˣ).range := by
        simpa [wT, wi] using hxLocal wT
      have hfixed :
          (beta : N) ∈
            IntermediateField.fixedField
              (HilbertRamification.absoluteValueDecompositionGroup K
                (_root_.chosenFinitePlaceExtension
                  (L := N) wi).1) :=
        (KummerTheory.finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
            (K := K) (L := N) wi n hmu (x : Kˣ) beta hbeta).mp
          hlocal
      rw [
        ← sUnitKummerChosenDecompositionField_eq_coordinateFixedField
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i]
      simpa only [_root_.finitePlaceDecompositionGroup] using hfixed
    let R :=
      (enlargedSUnitKummerRestrictionHom
        (K := K) (Omega := Omega) E n hmu
        (galois_pow_eq_one_of_equiv_pi_zmod
          (K := K) E n r eG) S).ker
    let Fix : Subgroup R :=
      MulAction.stabilizer R (beta : N)
    have hgeneratorFix
        (i : Fin
          (sUnitKummerPrimeCount
            (K := K) E n hmu r S)) :
        sUnitKummerKernelGenerator
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i ∈
          Fix := by
      have hbi := hbetaCoordinate i
      change
        (beta : N) ∈
          IntermediateField.fixedField
            (Subgroup.zpowers
              ((sUnitKummerKernelGenerator
                  (K := K) (Omega := Omega) E n hmu
                  p v hp hv hn r eG S i :
                    R).1)) at hbi
      rw [IntermediateField.mem_fixedField_iff] at hbi
      have hfix :=
        hbi
          ((sUnitKummerKernelGenerator
              (K := K) (Omega := Omega) E n hmu
              p v hp hv hn r eG S i :
                R).1)
          (Subgroup.mem_zpowers
            ((sUnitKummerKernelGenerator
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S i :
                  R).1))
      rw [show Fix = MulAction.stabilizer R (beta : N) from rfl,
        MulAction.mem_stabilizer_iff]
      simpa only [
        MulAction.subgroup_smul_def,
        AlgEquiv.smul_def] using hfix
    have hspan :
        (⨆ i :
            Fin
              (sUnitKummerPrimeCount
                (K := K) E n hmu r S),
          Subgroup.zpowers
            (sUnitKummerKernelGenerator
              (K := K) (Omega := Omega) E n hmu
              p v hp hv hn r eG S i)) ≤
          Fix := by
      refine iSup_le ?_
      intro i
      exact Subgroup.zpowers_le.mpr (hgeneratorFix i)
    have hFixTop : Fix = ⊤ := by
      apply top_unique
      rw [
        ← iSup_zpowers_sUnitKummerKernelGenerator_eq_top
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S]
      exact hspan
    have hbetaKernel :
        (beta : N) ∈
          IntermediateField.fixedField
            (enlargedSUnitKummerRestrictionHom
              (K := K) (Omega := Omega) E n hmu
              (galois_pow_eq_one_of_equiv_pi_zmod
                (K := K) E n r eG) S).ker := by
      rw [IntermediateField.mem_fixedField_iff]
      intro sigma hsigma
      let sigmaR : R := ⟨sigma, hsigma⟩
      have hsigmaFix : sigmaR ∈ Fix := by
        rw [hFixTop]
        exact Subgroup.mem_top sigmaR
      have hfix :
          sigmaR • (beta : N) = (beta : N) := by
        exact
          MulAction.mem_stabilizer_iff.mp
            (show
              sigmaR ∈ MulAction.stabilizer R (beta : N) by
              simpa only [Fix] using hsigmaFix)
      simpa only [
        MulAction.subgroup_smul_def,
        AlgEquiv.smul_def] using hfix
    have hbetaEmbedded :
        (beta : N) ∈
          enlargedSUnitKummerEmbeddedExtension
            (K := K) (Omega := Omega) E n hmu
            (galois_pow_eq_one_of_equiv_pi_zmod
              (K := K) E n r eG) S := by
      rw [
        ← fixedField_enlargedSUnitKummerRestrictionHom_ker
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod
            (K := K) E n r eG) S]
      exact hbetaKernel
    change
      (beta : N) ∈ Set.range (algebraMap E N)
        at hbetaEmbedded
    obtain ⟨gamma, hgamma⟩ := hbetaEmbedded
    have hgamma_ne : gamma ≠ 0 := by
      intro hgammaZero
      apply beta.ne_zero
      calc
        (beta : N) = algebraMap E N gamma := hgamma.symm
        _ = 0 := by rw [hgammaZero, map_zero]
    let gammaUnit : Eˣ :=
      Units.mk0 gamma hgamma_ne
    change
      (x : Kˣ) ∈
        sUnitFiniteKummerRadical
          (K := K) (L := E) n S'
    apply
      (mem_sUnitFiniteKummerRadical_iff
        (K := K) (L := E) n S' (x : Kˣ)).mpr
    refine ⟨x.property, gammaUnit, ?_⟩
    apply Units.ext
    apply (algebraMap E N).injective
    change
      algebraMap E N (gamma ^ (n : ℕ)) =
        algebraMap E N
          (algebraMap K E ((x : Kˣ) : K))
    calc
      algebraMap E N (gamma ^ (n : ℕ)) =
          (beta : N) ^ (n : ℕ) := by
        rw [map_pow, hgamma]
      _ = algebraMap K N ((x : Kˣ) : K) := by
        simpa using congrArg Units.val hbeta
      _ =
          algebraMap E N
            (algebraMap K E ((x : Kˣ) : K)) := by
        rw [IsScalarTower.algebraMap_apply K E N]
  · intro hx
    change
      (x : Kˣ) ∈
        sUnitFiniteKummerRadical
          (K := K) (L := E) n S' at hx
    obtain ⟨_hxS, betaE, hbetaE⟩ :=
      (mem_sUnitFiniteKummerRadical_iff
        (K := K) (L := E) n S' (x : Kˣ)).mp hx
    let betaN : Nˣ :=
      Units.map (algebraMap E N).toMonoidHom betaE
    have hbetaN :
        betaN ^ (n : ℕ) =
          Units.map (algebraMap K N).toMonoidHom
            (x : Kˣ) := by
      calc
        betaN ^ (n : ℕ) =
            Units.map (algebraMap E N).toMonoidHom
              (betaE ^ (n : ℕ)) := by
          rw [map_pow]
        _ =
            Units.map (algebraMap E N).toMonoidHom
              (Units.map (algebraMap K E).toMonoidHom
                (x : Kˣ)) := by
          rw [hbetaE]
        _ =
            Units.map (algebraMap K N).toMonoidHom
              (x : Kˣ) := by
          apply Units.ext
          exact
            (IsScalarTower.algebraMap_apply
              K E N ((x : Kˣ) : K)).symm
    apply
      (mem_sUnitLocalPowerKernel_iff
        (K := K) n S' T x).mpr
    intro w
    have hw :
        (w : HeightOneSpectrum (𝓞 K)) ∈
          sUnitKummerPrimeSet
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S :=
      w.property
    rw [sUnitKummerPrimeSet, Finset.mem_image] at hw
    obtain ⟨i, _hi, hwi⟩ := hw
    have hbetaEmbedded :
        (betaN : N) ∈
          enlargedSUnitKummerEmbeddedExtension
            (K := K) (Omega := Omega) E n hmu
            (galois_pow_eq_one_of_equiv_pi_zmod
              (K := K) E n r eG) S := by
      change
        (betaN : N) ∈ Set.range (algebraMap E N)
      exact ⟨(betaE : E), rfl⟩
    have hbetaCoordinate :
        (betaN : N) ∈
          sUnitKummerCoordinateFixedField
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i := by
      exact
        enlargedSUnitKummerEmbeddedExtension_le_cyclicFixedField
          (K := K) (Omega := Omega) E n hmu
          (galois_pow_eq_one_of_equiv_pi_zmod
            (K := K) E n r eG) S
          (sUnitKummerKernelGenerator
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i)
          hbetaEmbedded
    have hbetaFixed :
        (betaN : N) ∈
          IntermediateField.fixedField
            (HilbertRamification.absoluteValueDecompositionGroup K
              (_root_.chosenFinitePlaceExtension
                (L := N)
                (sUnitKummerChosenBasePlaces
                  (K := K) (Omega := Omega) E n hmu
                  p v hp hv hn r eG S i)).1) := by
      have hdecomp :
          (betaN : N) ∈
            IntermediateField.fixedField
              (_root_.finitePlaceDecompositionGroup
                (K := K) (L := N)
                (sUnitKummerChosenBasePlaces
                  (K := K) (Omega := Omega) E n hmu
                  p v hp hv hn r eG S i)) := by
        rw [
          sUnitKummerChosenDecompositionField_eq_coordinateFixedField
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i]
        exact hbetaCoordinate
      simpa only [_root_.finitePlaceDecompositionGroup] using hdecomp
    have hlocal :=
      (KummerTheory.finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
          (K := K) (L := N)
          (sUnitKummerChosenBasePlaces
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S i)
          n hmu (x : Kˣ) betaN hbetaN).mpr
        hbetaFixed
    rw [← hwi]
    exact hlocal

/-- Enlarging `S` by the radical supports preserves the idelic
factorization `I_K = I_K^S Kˣ`. -/
theorem supportedAt_sup_principalSubgroup_eq_top_of_enlargeByRadicalSupport
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      IdeleGroup.supportedAt (K := K) (S : Set _) ⊔
        IdeleGroup.principalSubgroup K = ⊤) :
    IdeleGroup.supportedAt
          (K := K)
          (enlargeByFiniteKummerRadicalSupport
            (K := K) (L := L) n hmu S : Set _) ⊔
        IdeleGroup.principalSubgroup K =
      ⊤ := by
  apply top_unique
  rw [← hS]
  apply sup_le
  · exact
      (IdeleGroup.supportedAt_mono
        (K := K)
        (show
          (S : Set (HeightOneSpectrum (𝓞 K))) ⊆
            (enlargeByFiniteKummerRadicalSupport
              (K := K) (L := L) n hmu S : Set _) by
          intro v hv
          exact subset_enlargeByFiniteKummerRadicalSupport
            (K := K) (L := L) n hmu S hv)).trans le_sup_left
  · exact le_sup_right

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom

end

end
