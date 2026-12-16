module

public import LPPDeligneTraceForm
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-! Astra 6.2. The polarized ideal in the actual quartic order is a
free rank-four integral lattice. Both bounds come from I Ī = beta R. -/
noncomputable section
namespace LPPInvertibleLattice
open Polynomial LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice
open LPPIntegralTrace LPPIntegralDiscriminant LPPPolarizedInvolution FiniteDimensional Module
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 5600000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

theorem latticeSandwich {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b))
    (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (product : I*conjugateLattice (p:ℤ) a b I=
      Submodule.span (FullOrder (p:ℤ) a b) ({(beta:RationalOrder (p:ℤ) a b)}:Set _)) :
    ∃x y : (RationalOrder (p:ℤ) a b)ˣ,
      Submodule.span (FullOrder (p:ℤ) a b) ({(x:RationalOrder (p:ℤ) a b)}:Set _)≤I ∧
      I≤Submodule.span (FullOrder (p:ℤ) a b) ({(y:RationalOrder (p:ℤ) a b)}:Set _) := by
  let K := RationalOrder (p:ℤ) a b
  letI : Nontrivial K := ⟨⟨rationalBasis (p:ℤ) a b 0,0,
    (rationalBasis (p:ℤ) a b).ne_zero 0⟩⟩
  let J := conjugateLattice (p:ℤ) a b I
  have betaProd : (beta:K)∈I*J := by
    change (beta:K)∈I*conjugateLattice (p:ℤ) a b I
    rw [product]
    exact Submodule.mem_span_singleton_self _
  have someI : ∃x : K,x∈I ∧ x≠0 := by
    by_contra! no
    have h : I*J≤⊥ := Submodule.mul_le.mpr (by
      intro x hx y _hy
      rw [no x hx,zero_mul]
      exact Submodule.zero_mem _)
    have contra : (beta:K)=0 := by simpa using h betaProd
    exact (Units.ne_zero beta) contra
  obtain ⟨x,hx,x0⟩ := someI
  let y := conjugation (p:ℤ) a b x
  have jy : y∈J := (memConjugate _ _ _ _ _).mpr (by
    change conjugation (p:ℤ) a b (conjugation (p:ℤ) a b x)∈I
    rw [conjugationInvolutive (p:ℤ) a b x]
    exact hx)
  have y0 : y≠0 := fun h=>x0 ((conjugationInvolutive (p:ℤ) a b).injective
    (h.trans (map_zero (conjugation (p:ℤ) a b)).symm))
  let e := quarticEquiv large box r1
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual large box r1⟩
  let unitOf (z : K) (z0 : z≠0) : Kˣ :=
    Units.map e.toRingEquiv.toMonoidHom
      (Units.mk0 (e.symm z) (fun h=>z0 (e.symm.injective (h.trans (map_zero e.symm).symm))))
  have unitVal (z : K) (z0 : z≠0) : (unitOf z z0:K)=z := e.apply_symm_apply z
  let Y := unitOf y y0
  refine ⟨unitOf x x0,beta*Y⁻¹,?_,?_⟩
  · apply Submodule.span_le.mpr
    intro z zz
    have h : z=(unitOf x x0:K) := Set.mem_singleton_iff.mp zz
    rwa [h,unitVal]
  · intro z hz
    have prod : z*y∈I*J := Submodule.mul_mem_mul hz jy
    change z*y∈I*conjugateLattice (p:ℤ) a b I at prod
    rw [product] at prod
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp prod
    refine Submodule.mem_span_singleton.mpr ⟨r,?_⟩
    rw [Algebra.smul_def,Units.val_mul,←mul_assoc]
    rw [Algebra.smul_def] at hr
    change includeInt (p:ℤ) a b r*(beta:K)=z*y at hr
    rw [hr,mul_assoc,←unitVal y y0]
    exact congrArg (z * ·) (Y.mul_inv) |>.trans (mul_one z)

private def spanEquiv {p : ℕ} {a b : ℤ} (u : (RationalOrder (p:ℤ) a b)ˣ) :
    FullOrder (p:ℤ) a b≃ₗ[FullOrder (p:ℤ) a b]
      Submodule.span (FullOrder (p:ℤ) a b) ({(u:RationalOrder (p:ℤ) a b)}:Set _) := by
  let R := FullOrder (p:ℤ) a b
  let K := RationalOrder (p:ℤ) a b
  let V := Submodule.span R ({(u:K)}:Set K)
  let f : R→ₗ[R]V := (LinearMap.toSpanSingleton R K (u:K)).codRestrict V
    (fun r=>Submodule.mem_span_singleton.mpr ⟨r,rfl⟩)
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro r s h
    have e := congrArg (fun x : V=>(x:K)) h
    change r • (u:K)=s • (u:K) at e
    rw [Algebra.smul_def,Algebra.smul_def] at e
    have q := congrArg (fun t : K=>t*(↑u⁻¹:K)) e
    simp only [mul_assoc,u.mul_inv,mul_one] at q
    exact includeInjective (p:ℤ) a b q
  · intro x
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨r,Subtype.ext hr⟩

theorem freeRankFour {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b))
    (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (product : I*conjugateLattice (p:ℤ) a b I=
      Submodule.span (FullOrder (p:ℤ) a b) ({(beta:RationalOrder (p:ℤ) a b)}:Set _)) :
    Module.Free ℤ I ∧ Module.Finite ℤ I ∧ finrank ℤ I=4 := by
  let R := FullOrder (p:ℤ) a b
  obtain ⟨x,y,lower,upper⟩ := latticeSandwich large box r1 I beta product
  let go : R→ₗ[ℤ]I :=
    ((Submodule.inclusion lower).comp (spanEquiv x).toLinearMap).restrictScalars ℤ
  let back : I→ₗ[ℤ]R :=
    ((spanEquiv y).symm.toLinearMap.comp (Submodule.inclusion upper)).restrictScalars ℤ
  have goInj : Function.Injective go :=
    (Submodule.inclusion_injective lower).comp (spanEquiv x).injective
  have backInj : Function.Injective back :=
    (spanEquiv y).symm.injective.comp (Submodule.inclusion_injective upper)
  letI : Module.Free ℤ R := Module.Free.of_basis (fullBasis (p:ℤ) a b)
  letI : Module.Finite ℤ R := Module.Finite.of_basis (fullBasis (p:ℤ) a b)
  letI : Module.Finite ℤ I := Module.Finite.of_injective back backInj
  letI : Module.IsTorsionFree ℤ I := backInj.moduleIsTorsionFree back (map_smul back)
  have lowerRank := LinearMap.finrank_le_finrank_of_injective goInj
  have upperRank := LinearMap.finrank_le_finrank_of_injective backInj
  have rankR : finrank ℤ R=4 :=
    (Module.finrank_eq_card_basis (fullBasis (p:ℤ) a b)).trans (Fintype.card_fin 4)
  exact ⟨inferInstance,inferInstance,(le_antisymm upperRank lowerRank).trans rankR⟩

def inclusionZ (p : ℕ) (a b : ℤ)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b)) :
    I→ₗ[ℤ]RationalOrder (p:ℤ) a b :=
  I.subtype.restrictScalars ℤ

theorem latticeLocalization {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b))
    (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (product : I*conjugateLattice (p:ℤ) a b I=
      Submodule.span (FullOrder (p:ℤ) a b) ({(beta:RationalOrder (p:ℤ) a b)}:Set _)) :
    IsLocalizedModule ℤ⁰ (inclusionZ p a b I) := by
  let R := FullOrder (p:ℤ) a b
  let K := RationalOrder (p:ℤ) a b
  let S := Algebra.algebraMapSubmonoid R (ℤ⁰)
  have scalar (n : ℤ) : algebraMap R K (algebraMap ℤ R n) = (n : K) := by
    exact (IsScalarTower.algebraMap_apply ℤ R K n).symm.trans
      (RingHom.congr_fun (Subsingleton.elim (algebraMap ℤ K) (Int.castRingHom K)) n)
  obtain ⟨x,_y,lower,_upper⟩ := latticeSandwich large box r1 I beta product
  constructor
  · intro s
    let t : S := ⟨algebraMap ℤ R (s : ℤ), ⟨(s : ℤ), s.property, rfl⟩⟩
    have unit : IsUnit ((s : ℤ) : K) := (scalar (s : ℤ)) ▸ IsLocalization.map_units K t
    apply (Module.End.isUnit_iff _).mpr
    have action (x : K) : (algebraMap ℤ (Module.End ℤ K) (s : ℤ)) x = ((s : ℤ) : K) * x :=
      (Module.algebraMap_end_apply ℤ ℤ K (s : ℤ) x).trans (zsmul_eq_mul _ _)
    rw [funext action]
    simpa only [smul_eq_mul] using (unit.smul_bijective (β := K))
  · intro z
    obtain ⟨⟨r,t⟩,ht⟩ := IsLocalization.surj S ((↑x⁻¹:K)*z)
    obtain ⟨n, hn, heq⟩ := t.property
    let s : ℤ⁰ := ⟨n,hn⟩
    have hs : algebraMap R K (t : R) = (n : K) :=
      (congrArg (algebraMap R K) heq.symm).trans (scalar n)
    have hr : (s : ℤ) • ((↑x⁻¹:K)*z) = includeInt (p:ℤ) a b r := by
      rw [zsmul_eq_mul, show ((s : ℤ) : K) = algebraMap R K (t : R) from hs.symm, mul_comm]
      exact ht
    have mem : r • (x:K)∈I := lower (Submodule.mem_span_singleton.mpr ⟨r,rfl⟩)
    refine ⟨(⟨r • (x:K),mem⟩,s),?_⟩
    change (s:ℤ) • z=r • (x:K)
    calc
      _ = (x:K)*((s:ℤ) • ((↑x⁻¹:K)*z)) := by
        rw [mul_smul_comm,←mul_assoc,x.mul_inv,one_mul]
      _ = (x:K)*includeInt (p:ℤ) a b r := congrArg ((x:K) * ·) hr
      _ = _ := by rw [Algebra.smul_def,mul_comm]
  · intro u v equal
    have h : u=v := Subtype.ext equal
    exact ⟨1,congrArg (fun w=>(1 : ℤ⁰) • w) h⟩

end LPPInvertibleLattice
#print axioms LPPInvertibleLattice.latticeSandwich
#print axioms LPPInvertibleLattice.freeRankFour
#print axioms LPPInvertibleLattice.latticeLocalization
