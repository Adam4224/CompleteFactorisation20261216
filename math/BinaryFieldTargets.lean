module

public import BinaryReconstruction
public import SignedCertificates
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The public signed field target is a unit at the fixed binary place. -/
open Polynomial
open scoped Classical
namespace BinaryFieldTargets

theorem primitiveAtom (a b A : ℤ) (prim : IsCoprime a b) (odd : (A:ZMod 2)≠0) :
    (SignedCertificates.atom A a b).map (Int.castRingHom (ZMod 2))≠0 := by
  let c := Int.castRingHom (ZMod 2)
  intro hz
  rw [SignedCertificates.atom,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X] at hz
  rw [map_mul] at hz
  change C ((A:ZMod 2)*(a:ZMod 2))-C (b:ZMod 2)*X=0 at hz
  have h0 := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hz
  have h1 := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hz
  simp only [coeff_sub,coeff_C_mul,coeff_C,coeff_X,coeff_zero] at h0 h1
  norm_num at h0 h1
  have ha : (a:ZMod 2)=0 := h0.resolve_left odd
  have hb : (b:ZMod 2)=0 := h1
  obtain ⟨u,v,bez⟩ := prim
  have h := congrArg c bez
  simp [c,map_add,map_mul,ha,hb] at h

variable {g : ℤ[X]}
noncomputable abbrev bin (g : ℤ[X]) := g.map (Int.castRingHom (ZMod 2))

/-- The centered polynomial, the even perturbation and the scaled monic
polynomial have the same prescribed binary reduction on a continuing field. -/
theorem fieldReduction (f₀ G c f g : ℤ[X]) (A : ℤ) (field : f=f₀+2*G*c)
    (leading : f.leadingCoeff=A) (odd : (A:ZMod 2)=1)
    (scaled : f.scaleRoots A=C A*g) : bin g=bin f₀ := by
  let red := Int.castRingHom (ZMod 2)
  have hA : red A=1 := odd
  have lc : red f.leadingCoeff≠0 := by rw [leading,hA]; exact one_ne_zero
  have h := congrArg (Polynomial.map red) scaled
  rw [map_scaleRoots _ _ red lc,Polynomial.map_mul,Polynomial.map_C,hA,scaleRoots_one,C_1,one_mul] at h
  change g.map red=f₀.map red
  rw [← h,field,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  have zero : (2:ℤ[X]).map red=0 := by
    change Polynomial.mapRingHom red 2=0
    rw [map_ofNat]
    change (C (2:ZMod 2))=0
    rw [show (2:ZMod 2)=0 by decide,C_0]
  rw [zero,zero_mul,zero_mul,add_zero]

theorem unitDerivative (hg : Irreducible (bin g)) :
    AdjoinRoot.mk (bin g) ((derivative g).map (Int.castRingHom (ZMod 2))) ≠ 0 := by
  letI : Fact (Irreducible (bin g)) := ⟨hg⟩
  obtain ⟨a,b,bez⟩ := (separable_def' _).mp (PerfectField.separable_of_irreducible hg)
  rw [← derivative_map]
  intro dz
  have h := congrArg (AdjoinRoot.mk (bin g)) bez
  simp only [map_add,map_mul,AdjoinRoot.mk_self,map_one] at h
  change _ + _ * AdjoinRoot.mk (bin g) (derivative (bin g)) = 1 at h
  rw [dz] at h
  exact zero_ne_one (by simpa only [mul_zero,zero_add] using h)

theorem unitTarget {ι : Type*} (I : Finset ι) (hg : g.Monic)
    (hir : Irreducible (bin g)) (degree : 2≤g.natDegree)
    (A : ℤ) (a b : ι → ℤ) (m : ι → ℕ) (odd : (A:ZMod 2)≠0)
    (prim : ∀ i ∈ I, IsCoprime (a i) (b i)) :
    OrderResidues.reduce g 2 (AdjoinRoot.mk g ((derivative g)^2*SignedCertificates.total I A a b m))≠0 := by
  letI : Fact (Irreducible (bin g)) := ⟨hir⟩
  let c := Int.castRingHom (ZMod 2)
  let mk := AdjoinRoot.mk (bin g)
  have gd : (bin g).natDegree=g.natDegree := hg.natDegree_map c
  have unitA : mk ((C A).map c)≠0 := by
    rw [map_C]
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (hg.map c) (C_ne_zero.mpr odd)
    rw [natDegree_C,gd]; omega
  have atoms (i : ι) (hi : i∈I) : mk ((SignedCertificates.atom A (a i) (b i)).map c) ≠ 0 := by
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (hg.map c) (primitiveAtom _ _ _ (prim i hi) odd)
    rw [gd]
    have h1 : (SignedCertificates.atom A (a i) (b i)).natDegree ≤ 1 := by
      unfold SignedCertificates.atom
      apply (natDegree_sub_le _ _).trans (max_le _ _)
      · rw [natDegree_C]; decide
      · exact (natDegree_C_mul_le _ X).trans (by simp)
    have mapped := natDegree_map_le (f := c) (p := SignedCertificates.atom A (a i) (b i))
    exact (mapped.trans h1).trans_lt (by omega)
  rw [OrderResidues.reduce_mk]
  simp only [Polynomial.map_mul,Polynomial.map_pow,
    SignedCertificates.total,Polynomial.map_prod,map_prod,map_mul,map_pow]
  exact mul_ne_zero (pow_ne_zero _ (unitDerivative hir))
    (Finset.prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero _ (mul_ne_zero unitA (atoms i hi))))

#print axioms fieldReduction
#print axioms unitTarget
end BinaryFieldTargets
