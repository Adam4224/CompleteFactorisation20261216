module

public import BitGenusCMFull

@[expose] public section

/-! The first four powers of Frobenius form a rational basis. Inverting
their nonzero integral combinations and clearing denominators recovers
an integer multiple of the original point. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open Module Periods Periods.Normalized
open LPPIntegralFrobenius
namespace CM
variable (C : CMChoice R)

def powers (R : Regular p a b) : Basis (Fin 4) ℚ (LPPIntegralClass.CM p a b) :=
  let B := AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero
  let e : Fin B.dim ≃ Fin 4 := finCongr ((AdjoinRoot.powerBasis_dim _).trans
    (LPPWeilRootPairing.natDegree _ _ _))
  (B.basis.reindex e).map (quarticEquiv R.large R.box R.regular).toLinearEquiv

theorem powers_eq (i : Fin 4) : powers R i = rationalRoot p a b ^ i.val := by
  rw [powers,Basis.map_apply,Basis.reindex_apply,PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen,AlgEquiv.toLinearEquiv_apply,map_pow,
    quarticEquivRoot R.large R.box R.regular]
  rfl

def valueZ (R : Regular p a b) (u : Fin 4 → ℤ) : LPPIntegralClass.CM p a b :=
  ∑ i, u i • powers R i

theorem clearZ (R : Regular p a b) (y : LPPIntegralClass.CM p a b) :
    ∃ (c : ℕ) (u : Fin 4 → ℤ), c ≠ 0 ∧ valueZ R u = c • y := by
  let q := (powers R).equivFun y
  let c := ∏ i, (q i).den
  have e (i) : ∃ z : ℤ, (z:ℚ) = (c:ℚ) * q i := by
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    refine ⟨d * (q i).num,?_⟩
    change c = _ at hd
    rw [hd,Nat.cast_mul,mul_comm ((q i).den : ℚ),mul_assoc,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]
  choose u hu using e
  refine ⟨c,u,Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_nz),?_⟩
  have hy : ∑ i, q i • powers R i = y :=
    ((powers R).equivFun_symm_apply q).symm.trans ((powers R).equivFun.symm_apply_apply y)
  calc
    valueZ R u = ∑ i, (c:ℚ) • q i • powers R i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Int.cast_smul_eq_zsmul ℚ,hu,mul_smul]
    _ = _ := by rw [← Finset.smul_sum,hy,Nat.cast_smul_eq_nsmul]

theorem valueZ_inj : Function.Injective (valueZ R) := by
  have e (u) : valueZ R u = (powers R).equivFun.symm (fun i => (u i:ℚ)) := by
    simp only [valueZ,Basis.equivFun_symm_apply,Int.cast_smul_eq_zsmul]
  intro u v h
  rw [e,e] at h
  funext i
  exact Int.cast_injective (α := ℚ) (congrFun ((powers R).equivFun.symm.injective h) i)

theorem inverseZ (R : Regular p a b) {x : LPPIntegralClass.CM p a b} (hx : x ≠ 0) :
    ∃ (c : ℕ) (w : Fin 4 → ℤ), c ≠ 0 ∧ valueZ R w * x = (c : LPPIntegralClass.CM p a b) := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let e := quarticEquiv R.large R.box R.regular
  have ne : e.symm x ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hx
  obtain ⟨c,w,hc,hw⟩ := clearZ R (e ((e.symm x)⁻¹))
  refine ⟨c,w,hc,?_⟩
  have he : e ((e.symm x)⁻¹) * x = 1 := by
    conv_lhs => arg 2; rw [← e.apply_symm_apply x]
    rw [← map_mul,inv_mul_cancel₀ ne,map_one]
  rw [hw,smul_mul_assoc,he,nsmul_eq_mul,mul_one]

def actZ (z : V) : LPPIntegralClass.CM p a b →+ V where
  toFun a := diagonal C a z
  map_zero' := by apply PiLp.ext; intro i; simp [component]
  map_add' x y := by
    apply PiLp.ext
    intro i
    change σ C i (x+y) * z i = σ C i x * z i + σ C i y * z i
    rw [map_add,add_mul]

theorem diagZ (u : Fin 4 → ℤ) (z : V) :
    diagonal C (valueZ R u) z = ∑ i, u i • diagonal C (powers R i) z := by
  change actZ C z (∑ i, u i • powers R i) = _
  rw [map_sum]
  simp only [map_zsmul]
  rfl

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.inverseZ
