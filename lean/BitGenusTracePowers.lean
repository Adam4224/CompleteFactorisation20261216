module

public import BitGenusTraceDynamics
public import BitGenusPeriodic

@[expose] public section

/-! Factorization of the characteristic polynomial on a tower of
quadratic extensions, with the Hasse bounds on both real parameters. -/
noncomputable section
namespace BitGenusTraceDynamics
open LPPActualPicard LPPNativeDeligne LPPWeilBox BitGenusPeriodic Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {p : ℕ} {a b : ℤ} {q r s : ℝ} {n : ℕ}

-- The real-root bounds follow the proof of LPPWeilOrderChoice.complexRootNorm.
theorem roots (large : 8100 ≤ p) (h : InBox p a b) :
    ∃ r s : ℝ, Bounds p r s ∧ r+s = a ∧ r*s = b := by
  let P : ℝ := p
  let A : ℝ := a
  let B : ℝ := b
  let d := Real.sqrt (A^2-4*B)
  have pBig : (8100 : ℝ) ≤ P := by
    change (8100:ℝ)≤(p:ℝ)
    exact_mod_cast large
  have p0 : 0 ≤ P := by linarith only [pBig]
  have s0 := Real.sqrt_nonneg P
  have s := Real.sq_sqrt p0
  obtain ⟨aBd,bLo,bHi⟩ := boxReal h
  change |A| ≤ (14/27 : ℝ)*Real.sqrt P at aBd
  change -(7/3 : ℝ)*P-1 ≤ B at bLo
  change B < -P/3+1 at bHi
  have Bneg : B < 0 := by linarith only [bHi,pBig]
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have d2 : d^2=A^2-4*B := Real.sq_sqrt (by nlinarith only [Bneg,sq_nonneg A])
  have sBd := mul_le_mul_of_nonneg_right aBd s0
  have angle : 2 * |A| * Real.sqrt P-4*P ≤ B := by nlinarith only [sBd,s,bLo,pBig]
  have room : 0 ≤ 4*Real.sqrt P - |A| := by linarith only [aBd,s0]
  have dBd : d ≤ 4*Real.sqrt P - |A| := (Real.sqrt_le_left room).mpr (by
    have abs2 : |A|^2=A^2 := sq_abs A
    nlinarith only [angle,abs2,s])
  let r₁ := (A-d)/2
  let r₂ := (A+d)/2
  have rOne : |r₁|≤2*Real.sqrt P := by
    have left := (abs_le.mp (le_rfl : |A|≤|A|)).1
    have right := le_abs_self A
    apply abs_le.mpr
    constructor <;> (dsimp only [r₁]; linarith only [left,right,d0,dBd,abs_nonneg A])
  have rTwo : |r₂|≤2*Real.sqrt P := by
    have left := (abs_le.mp (le_rfl : |A|≤|A|)).1
    have right := le_abs_self A
    apply abs_le.mpr
    constructor <;> (dsimp only [r₂]; linarith only [left,right,d0,dBd,abs_nonneg A])
  have square (r : ℝ) (bound : |r|≤2*Real.sqrt P) : r^2≤4*P := by
    have h := mul_le_mul bound bound (abs_nonneg r)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) s0)
    nlinarith only [h,s,sq_abs r]
  have sum : r₁+r₂=A := by dsimp only [r₁,r₂]; ring
  have product : r₁*r₂=B := by dsimp only [r₁,r₂]; nlinarith only [d2]
  exact ⟨r₁,r₂,⟨pBig,square _ rOne,square _ rTwo⟩,sum,product⟩

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def Factors (M : Mat) (q r s : ℝ) := ∀ z : ℂ,
  M.charpoly.eval z = (z^2 - r*z + q)*(z^2 - s*z + q)

theorem Factors.square {M : Mat} (h : Factors M q r s) :
    Factors (M*M) (q^2) (next q r) (next q s) := by
  intro z
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  let U := Matrix.scalar (Fin 4) w
  have hc : Commute U M := Matrix.scalar_commute w (fun t => mul_comm w t) M
  have fact : (M*M).charpoly.eval (w^2) = M.charpoly.eval w * M.charpoly.eval (-w) := by
    rw [Matrix.eval_charpoly,Matrix.eval_charpoly,Matrix.eval_charpoly,map_neg,map_pow]
    have hn : (-U-M).det = (U+M).det := by
      rw [show -U-M = -(U+M) by abel,Matrix.det_neg,Fintype.card_fin]
      norm_num
    change (U^2-M*M).det = (U-M).det * (-U-M).det
    rw [hn,← Matrix.det_mul,sub_mul,mul_add,mul_add,hc.eq,sq]
    congr 1
    abel
  rw [fact,h,h]
  simp only [next,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

variable (R : Regular p a b) (I : Pairs p a b)

def complexMatrix (n : ℕ) : Mat := (Int.castRingHom ℂ).mapMatrix (integerMatrix R I ^ n)
def Stage (n : ℕ) (q r s : ℝ) := 0 < n ∧ Bounds q r s ∧ Factors (complexMatrix R I n) q r s

theorem start (h : Bounds p r s) (sum : r+s = a) (prod : r*s = b) : Stage R I 1 p r s := by
  refine ⟨by decide,h,fun z => ?_⟩
  have cs : (r:ℂ)+(s:ℂ)=(a:ℂ) := by exact_mod_cast sum
  have cp : (r:ℂ)*(s:ℂ)=(b:ℂ) := by exact_mod_cast prod
  rw [complexMatrix,pow_one,RingHom.mapMatrix_apply,Matrix.charpoly_map,integral_charpoly,
    Polynomial.eval_map]
  simp only [weilPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X,
    Int.coe_castRingHom,Int.cast_natCast,Complex.ofReal_natCast]
  rw [← cs,← cp]
  ring

theorem step (h : Stage R I n q r s) : Stage R I (n+n) (q^2) (next q r) (next q s) := by
  refine ⟨by have := h.1; omega,h.2.1.double,?_⟩
  rw [complexMatrix,pow_add,map_mul]
  exact h.2.2.square

theorem group_order [Fact p.Prime] (ord : ¬(p:ℤ)∣b) (h : Stage R I n q r s) :
    (Nat.card {y : A I // (F I)^[n] y = y} : ℝ) = order q r s := by
  have ev := h.2.2 1
  rw [Matrix.eval_charpoly,map_one,complexMatrix,← map_one (Int.castRingHom ℂ).mapMatrix,
    ← map_sub,← RingHom.map_det] at ev
  have e : (((1 - integerMatrix R I ^ n).det : ℤ) : ℝ) = order q r s := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_intCast,order,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,
      Complex.ofReal_one]
    simp only [Int.coe_castRingHom,one_pow,mul_one] at ev
    rw [ev]
    ring
  have l := h.2.1.large
  have pos : 0 < order q r s := by nlinarith [h.2.1.size.1]
  rw [card_fixed I R ord n h.1,← LinearMap.det_toMatrix (latticeBasis R I),map_sub,
    LinearMap.toMatrix_one,← LinearMap.toMatrix_pow]
  change (((integerMatrix R I ^ n - 1).det.natAbs : ℕ) : ℝ) = _
  rw [← neg_sub,Matrix.det_neg,Fintype.card_fin]
  norm_num
  simp [abs_of_pos pos,e]

end BitGenusTraceDynamics
set_option linter.hashCommand false in
#print axioms BitGenusTraceDynamics.group_order
