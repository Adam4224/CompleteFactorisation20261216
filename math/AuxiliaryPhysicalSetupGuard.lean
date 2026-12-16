module

public import AuxiliaryGaussianSetupGuard
public import AuxiliaryExecutedOriginal
import all FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. The auxiliary derivative guard on the actual centered
polynomial, with an original-law rejection price uniform in the slot. -/
noncomputable section
namespace AuxiliaryPhysicalSetupGuard
open Filter Real Finset Polynomial
open FieldIncidences (Form)
open AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryPrintedFieldSupply
open ActualFieldDegree IntegerInputScales FifthIncoming FifthIncomingPublic
open FiniteGaussianCost
open MainParentChildIncidences (tapeForm)
open PhysicalPublicPolynomial (polynomial)
open PublicAnchorGuards (derivativeSample point line)
open AuxiliaryGaussianSetupGuard
open private decoded from FifthIncomingDebit
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def perturbation (xs : List (Option ℤ)) : ℤ[X] :=
  ∑i∈range xs.length,monomial i (drawCoordinate xs i)

private theorem outside (xs : List (Option ℤ)) {i : ℕ} (large : xs.length≤ i) :
    drawCoordinate xs i=0 := by
  unfold drawCoordinate
  rw [List.getElem?_eq_none large]
  rfl

theorem perturbationCoeff (xs : List (Option ℤ)) (i : ℕ) :
    (perturbation xs).coeff i=drawCoordinate xs i := by
  simp only [perturbation,finsetSum_coeff,coeff_monomial_apply]
  by_cases inside : i<xs.length
  · rw [sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ ne
      exact if_neg ne
    · intro no
      exact (no (mem_range.mpr inside)).elim
  · have zero := outside xs (Nat.le_of_not_lt inside)
    rw [zero]
    apply sum_eq_zero
    intro j hj
    have ne : j≠i := by
      intro same
      exact inside (same ▸ mem_range.mp hj)
    exact if_neg ne

private theorem shift (xs : List (Option ℤ)) (i : ℕ) :
    (perturbation xs * X).coeff i=(if i=0 then 0 else drawCoordinate xs (i-1)) := by
  cases i with
  | zero => simp [coeff_mul_X_zero]
  | succ i =>
    simp only [coeff_mul_X,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,perturbationCoeff]

theorem consPerturbation (s : ℤ) (xs : List (Option ℤ)) :
    perturbation (some s::xs)=perturbation xs*X+C s := by
  ext i
  rw [perturbationCoeff,coeff_add,shift]
  cases i with
  | zero => simp [drawCoordinate]
  | succ i => simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,coeff_C_succ,add_zero]; rfl

theorem polynomialPerturbation {degree Q r : ℕ} (f : Form degree)
    (xs : List (Option ℤ)) (len : xs.length≤degree) :
    polynomial (sampledForm Q r f xs)=polynomial f+2*line r Q*perturbation xs := by
  have distribution :
      2*line (r:ℤ) (Q:ℤ)*perturbation xs=
        C 2*(C (Q:ℤ)*(perturbation xs*X)-C (r:ℤ)*perturbation xs) := by
    unfold line
    change C 2 * (C (Q:ℤ)*X-C (r:ℤ))*perturbation xs=_
    ring
  ext i
  rw [distribution]
  simp only [coeff_add,coeff_C_mul,coeff_sub,shift,perturbationCoeff]
  by_cases small : i≤degree
  · let j : Fin (degree+1) := ⟨i,Nat.lt_succ_of_le small⟩
    change (polynomial (sampledForm Q r f xs)).coeff j.val=(polynomial f).coeff j.val+_
    rw [PhysicalPublicPolynomial.coeff,PhysicalPublicPolynomial.coeff]
    rfl
  · have l : degree< i := Nat.lt_of_not_ge small
    rw [PhysicalPublicPolynomial.coeffAbove _ l,PhysicalPublicPolynomial.coeffAbove _ l]
    have out1 := outside xs (len.trans (show degree≤ i-1 by omega))
    have out2 := outside xs (len.trans l.le)
    simp only [out1,out2,mul_zero,sub_zero,add_zero,ite_self]

theorem sameDerivative {N n Q r : ℕ} (f : Form (n+2)) (s : ℤ) (tail : List (Option ℤ))
    (len : (some s::tail).length=n+2) (complete : none∉(some s::tail : List (Option ℤ))) :
    aeval (point N r Q) (derivative (polynomial (tapeForm Q r f (some s::tail))))=
      derivativeSample N (polynomial f) (perturbation tail*X) r Q s := by
  have full := (decoded len).mp complete
  have field : tapeForm Q r f (some s::tail)=sampledForm Q r f (some s::tail) := by
    unfold tapeForm
    rw [←full]
  rw [field,polynomialPerturbation f _ len.le,consPerturbation]
  rfl

def discarded (N : ℕ) [NeZero N] {n : ℕ} (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  none∈xs ∨ GuardedPublicDependency.guardUnit
    (aeval (point N r Q) (derivative (polynomial (tapeForm Q r f xs))))=.error .zero

theorem fullGcd_iff {N : ℕ} [NeZero N] (z : ZMod N) : z.val.gcd N=N ↔ z=0 := by
  constructor
  · intro gcd
    apply (ZMod.val_eq_zero z).mp
    by_contra nonzero
    have divides : N∣z.val := Nat.gcd_eq_right_iff_dvd.mp gcd
    exact (Nat.not_le_of_lt (ZMod.val_lt z)) (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides)
  · intro zero
    simp [zero]

theorem discardedIffGcd (N : ℕ) [NeZero N] [Nontrivial (ZMod N)] {n : ℕ}
    (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ)) :
    discarded N Q r f xs ↔ none∈xs ∨
      (aeval (point N r Q) (derivative (polynomial (tapeForm Q r f xs)))).val.gcd N=N := by
  rw [discarded,GuardedPublicDependency.guardUnit_zero_iff,fullGcd_iff]

private theorem headIn (N : ℕ) (s : ℤ) (tail : List (Option ℤ))
    (supported : AuxiliaryExecutedHeight.Supported N (some s::tail)) : s∈points (noise N) N.size := by
  have h : s.natAbs≤radius (noise N) N.size := supported 0
  have hs : (s.natAbs:ℤ)≤radius (noise N) N.size := by exact_mod_cast h
  apply mem_Icc.mpr
  by_cases sg : 0≤s
  · rw [Int.natAbs_of_nonneg sg] at hs
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : s≤0)] at hs
    omega

private theorem widthOfRadius {σ j N : ℕ} (small : 2*radius σ j<N) :
    ∀x∈points σ j,∀y∈points σ j,(x-y).natAbs<N := by
  intro x hx y hy
  obtain ⟨xl,xu⟩ := mem_Icc.mp hx
  obtain ⟨yl,yu⟩ := mem_Icc.mp hy
  exact_mod_cast (show ((x-y).natAbs:ℤ)<N from by
    by_cases sg : 0≤x-y
    · rw [Int.natAbs_of_nonneg sg]
      omega
    · rw [Int.ofNat_natAbs_of_nonpos (by omega : x-y≤0)]
      omega)

theorem finite {N n Q r : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (f : Form (n+2)) (large : 64≤N.size) (degreeSize : n+2≤N.size)
    (width : 2*radius (noise N) N.size<N)
    (qUnit : IsUnit (Q:ZMod N)) (twoUnit : IsUnit (2:ZMod N)) :
    DyadicCoefficientDraw.tape (noise N) N.size (n+2)
      (fun xs=>if discarded N Q r f xs then (1:ℝ) else 0)≤
      3/(noise N:ℝ)+2*exp (-(N.size:ℝ)^10) := by
  let A := hit (noise N) N.size N (polynomial f) (fun tail=>perturbation tail*X) r Q
  let B := fun xs : List (Option ℤ)=> if none∈xs ∨ A xs then (1:ℝ) else 0
  have qi : IsUnit ((Q:ℤ):ZMod N) := by exact_mod_cast qUnit
  have eq (xs : List (Option ℤ)) (len : xs.length=n+2)
      (support : AuxiliaryExecutedHeight.Supported N xs) :
      (if discarded N Q r f xs then (1:ℝ) else 0)=B xs := by
    by_cases lost : none∈xs
    · simp only [discarded,B,lost,true_or,if_true]
    · cases xs with
      | nil => simp at len
      | cons z tail =>
        cases z with
        | none => exact (lost (List.mem_cons_self ..)).elim
        | some s =>
          simp only [discarded,B,hit,A,lost,false_or]
          apply ite_cond_congr
          apply propext
          rw [GuardedPublicDependency.guardUnit_zero_iff,sameDerivative f s tail len lost]
          simp only [headIn N s tail support,true_and]
  rw [AuxiliaryPhysicalTapeSupport.original N (n+2) _ B eq]
  exact AuxiliaryGaussianSetupGuard.original (Nat.pow_pos (by decide)) large (n+1)
    (by omega) (polynomial f) (fun tail=>perturbation tail*X) r Q (widthOfRadius width) qi twoUnit

theorem radiusFullRoom : ∀ᶠ N : ℕ in atTop,2*radius (noise N) N.size+1<N := by
  filter_upwards [AuxiliaryExecutedHeight.radiusLe,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 2] with N size hm
  let M := height d N
  have hm0 : 0<M := (by decide : 0<2).trans_le hm
  have deg : 3≤degree d N := (rounding _).2.1
  have hd := (Nat.pow_le_pow_right hm0 deg).trans (AuxiliaryExecutedHeight.heightPow N)
  calc
    _ ≤ 2*M+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ size) 1
    _ < 4*M := by omega
    _ ≤ M^2*M := Nat.mul_le_mul_right M (Nat.pow_le_pow_left hm 2)
    _ ≤ N := by simpa only [←pow_succ] using hd

theorem radiusRoom : ∀ᶠ N : ℕ in atTop,2*radius (noise N) N.size<N :=
  radiusFullRoom.mono (fun _ h=>(Nat.le_succ _).trans_lt h)

theorem eventualPrice (K : ℝ) (positive : 0<K) :
    ∀ᶠ N : ℕ in atTop,3/(noise N:ℝ)+2*exp (-(N.size:ℝ)^10)≤exp (-(K*H N)) := by
  let S := K+1
  have s0 : 0<S := by dsimp only [S]; linarith only [positive]
  filter_upwards [AuxiliaryPhysicalPair.noiseDominates 1 S (by norm_num) s0,
    AuxiliaryActualRootLaw.wide S s0,InputDegreeScale.sizeTop.eventually_ge_atTop 1,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 5)] with N noiseBound sqrtBound bits Hge
  let j := (N.size:ℝ)
  let σ := (noise N:ℝ)
  have j1 : 1≤j := by dsimp only [j]; exact_mod_cast bits
  have j0 : 0≤j := zero_le_one.trans j1
  have sq : j≤j^2 := le_self_pow₀ j1 (by decide)
  have pow : sqrt j≤j^10 := ((sqrt_le_left j0).mpr sq).trans (le_self_pow₀ j1 (by decide))
  have t : exp (-j^10)≤exp (-(S*H N)) := exp_le_exp.mpr (neg_le_neg (sqrtBound.trans pow))
  have sig0 : 0<σ := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have expSig : exp (S*H N)≤σ := (exp_le_exp.mpr noiseBound.1).trans_eq (exp_log sig0)
  have inv : 1/σ≤exp (-(S*H N)) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (exp_pos _) expSig
  have five : (5:ℝ)≤exp (H N) := (exp_log (by norm_num : (0:ℝ)<5)).symm.le.trans
    (exp_le_exp.mpr Hge)
  calc
    _ = 3*(1/σ)+2*exp (-j^10) := by dsimp only [σ,j]; ring
    _ ≤ 3*exp (-(S*H N))+2*exp (-(S*H N)) :=
      add_le_add (mul_le_mul_of_nonneg_left inv (by norm_num)) (mul_le_mul_of_nonneg_left t (by norm_num))
    _ = 5*exp (-(S*H N)) := by ring
    _ ≤ exp (H N)*exp (-(S*H N)) := mul_le_mul_of_nonneg_right five (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; dsimp only [S]; ring

theorem actual (K : ℝ) (positive : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] [Nontrivial (ZMod N)],∀n, n+2=degree d N →
    ∀Q r : ℕ,∀f : Form (n+2),IsUnit (Q:ZMod N) → IsUnit (2:ZMod N) →
    DyadicCoefficientDraw.tape (noise N) N.size (n+2)
      (fun xs=>if discarded N Q r f xs then (1:ℝ) else 0)≤exp (-(K*H N)) := by
  filter_upwards [radiusRoom,AuxiliaryFiniteTransfer.guards profile.1,eventualPrice K positive]
    with N wr guards cap
  intro ne nz n deg Q r f qu two
  have g := guards 1 (by decide) (Nat.pow_pos (by decide))
  have size : n+2≤N.size := deg.symm ▸ g.2.1
  exact (finite f g.1 size wr qu two).trans cap

end AuxiliaryPhysicalSetupGuard
#print axioms AuxiliaryPhysicalSetupGuard.polynomialPerturbation
#print axioms AuxiliaryPhysicalSetupGuard.sameDerivative
#print axioms AuxiliaryPhysicalSetupGuard.finite

#print axioms AuxiliaryPhysicalSetupGuard.actual

#print axioms AuxiliaryPhysicalSetupGuard.discardedIffGcd
