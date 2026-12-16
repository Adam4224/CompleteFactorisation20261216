module

public import LateAuxiliaryExecutedSchedule
public import AuxiliaryExecutedHeight
public import PhysicalAuxiliaryBaseCenter

@[expose] public section

/-! Astra 6.2. On a retained late auxiliary word every actual gate
argument is bounded by the same N cubed as the uniform recognizer. -/
noncomputable section
namespace LateAuxiliaryExecutionArithmetic
open Filter Finset Real FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales LateAuxiliarySchedule
open AuxiliaryExecutedFrame (Mode)
open AuxiliaryFixedCenter (scales)
open FiniteGaussianCost (radius)
open MainParentChildIncidences (tapeForm)
open FifthChildRationalPopulation (rawBox)
open FieldIncidences (Point)
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6200000

theorem auxDegree {j : ℕ} (late : 12≤j) : 0<du j ∧ du j<2 := by
  obtain ⟨lo,hi⟩:=baseRange late
  unfold du
  constructor <;> linarith only [lo,hi]

theorem heightPow (j N : ℕ) : (fieldHeight j N)^(fieldDegree j N)≤N := by
  have d3 : 3≤fieldDegree j N := (rounding _).2.1
  have d0 : (fieldDegree j N:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have bound := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/(fieldDegree j N:ℝ)))
  change ((fieldHeight j N):ℝ)≤(N:ℝ)^(1/(fieldDegree j N:ℝ)) at bound
  have hi := pow_le_pow_left₀ (Nat.cast_nonneg (fieldHeight j N) : (0:ℝ)≤fieldHeight j N) bound (fieldDegree j N)
  rw [←Real.rpow_natCast ((N:ℝ)^_),←Real.rpow_mul (Nat.cast_nonneg N),one_div_mul_cancel d0,rpow_one] at hi
  exact_mod_cast hi

theorem heightLe (j : ℕ) {N : ℕ} (pos : 0<N) : fieldHeight j N≤N := by
  have d3 : 3≤fieldDegree j N := (rounding _).2.1
  have dp : (0:ℝ)<fieldDegree j N := Nat.cast_pos.mpr (by omega)
  have e : (1:ℝ)/(fieldDegree j N:ℝ)≤1 :=
    (div_le_one dp).mpr (Nat.one_le_cast.mpr (by omega))
  have n : (1:ℝ)≤N := Nat.one_le_cast.mpr pos
  have hi := Real.rpow_le_rpow_of_exponent_le n e
  rw [rpow_one] at hi
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hi

private theorem radiusScale :
    Tendsto (fun N=>log (radius (noise N) N.size:ℝ)/FifthOwnRationalPopulation.workScale N) atTop (𝓝 0) := by
  have s := noiseCost.add (logBitCost.const_mul 10)
  rw [mul_zero,add_zero] at s
  apply s.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N p
  have jpos : (N.size:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.size_pos.mpr p).ne'
  have npos : (noise N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  simp only [radius,Nat.cast_mul,Nat.cast_pow,log_mul npos (pow_ne_zero _ jpos),log_pow]
  ring

theorem radiusLe {j : ℕ} (late : 12≤j) : ∀ᶠ N : ℕ in atTop,radius (noise N) N.size≤fieldHeight j N := by
  have dp := (auxDegree late).1
  have h := radiusScale.eventually_lt (heightScale (du j) dp) (one_div_pos.mpr dp)
  filter_upwards [h,FifthOwnRationalPopulation.workTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop (du j) (auxDegree late).1).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with N lim wp mp np
  have rpos : (0:ℝ)<radius (noise N) N.size :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.size_pos.mpr np)))
  exact Nat.cast_le.mp ((log_lt_log_iff rpos (Nat.cast_pos.mpr mp)).mp ((div_lt_div_iff_of_pos_right wp).mp lim)).le

theorem coefficients {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ},n+2=fieldDegree j N → ∀
    {b : Polynomial (ZMod 2)} (base : BaseFamily N n (fieldHeight j N) b),
    ∀ Q∈fieldPrimes (fieldHeight j N),∀ r∈offsets (fieldHeight j N),∀xs : List (Option ℤ),
    AuxiliaryExecutedHeight.Supported N xs → ∀i,(sampledForm Q r (base.form Q r) xs i).natAbs≤N := by
  filter_upwards [radiusLe late,PhysicalAuxiliaryBaseCenter.sampled (du j) (auxDegree late).1 (auxDegree late).2,
    PhysicalAuxiliaryBaseCenter.scales (du j) (auxDegree late).1 (auxDegree late).2,
    (AuxiliaryFieldGeometry.heightTop (du j) (auxDegree late).1).eventually_ge_atTop 7] with N rho head large m7
  intro n deg b base Q hQ r hr xs supported i
  let M:=fieldHeight j N
  let k:=fieldDegree j N
  let R:=radius (noise N) N.size
  obtain ⟨pr,_,upper⟩ := fieldPrimeData hQ
  have rq := (offsetLt hQ hr).le
  obtain ⟨anchor,center,eb,_,_⟩ := base.valid Q hQ r hr
  have ic := FifthBaseCenter.parityHeight (base.c Q r) (base.e Q r) (n+2) N r Q M pr.pos rq upper
    (deg ▸ (head Q hQ)) anchor center eb i.val (Nat.le_of_lt_succ i.isLt)
  have ib : ((base.form Q r) i).natAbs≤(k+3)*M := by
    change |(((base.form Q r) i : ℤ):ℝ)|≤_ at ic
    dsimp only [k]
    rw [←deg]
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at ic
    exact_mod_cast ic
  let x := if i.val=0 then 0 else drawCoordinate xs (i.val-1)
  have ux : x.natAbs≤R := by dsimp only [x];split <;> first | exact Nat.zero_le _ | exact supported _
  have uy := supported i.val
  have addend : ((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val).natAbs≤2*(M*R) := by
    calc
      _ ≤ ((Q:ℤ)*x).natAbs+((r:ℤ)*drawCoordinate xs i.val).natAbs := Int.natAbs_sub_le _ _
      _ ≤ M*R + M*R := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul upper ux) (Nat.mul_le_mul (rq.trans upper) uy)
      _ = _ := by ring
  have first := Int.natAbs_add_le ((base.form Q r) i) (2*((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val))
  rw [Int.natAbs_mul] at first
  have bound : (sampledForm Q r (base.form Q r) xs i).natAbs≤(k+3)*M+4*(M*R) := by
    apply first.trans
    exact Nat.add_le_add ib (by change 2*_≤4*(M*R);omega)
  have dk : k+1≤M := (Nat.lt_two_pow_self (n := k)).trans_le large.1
  have c : k+3≤3*M := by omega
  change R≤M at rho
  change 7≤M at m7
  have cub : (k+3)*M+4*(M*R)≤M^3 := by
    have a := Nat.add_le_add (Nat.mul_le_mul_right M c)
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left M rho))
    have b := Nat.mul_le_mul_right (M^2) m7
    nlinarith only [a,b]
  have d3 : 3≤k := (rounding _).2.1
  exact bound.trans (cub.trans ((Nat.pow_le_pow_right (by omega) d3).trans (heightPow j N)))

theorem arguments {j N n : ℕ} (R : Row) (m : Mode) (F : FieldIncidences.Form n)
    (Q r : ℕ) (v : Point) (pos : 0<N) (degreeEq : n=fieldDegree j N)
    (widthBound : widthAt j R N≤fieldHeight j N) (hr : r∈offsets (fieldHeight j N))
    (coeff : ∀i,(F i).natAbs≤N)
    (degreeHeight : 2^fieldDegree j N≤fieldHeight j N)
    (hv : v∈m.domain (fieldHeight j N) (widthAt j R N) Q r) :
    AuxiliaryExecutedArguments.rational m.tag Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic m.parent F v≤N^3 := by
  have range {l : ℕ} {s : ZMod l}
      (hv : v∈rawBox l (fieldHeight j N) (widthAt j R N) Q r s) :
      v.1≤fieldHeight j N ∧ v.2≤fieldHeight j N := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hv).1
    exact ⟨(mem_range.mp a).le.trans widthBound,
      ((mem_Ioc.mp b).2.trans (by omega : 3*widthAt j R N/4≤widthAt j R N)).trans widthBound⟩
  have both : v.1≤fieldHeight j N ∧ v.2≤fieldHeight j N := by cases m <;> exact range hv
  have M := heightLe j pos
  have dd : n+1≤N := by
    rw [degreeEq]
    exact ((Nat.lt_two_pow_self (n := fieldDegree j N)).trans_le degreeHeight).trans_le M
  have nn := MainInternalChildLoop.normHeight F v dd
    (by rw [degreeEq];exact heightPow j N) both.1 both.2 coeff
  have rM : r≤fieldHeight j N := by have a := (mem_Ioc.mp hr).2;omega
  have rB : AuxiliaryExecutedArguments.height Q r v≤N^3 := by
    unfold AuxiliaryExecutedArguments.height
    refine (Nat.sub_le _ _).trans ((Nat.mul_le_mul (rM.trans M) (both.2.trans M)).trans ?_)
    rw [pow_succ,pow_two]
    exact Nat.le_mul_of_pos_right _ pos
  constructor
  · unfold AuxiliaryExecutedArguments.rational
    split
    · exact (Nat.div_le_self _ _).trans rB
    · exact Nat.zero_le _
  · unfold AuxiliaryExecutedArguments.algebraic
    split
    · exact (Nat.div_le_self _ _).trans nn
    · exact Nat.zero_le _

end LateAuxiliaryExecutionArithmetic
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutionArithmetic.coefficients
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutionArithmetic.arguments
