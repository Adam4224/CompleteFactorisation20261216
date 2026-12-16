module

public import AuxiliaryExecutedFrameGate
public import AuxiliaryFixedCenter
public import MainInternalChildWork

@[expose] public section

/-! Astra 6.2. Every raw auxiliary arithmetic argument is within the
actual bounded all-input dispatcher domain on a completed field tape. -/
noncomputable section
namespace AuxiliaryExecutedHeight
open Filter Finset Real FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedProfile AuxiliaryPrintedScales
open AuxiliaryExecutedFrame
open FiniteGaussianCost (radius)
open MainParentChildIncidences (tapeForm)
open FifthChildRationalPopulation (rawBox)
open FieldIncidences (Point)
open scoped Classical Topology
set_option maxRecDepth 15500
set_option maxHeartbeats 4800000

def Supported (N : ℕ) (xs : List (Option ℤ)) :=
  ∀i : ℕ,(drawCoordinate xs i).natAbs≤radius (noise N) N.size

theorem heightPow (N : ℕ) : (height d N)^(degree d N)≤N := by
  have d3 : 3≤degree d N := (rounding _).2.1
  have d0 : (degree d N:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have bound := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/(degree d N:ℝ)))
  change ((height d N):ℝ)≤(N:ℝ)^(1/(degree d N:ℝ)) at bound
  have hi := pow_le_pow_left₀ (Nat.cast_nonneg (height d N) : (0:ℝ)≤height d N) bound (degree d N)
  rw [←Real.rpow_natCast ((N:ℝ)^_),←Real.rpow_mul (Nat.cast_nonneg N),one_div_mul_cancel d0,rpow_one] at hi
  exact_mod_cast hi

theorem heightLe {N : ℕ} (pos : 0<N) : height d N≤N := by
  have d3 : 3≤degree d N := (rounding _).2.1
  have dp : (0:ℝ)<degree d N := Nat.cast_pos.mpr (by omega)
  have e : (1:ℝ)/(degree d N:ℝ)≤1 :=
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

theorem radiusLe : ∀ᶠ N : ℕ in atTop,radius (noise N) N.size≤height d N := by
  have h := radiusScale.eventually_lt (heightScale d constants.1) (one_div_pos.mpr constants.1)
  filter_upwards [h,FifthOwnRationalPopulation.workTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with N lim wp mp np
  have rpos : (0:ℝ)<radius (noise N) N.size :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.size_pos.mpr np)))
  exact Nat.cast_le.mp ((log_lt_log_iff rpos (Nat.cast_pos.mpr mp)).mp ((div_lt_div_iff_of_pos_right wp).mp lim)).le

theorem coefficients :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ},n+2=degree d N → ∀
    {b : Polynomial (ZMod 2)} (base : BaseFamily N n (height d N) b),
    ∀ Q∈fieldPrimes (height d N),∀ r∈offsets (height d N),∀xs : List (Option ℤ),
    Supported N xs → ∀i,(sampledForm Q r (base.form Q r) xs i).natAbs≤N := by
  filter_upwards [radiusLe,AuxiliaryFixedCenter.sampled,AuxiliaryFixedCenter.scales,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 7] with N rho head large m7
  intro n deg b base Q hQ r hr xs supported i
  let M:=height d N
  let k:=degree d N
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
    rw [←Int.cast_abs,←Nat.cast_natAbs] at ic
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
  have cub : (k+3)*M+4*(M*R)≤M^3 := by
    have a := Nat.add_le_add (Nat.mul_le_mul_right M c)
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left M rho))
    have b := Nat.mul_le_mul_right (M^2) m7
    nlinarith only [a,b]
  have d3 : 3≤k := (rounding _).2.1
  exact bound.trans (cub.trans ((Nat.pow_le_pow_right (by omega) d3).trans (heightPow N)))

private theorem rowGap {R : Row} (hr : R∈table) : value R.child<value R.width := by
  have finite : table.all (fun r=>decide (r.child<r.width))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp finite R hr)
  have g : (0:ℝ)<OneNorm.Auxiliary.scale := by norm_num [OneNorm.Auxiliary.scale]
  unfold value units
  push_cast
  exact (div_lt_div_iff_of_pos_right g).mpr (Nat.cast_lt.mpr h)

theorem childUnderWidth {R : Row} (hr : R∈table) :
    ∀ᶠ N : ℕ in atTop,childCap R N≤width R N/2 := by
  let T := value R.child
  let E := value R.width
  have Y := alphabetScale (childD R) T (posDegree R).1 (realRow hr).2.1
  have V := alphabetScale d E constants.1 (realRow hr).1
  have err := FifthOwnRationalPopulation.timeTop.inv_tendsto_atTop.const_mul (log 2)
  have Y' := Y.add err
  rw [mul_zero,add_zero] at Y'
  filter_upwards [Y'.eventually_lt V (rowGap hr),FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N h H
  have yp : (0:ℝ)<childCap R N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vp : (0:ℝ)<width R N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h' : log (2*(childCap R N:ℝ))/IntegerInputScales.H N<log (width R N:ℝ)/IntegerInputScales.H N := by
    rw [log_mul (by norm_num) yp.ne',add_div,div_eq_mul_inv (log 2)]
    simpa only [add_comm] using! h
  have b := (log_lt_log_iff (mul_pos (by norm_num : (0:ℝ)<2) yp) vp).mp ((div_lt_div_iff_of_pos_right H).mp h')
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    (by exact_mod_cast (by simpa only [mul_comm] using b.le : (childCap R N:ℝ)*2≤width R N))

theorem geometry : ∀ᶠ N : ℕ in atTop,
    alphabet mainD 1024 N≤3*height d N/4 ∧ ∀R∈table,
      childCap R N≤width R N/2 ∧ width R N≤3*height d N/4 := by
  have each (R : Row) (hr : R∈table) : ∀ᶠ N : ℕ in atTop,
      childCap R N≤width R N/2 ∧ width R N≤3*height d N/4 := by
    filter_upwards [childUnderWidth hr,AuxiliaryActualBudget.space d (value R.width) constants.1 (realRow hr).1]
      with N child hw
    exact ⟨child,hw.2⟩
  filter_upwards [AuxiliaryActualBudget.space mainD 1024 constants.2.2.1 (by norm_num),
    AuxiliaryObservedTape.allRows each] with N source all
  exact ⟨source.2,all⟩

theorem arguments {N n : ℕ} (R : Row) (m : Mode) (F : FieldIncidences.Form n)
    (Q r : ℕ) (v : Point) (pos : 0<N) (degreeEq : n=degree d N)
    (widthBound : width R N≤height d N) (hr : r∈offsets (height d N))
    (coeff : ∀i,(F i).natAbs≤N)
    (degreeHeight : 2^degree d N≤height d N)
    (hv : v∈m.domain (height d N) (width R N) Q r) :
    AuxiliaryExecutedArguments.rational m.tag Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic m.parent F v≤N^3 := by
  have range {l : ℕ} {s : ZMod l}
      (hv : v∈rawBox l (height d N) (width R N) Q r s) :
      v.1≤height d N ∧ v.2≤height d N := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hv).1
    exact ⟨(mem_range.mp a).le.trans widthBound,
      ((mem_Ioc.mp b).2.trans (by omega : 3*width R N/4≤width R N)).trans widthBound⟩
  have both : v.1≤height d N ∧ v.2≤height d N := by cases m <;> exact range hv
  have M := heightLe pos
  have dd : n+1≤N := by
    rw [degreeEq]
    exact ((Nat.lt_two_pow_self (n := degree d N)).trans_le degreeHeight).trans_le M
  have nn := MainInternalChildLoop.normHeight F v dd
    (by rw [degreeEq];exact heightPow N) both.1 both.2 coeff
  have rM : r≤height d N := by have a := (mem_Ioc.mp hr).2;omega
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

end AuxiliaryExecutedHeight
#print axioms AuxiliaryExecutedHeight.coefficients
#print axioms AuxiliaryExecutedHeight.geometry
#print axioms AuxiliaryExecutedHeight.arguments
