module

public import LateAuxiliarySource

@[expose] public section

/-! Astra 6.2. Strict inequalities for the exact rounded recurrence. -/
noncomputable section
namespace LateAuxiliaryMargins
open Real LateAuxiliarySchedule

set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

theorem epsilonPos (j : ℕ) : 0 < epsilon j :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))

theorem epsilonSmall {j : ℕ} (late : 12 ≤ j) : epsilon j ≤ 1/4096 := by
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4096)
  exact_mod_cast (show 4096≤2^j from (by decide : 4096≤2^12).trans
    (Nat.pow_le_pow_right (by decide) late))

theorem denominatorMul (j : ℕ) : (denominator j:ℝ) * epsilon j ^ 3 = 2 := by
  have p : (0:ℝ)<((2^j:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have e : (denominator j:ℝ) = 2*((2^j:ℕ):ℝ)^3 := by
    simp only [denominator, Nat.cast_pow, Nat.cast_ofNat]
    rw [←pow_mul,pow_add,Nat.mul_comm 3 j,pow_one,mul_comm]
  rw [e,epsilon,div_pow,one_pow,mul_assoc,mul_one_div_cancel (pow_pos p 3).ne',mul_one]

theorem gap (j : ℕ) : 0 ≤ root-base j ∧ root-base j ≤ (epsilon j)^3/2 := by
  have Dp : 0<(denominator j:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have root0 : 0≤root := rpow_nonneg (by norm_num) _
  have f := Nat.floor_le (mul_nonneg Dp.le root0)
  change (baseDigit j:ℝ)≤(denominator j:ℝ)*root at f
  have f' := Nat.lt_floor_add_one ((denominator j:ℝ)*root)
  change (denominator j:ℝ)*root<(baseDigit j:ℝ)+1 at f'
  have ba : base j≤root := (div_le_iff₀ Dp).mpr (by simpa only [mul_comm] using f)
  have h : (root-base j)*(denominator j:ℝ) ≤ 1 := by
    have eq : base j*(denominator j:ℝ) = baseDigit j :=
      div_mul_cancel₀ _ Dp.ne'
    rw [sub_mul,eq]
    linarith only [f']
  have h' : ((epsilon j)^3/2)*(denominator j:ℝ)=1 := by
    calc
      ((epsilon j)^3/2)*(denominator j:ℝ) = (denominator j:ℝ)*epsilon j^3/2 := by ring
      _ = 1 := by rw [denominatorMul]; norm_num
  exact ⟨sub_nonneg.mpr ba,(mul_le_mul_iff_left₀ Dp).mp (h.trans_eq h'.symm)⟩

theorem rootLeOne : root≤1 := by
  by_contra! z
  have p := pow_lt_pow_left₀ z (by norm_num : (0:ℝ)≤1) (by decide : (3:ℕ)≠0)
  rw [cubeRoot] at p
  norm_num at p

def defect (j : ℕ) : ℝ := rationalLoss j - base j/4

theorem lossDefect {j : ℕ} (late : 12≤j) :
    0≤defect j ∧ defect j≤epsilon j^3 := by
  let A := base j
  let e := epsilon j
  obtain ⟨Al,Au⟩ := baseRange late
  have Ap : 0<A := (by norm_num : (0:ℝ)<95/100).trans_le Al
  have rp : 0≤root := rpow_nonneg (by norm_num) _
  have tEq : defect j = (8-9*A^3)/(36*A^2) := by
    unfold defect rationalLoss du
    change 1/(3*(3*A/2)*A)-A/4=(8-9*A^3)/(36*A^2)
    field_simp [Ap.ne']
    ring
  obtain ⟨g0,g1⟩ := gap j
  have f0 : 0≤root^2+root*A+A^2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg rp Ap.le)) (sq_nonneg _)
  have f1 : root^2+root*A+A^2≤3 := by
    have a := pow_le_pow_left₀ rp rootLeOne 2
    have b := mul_le_mul rootLeOne Au Ap.le (by norm_num : (0:ℝ)≤1)
    have c := pow_le_pow_left₀ Ap.le Au 2
    rw [one_pow] at a c
    rw [one_mul] at b
    change root*A≤1 at b
    linarith only [a,b,c]
  have eq : 8-9*A^3=9*((root-A)*(root^2+root*A+A^2)) := by
    calc
      _ = 9*(root^3-A^3) := by rw [cubeRoot]; ring
      _ = _ := by ring
  have a2 : (81/100:ℝ)≤A^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤95/100) Al 2]
  have dp : 0<36*A^2 := mul_pos (by norm_num) (sq_pos_of_pos Ap)
  have E0 : 0≤e^3 := pow_nonneg (epsilonPos j).le _
  have high : 9*((root-A)*(root^2+root*A+A^2)) ≤ e^3*(36*A^2) := by
    calc
      _ ≤ 9*(e^3/2*3) := by
        gcongr
      _ ≤ e^3*(36*A^2) := by
        have hp := mul_le_mul_of_nonneg_left a2 E0
        nlinarith only [hp,E0]
  rw [tEq,eq]
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (mul_nonneg g0 f0)) dp.le,
    (div_le_iff₀ dp).mpr high⟩

theorem denominatorBounds {j : ℕ} (late : 12 ≤ j) :
    9*base j/4 ≤ lossDen j ∧ lossDen j ≤ 3*base j := by
  let e := epsilon j
  let A := base j
  let t := defect j
  have ep : 0<e := epsilonPos j
  have eu : e≤1/4096 := epsilonSmall late
  have rsmall : e^2≤e/4096 := by nlinarith only [mul_le_mul_of_nonneg_left eu ep.le]
  have k : e^3≤e/(4096^2) := by
    have eu0 : e^2≤((1:ℝ)/4096)^2 := pow_le_pow_left₀ ep.le eu _
    have h := mul_le_mul_of_nonneg_left eu0 ep.le
    calc
      e^3 = e*e^2 := by ring
      _ ≤ e*(1/4096)^2 := h
      _ = e/4096^2 := by ring
  obtain ⟨tl,tu⟩ := lossDefect late
  change t≤e^3 at tu
  have ee : 0≤e-e^2-t := by
    have h := add_le_add rsmall (tu.trans k)
    have hi : e/4096+e/(4096^2)≤e := by
      calc
        _ = e*(1/4096+1/4096^2) := by ring
        _ ≤ e*1 := mul_le_mul_of_nonneg_left (by norm_num) ep.le
        _ = e := mul_one e
    linarith only [h.trans hi]
  have lo := (baseRange late).1
  have eq : lossDen j=9*A/4+3*(e-e^2-t) := by
    change 3*(A+e-rationalLoss j-e^2)=9*A/4+3*(e-e^2-(rationalLoss j-A/4))
    ring
  rw [eq]
  constructor
  · change 9*A/4≤9*A/4+3*(e-e^2-t)
    linarith only [ee]
  · change 9*A/4+3*(e-e^2-t)≤3*A
    linarith only [lo,eu,tl,sq_nonneg e]

theorem roundBounds {j : ℕ} {x : ℝ} (x0 : 0 ≤ x) :
    x ≤ round j x ∧ round j x ≤ x + grid j := by
  have gpos : 0<grid j := pow_pos (epsilonPos j) _
  have h := Nat.le_ceil (x/grid j)
  have k := (Nat.ceil_lt_add_one (div_nonneg x0 gpos.le)).le
  refine ⟨(div_le_iff₀ gpos).mp h,?_⟩
  exact (mul_le_mul_of_nonneg_right k gpos.le).trans_eq
    (by rw [add_mul,div_mul_cancel₀ _ gpos.ne',one_mul])

def unc (j : ℕ) (P : ℝ) :=
  round j ((1/du j+du j*innerWidth j P)/lossDen j)

def totalLoss (j : ℕ) (r : Row) : ℝ :=
  rationalLoss j+(1/du j+du j*r.width)/(3*r.child)

def sourceTag (r : Row) : ℝ := if r.source then r.child else 0

end LateAuxiliaryMargins

#print axioms LateAuxiliaryMargins.lossDefect
#print axioms LateAuxiliaryMargins.denominatorBounds
