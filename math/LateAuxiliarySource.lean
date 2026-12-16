module

public import LateAuxiliarySchedule

@[expose] public section

/-! Astra 6.2. The first auxiliary row in every admitted late input scale
has a strict active child interval after the exact integer conversion. -/
noncomputable section
namespace LateAuxiliarySource
open Filter Real LateAuxiliarySchedule
set_option maxHeartbeats 3900000
set_option maxRecDepth 9500

private theorem gridBounds {j : ℕ} (j0 : 0<grid j) {x : ℝ} (x0 : 0≤x) :
    x≤round j x ∧ round j x≤x+grid j := by
  have h := Nat.le_ceil (x/grid j)
  have k := (Nat.ceil_lt_add_one (div_nonneg x0 j0.le)).le
  refine ⟨(div_le_iff₀ j0).mp h,?_⟩
  exact (mul_le_mul_of_nonneg_right k j0.le).trans_eq (by rw [add_mul,div_mul_cancel₀ _ j0.ne',one_mul])

theorem sourceRange {j : ℕ} (late : 12≤j) :
    base j<sourceChild j ∧ sourceChild j<sourceCut ∧ sourceChild j<sourceWidth j := by
  let A := base j
  let E := epsilon j
  let d := du j
  let r := reserve j
  let g := grid j
  let s := rationalLoss j
  obtain ⟨Al,Au⟩ := baseRange late
  have Ap : 0<A := (by norm_num : (0:ℝ)<95/100).trans_le Al
  have Dp : 0<d := div_pos (mul_pos (by norm_num) Ap) (by norm_num)
  have Dl : (1425/1000:ℝ)≤d := by change (1425/1000:ℝ)≤3*A/2; linarith only [Al]
  have Du : d≤3/2 := by change 3*A/2≤(3/2:ℝ); linarith only [Au]
  have Ep : 0<E := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
  have Eu : E≤1/1000 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000)
    exact_mod_cast (show 1000≤2^j from (by decide : 1000≤2^12).trans (Nat.pow_le_pow_right (by decide) late))
  have r0 : 0≤r := sq_nonneg E
  have ru : r≤1/1000 := by
    change E^2≤(1/1000:ℝ)
    exact (pow_le_pow_left₀ Ep.le Eu 2).trans (by norm_num)
  have gp : 0<g := pow_pos Ep _
  have gu : g≤1 := (pow_le_pow_left₀ Ep.le (Eu.trans (by norm_num : (1/1000:ℝ)≤1)) 5).trans_eq (one_pow 5)
  have ds : 0<3*d*A := mul_pos (mul_pos (by norm_num) Dp) Ap
  have sl : (22/100:ℝ)≤s := by
    change (22/100:ℝ)≤1/(3*d*A)
    apply (le_div_iff₀ ds).mpr
    nlinarith only [mul_le_mul Du Au Ap.le (by norm_num : (0:ℝ)≤3/2)]
  have su : s≤1/4 := by
    change 1/(3*d*A)≤(1/4:ℝ)
    apply (div_le_iff₀ ds).mpr
    nlinarith only [mul_le_mul Dl Al (by norm_num : (0:ℝ)≤95/100) Dp.le]
  let B := lossDen j-du j/2
  have bl : (13/10:ℝ)≤B := by
    change (13/10:ℝ)≤3*(A+E-s-r)-d/2
    linarith only [Al,Ep,su,ru,Du]
  have bu : B≤17/10 := by
    change 3*(A+E-s-r)-d/2≤(17/10:ℝ)
    linarith only [Au,Eu,sl,r0,Dl]
  have bp : 0<B := (by norm_num : (0:ℝ)<13/10).trans_le bl
  have I0 : 0≤1/d := (one_div_pos.mpr Dp).le
  have I1 : 1/d≤1 := (div_le_iff₀ Dp).mpr (by linarith only [Dl])
  have nl : 700≤1/d+d*(sourceCut+charge j+r)/2 := by
    change (700:ℝ)≤1/d+d*(1024+(A+E)+r)/2
    nlinarith only [I0,mul_le_mul Dl (show (1024:ℝ)≤1024+(A+E)+r by linarith only [Ap,Ep,r0])
      (by norm_num : (0:ℝ)≤1024) Dp.le]
  have nu : 1/d+d*(sourceCut+charge j+r)/2≤800 := by
    change 1/d+d*(1024+(A+E)+r)/2≤(800:ℝ)
    nlinarith only [I1,mul_le_mul Du (show 1024+(A+E)+r≤(1026:ℝ) by linarith only [Au,Eu,ru])
      (by linarith only [Ap,Ep,r0] : (0:ℝ)≤1024+(A+E)+r) (by norm_num : (0:ℝ)≤3/2)]
  have rawLo : (400:ℝ)≤sourceRaw j := (le_div_iff₀ bp).mpr (by linarith only [bu,nl])
  have rawHi : sourceRaw j≤(620:ℝ) := (div_le_iff₀ bp).mpr (by linarith only [bl,nu])
  have box := gridBounds gp ((by norm_num : (0:ℝ)≤400).trans rawLo)
  have lo : (400:ℝ)≤sourceChild j := rawLo.trans box.1
  have boxHi : sourceChild j≤sourceRaw j+g := box.2
  have hi : sourceChild j≤621 := by linarith only [boxHi,rawHi,gu]
  have wb : 0≤(sourceCut+sourceChild j+charge j+reserve j)/2 := by
    change (0:ℝ)≤(1024+sourceChild j+(A+E)+r)/2
    linarith only [lo,Ap,Ep,r0]
  have w := (gridBounds gp wb).1
  change (1024+sourceChild j+(A+E)+r)/2≤sourceWidth j at w
  exact ⟨by linarith only [Au,lo],by unfold sourceCut;linarith only [hi],
    by linarith only [w,hi,Ap,Ep,r0]⟩

theorem physical {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,childAt j (first j) N<parentAt j (first j) N ∧
      2*childAt j (first j) N<widthAt j (first j) N := by
  have h := sourceRange late
  have a := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
  exact physicalDrop late (first j) (a.trans h.1) h.2.1 h.2.2

end LateAuxiliarySource
#print axioms LateAuxiliarySource.physical
