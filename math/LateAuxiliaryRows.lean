module

public import LateAuxiliaryMargins

@[expose] public section

/-! Astra 6.2. Every generated late auxiliary row admits a strict loss reserve
and an active physical child interval, including the common-base clamp. -/
noncomputable section
namespace LateAuxiliaryRows
open Real Filter LateAuxiliarySchedule LateAuxiliaryMargins

set_option maxHeartbeats 6200000
set_option maxRecDepth 12000

private theorem duPos {j : ℕ} (late : 12≤j) : 0<du j := by
  have hlo := (baseRange late).1
  unfold du
  linarith only [hlo]

theorem reservePos (j : ℕ) : 0<reserve j := pow_pos (epsilonPos j) _

theorem gridLeReserve (j : ℕ) (late : 12≤j) : grid j≤reserve j := by
  have ep := epsilonPos j
  have e1 : epsilon j ≤ 1 :=
    (epsilonSmall late).trans (by norm_num)
  change epsilon j^5≤epsilon j^2
  rw [show (5:ℕ)=2+3 by decide,pow_add]
  have hp := pow_le_pow_left₀ ep.le e1 3
  rw [one_pow] at hp
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (sq_nonneg (epsilon j))

theorem innerWidthBounds {j : ℕ} (late : 12≤j) {P : ℝ} (above : base j≤P) :
    (P+charge j+reserve j)/2≤ innerWidth j P ∧
    innerWidth j P≤(P+charge j+reserve j)/2+grid j := by
  apply roundBounds
  unfold charge
  have al := (baseRange late).1
  linarith only [al,above,epsilonPos j,reservePos j]

theorem contraction {j : ℕ} (late : 12≤j) {P : ℝ} (above : base j≤P) :
    unc j P-base j≤(P-base j)/3-epsilon j/2 := by
  let A := base j
  let e := epsilon j
  let d := du j
  let s := defect j
  let r := reserve j
  let g := grid j
  let U := lossDen j
  let w := innerWidth j P
  let T := unc j P
  have al : (95/100:ℝ)≤A := (baseRange late).1
  have ap : 0<A := by linarith only [al]
  have dp : 0<d := duPos late
  have ep : 0<e := epsilonPos j
  have eu : e≤1/4096 := epsilonSmall late
  obtain ⟨ulo,uhi⟩ := denominatorBounds late
  have up : 0<U := by
    change 9*A/4≤U at ulo
    linarith only [ulo,ap]
  have w0 : 0≤w := by
    have h := (innerWidthBounds late above).1
    change (P+(A+e)+r)/2≤w at h
    linarith only [h,above,ap,ep,reservePos j]
  have raw0 : 0≤(1/d+d*w)/U :=
    div_nonneg (add_nonneg (one_div_nonneg.mpr dp.le) (mul_nonneg dp.le w0)) up.le
  have rawHi : T≤(1/d+d*w)/U+g := (roundBounds raw0).2
  have sq : 1/d-3*A^2/4=3*A*s := by
    change 1/d-3*A^2/4=3*A*(1/(3*d*A)-A/4)
    field_simp [dp.ne',ap.ne']
  have eq : U=9*A/4+3*(e-r-s) := by
    change 3*(A+e-rationalLoss j-r)=9*A/4+3*(e-r-(rationalLoss j-A/4))
    ring
  have de : d=3*A/2 := rfl
  have hT := mul_le_mul_of_nonneg_left rawHi up.le
  rw [mul_add,show U*((1/d+d*w)/U)=1/d+d*w by rw [mul_comm,div_mul_cancel₀ _ up.ne']] at hT
  have hw := (innerWidthBounds late above).2
  change w≤(P+(A+e)+r)/2+g at hw
  have hw' := mul_le_mul_of_nonneg_left hw dp.le
  have key : U*(T-A)≤d/2*(P-A)+6*A*s-9*A*e/4+15*A*r/4+(d+U)*g := by
    calc
      _ ≤ 1/d+d*w+U*g-U*A := by linarith only [hT]
      _ ≤ 1/d+d*((P+(A+e)+r)/2+g)+U*g-U*A := by
        linarith only [hw']
      _ = _ := by
        rw [de] at sq
        rw [eq,de]
        nlinarith only [sq]
  have se : s≤e^3 := (lossDefect late).2
  have rbb : r≤e/4096 := by
    change e^2≤e/4096
    nlinarith only [mul_le_mul_of_nonneg_left eu ep.le]
  have eh : e^3≤e/4096 := by
    have q : e^2≤1/4096 :=
      (pow_le_pow_left₀ ep.le eu 2).trans (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left q ep.le]
  have gh : g≤e/4096 := (gridLeReserve j late).trans rbb
  have a1 := mul_le_mul_of_nonneg_left (se.trans eh) ap.le
  have a2 := mul_le_mul_of_nonneg_left rbb ap.le
  have a3 : (d+U)*g≤(9/2)*A*(e/4096) := by
    apply mul_le_mul _ gh (pow_nonneg ep.le _) _
    · rw [de]
      change U≤3*A at uhi
      linarith only [uhi]
    · positivity
  have a4 : U*e≤3*A*e := mul_le_mul_of_nonneg_right uhi ep.le
  have a5 : (d/2)*(P-A)≤U*((P-A)/3) := by
    have h : d/2≤U/3 := by rw [de]; change 9*A/4≤U at ulo; linarith only [ulo]
    have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr above)
    nlinarith only [hh]
  have zz : U*(T-A)≤U*((P-A)/3-e/2) := by
    have ae := mul_nonneg ap.le ep.le
    nlinarith only [key,a1,a2,a3,a4,a5,ae]
  exact (mul_le_mul_iff_right₀ up).mp zz

structure Margins (j : ℕ) (row : Row) : Prop where
  childLower : base j≤row.child
  parentUpper : row.parent≤sourceCut
  drop : row.child<row.parent
  room : row.child<row.width
  loss : totalLoss j row≤charge j-reserve j/2
  mean : 3*reserve j/2≤2*row.width-row.parent-sourceTag row-totalLoss j row

theorem internal {j : ℕ} (late : 12≤j) {P : ℝ} (above : base j<P)
    (upper : P≤sourceCut) :
    Margins j ⟨P,innerWidth j P,innerChild j P,false⟩ := by
  have ap : 0<base j := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
  have dp := duPos late
  have ep := epsilonPos j
  have rp := reservePos j
  have up : 0<lossDen j := by
    linarith only [(denominatorBounds late).1,ap]
  let w := innerWidth j P
  let T := innerChild j P
  have tlo : base j≤T := le_max_left _ _
  have tpos := ap.trans_le tlo
  have wb := (innerWidthBounds late above.le).1
  change (P+(base j+epsilon j)+reserve j)/2≤w at wb
  have rw0 : 0≤w := by linarith only [wb,ap,above,ep,rp]
  have tp : T=max (base j) (unc j P) := rfl
  have tt : unc j P-base j≤(P-base j)/3-epsilon j/2 := contraction late above.le
  have lossNum : 1/du j+du j*w≤lossDen j*T := by
    have raw0 := div_nonneg (add_nonneg (one_div_nonneg.mpr dp.le) (mul_nonneg dp.le rw0)) up.le
    have rd : (1/du j+du j*w)/lossDen j ≤ unc j P := (roundBounds raw0).1
    have ru := rd.trans (le_max_right (base j) (unc j P))
    rw [←tp] at ru
    simpa only [mul_comm T] using (div_le_iff₀ up).mp ru
  have loss : totalLoss j ⟨P,w,T,false⟩≤charge j-reserve j := by
    unfold totalLoss lossDen at *
    change rationalLoss j+(1/du j+du j*w)/(3*T)≤charge j-reserve j
    have h := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) tpos)).mpr
      (show 1/du j+du j*w≤(charge j-rationalLoss j-reserve j)*(3*T) by
        convert lossNum using 1
        ring)
    linarith only [h]
  refine ⟨tlo,upper,?_,?_,?_,?_⟩
  · change T<P
    rw [tp,max_lt_iff]
    exact ⟨above,by linarith only [tt,above,ep]⟩
  · change T<w
    rw [tp,max_lt_iff]
    constructor <;> linarith only [wb,above,ep,rp,tt]
  · linarith only [loss,rp]
  · change 3*reserve j/2≤2*w-P-0-totalLoss j ⟨P,w,T,false⟩
    change (P+charge j+reserve j)/2≤w at wb
    linarith only [wb,loss,rp]

theorem source {j : ℕ} (late : 12≤j) : Margins j (first j) := by
  obtain ⟨tl,tu,tw⟩ := LateAuxiliarySource.sourceRange late
  have ap : 0<base j := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
  have dp := duPos late
  have ep := epsilonPos j
  have rp := reservePos j
  have up : 0<lossDen j-du j/2 := by
    have de : du j=3*base j/2 := rfl
    linarith only [(denominatorBounds late).1,de,ap]
  let T := sourceChild j
  let w := sourceWidth j
  have tp : 0<T := ap.trans tl
  have cpos : 0<charge j := add_pos ap ep
  have Rpos : 0<sourceCut := by norm_num [sourceCut]
  have x0 : 0≤sourceRaw j := by
    unfold sourceRaw
    positivity
  have xb : sourceRaw j≤T := (roundBounds x0).1
  have xh := (div_le_iff₀ up).mp xb
  change 1/du j+du j*(sourceCut+charge j+reserve j)/2≤T*(lossDen j-du j/2) at xh
  have wb : (sourceCut+T+charge j+reserve j)/2≤w ∧
      w≤(sourceCut+T+charge j+reserve j)/2+grid j :=
    roundBounds (by positivity)
  have wn := mul_le_mul_of_nonneg_left wb.2 dp.le
  have nz : 1/du j+du j*w≤lossDen j*T+du j*grid j := by
    nlinarith only [wn,xh]
  have here : du j*grid j≤(reserve j/2)*(3*T) := by
    calc
      _ ≤ du j*reserve j := mul_le_mul_of_nonneg_left (gridLeReserve j late) dp.le
      _ = reserve j/2*(3*base j) := by unfold du;ring
      _ ≤ _ := by gcongr
  have lt : totalLoss j (first j)≤charge j-reserve j/2 := by
    change rationalLoss j+(1/du j+du j*w)/(3*T)≤charge j-reserve j/2
    have rhs : lossDen j*T+(reserve j/2)*(3*T)=
        (charge j-rationalLoss j-reserve j/2)*(3*T) := by unfold lossDen;ring
    have k := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) tp)).mpr
      ((nz.trans (add_le_add_right here _)).trans_eq rhs)
    linarith only [k]
  refine ⟨tl.le,le_rfl,tu,tw,lt,?_⟩
  change 3*reserve j/2≤2*w-sourceCut-T-totalLoss j (first j)
  linarith only [wb.1,lt]

theorem fromInner {j : ℕ} (late : 12≤j) (fuel : ℕ) {P : ℝ}
    (upper : P≤sourceCut) (row : Row) (mem : row ∈ innerRows j fuel P) :
    Margins j row := by
  induction fuel generalizing P with
  | zero => simp only [innerRows,List.not_mem_nil] at mem
  | succ n ih =>
    rw [innerRows] at mem
    split at mem
    · simp only [List.not_mem_nil] at mem
    · rename_i h
      have hl := internal late (lt_of_not_ge h) upper
      simp only [List.mem_cons] at mem
      rcases mem with e | mem
      · rw [e]
        exact hl
      · exact ih (hl.drop.le.trans upper) mem

theorem all {j : ℕ} (late : 12≤j) (row : Row) (mem : row∈table j) :
    Margins j row := by
  rw [table,List.mem_cons] at mem
  rcases mem with e | mem
  · rw [e]
    exact source late
  · exact fromInner late _ (LateAuxiliarySource.sourceRange late).2.1.le _ mem

theorem physical {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop, ∀ row∈table j, childAt j row N<parentAt j row N ∧
      2*childAt j row N<widthAt j row N := by
  have per : ∀ row∈table j, ∀ᶠ N : ℕ in atTop,
      childAt j row N<parentAt j row N ∧ 2*childAt j row N<widthAt j row N := by
    intro row mem
    have m := all late row mem
    have ap := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
    exact physicalDrop late row (ap.trans_le m.childLower) m.drop m.room
  generalize table j = l at *
  induction l with
  | nil => simp
  | cons row rest ih =>
      filter_upwards [per row (by simp),ih (fun r hr => per r (by simp [hr]))] with N head tail
      intro r hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | h
      · exact head
      · exact tail r h

end LateAuxiliaryRows
#print axioms LateAuxiliaryRows.contraction
#print axioms LateAuxiliaryRows.all
#print axioms LateAuxiliaryRows.physical
