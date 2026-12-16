module

public import AuxiliaryPhysicalPair
public import OriginalMainCalibration

@[expose] public section

/-! Astra 6.2. Smooth density and saddle indices at the actual cropped
integer cell, divided by each eligible algebraic parent. -/
noncomputable section
namespace AuxiliaryDividedAnchors
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryPrintedEndpoint
open scoped Topology Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def exponent (R : Row) := bits (childD R) (value R.child)
def ratio (R : Row) := (1/d+d*value R.width)/value R.child

theorem profile : table.all (fun r=>
    let g := OneNorm.Auxiliary.scale
    let u := OneNorm.Auxiliary.degreeScale
    decide (2*u*g*r.child<g^3+u^2*r.width ∧
      100*(g^3+u^2*r.width)<217*u*g*r.child ∧
      96*g<100*r.child ∧ r.parent<4*r.child ∧ r.width<2*r.child))=true := by decide

theorem ratioBounds {R : Row} (row : R∈table) : 2<ratio R ∧ ratio R<217/100 ∧
    96/100<value R.child ∧ value R.parent<4*value R.child ∧ value R.width<2*value R.child := by
  obtain ⟨a,b,c,e,f⟩ := of_decide_eq_true (List.all_eq_true.mp profile R row)
  let g : ℝ := OneNorm.Auxiliary.scale
  let u : ℝ := OneNorm.Auxiliary.degreeScale
  have gp : 0<g := by norm_num [g,OneNorm.Auxiliary.scale]
  have up : 0<u := by norm_num [u,OneNorm.Auxiliary.degreeScale]
  have tp : 0<(R.child:ℝ) := by
    have t := (rowFits row).2.1
    unfold units at t
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by intro eq;rw [eq] at t;norm_num at t))
  have left : 2*u*g*R.child<g^3+u^2*R.width := by dsimp only [u,g];exact_mod_cast a
  have right : 100*(g^3+u^2*R.width)<217*u*g*R.child := by dsimp only [u,g];exact_mod_cast b
  have T : 96*g<100*(R.child:ℝ) := by dsimp only [g];exact_mod_cast c
  have P : (R.parent:ℝ)<4*R.child := by exact_mod_cast e
  have W : (R.width:ℝ)<2*R.child := by exact_mod_cast f
  have form : ratio R=(g^3+u^2*R.width)/(u*g*R.child) := by
    unfold ratio d delta value units
    push_cast
    change (1/(u/g)+u/g*((R.width:ℝ)/g))/((R.child:ℝ)/g)=_
    field_simp [up.ne',gp.ne',tp.ne'] <;> ring
  have val (j : ℕ) : value j=(j:ℝ)/g := by simp [value,units,g]
  rw [form,val,val,val]
  have den := mul_pos (mul_pos up gp) tp
  refine ⟨(lt_div_iff₀ den).mpr (by linarith only [left]),
    (div_lt_iff₀ den).mpr (by linarith only [right]),(lt_div_iff₀ gp).mpr (by linarith only [T]),?_,?_⟩
  · simpa only [mul_div_assoc] using div_lt_div_of_pos_right P gp
  · simpa only [mul_div_assoc] using div_lt_div_of_pos_right W gp

theorem window (rh : RiemannHypothesis) {R : Row} (row : R∈table) (C ε U : ℝ)
    (_C0 : 0≤C) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q h b P : ℕ,∀t l : ℝ,0<q → 0<h → 0<P →
      q≤alphabet mainD 2048 N → P≤alphabet mainD 2048 N →
      (height d N:ℝ)*(alphabet d (value R.width) N:ℝ)/8≤h →
      (h:ℝ)≤(height d N:ℝ)*(alphabet d (value R.width) N:ℝ) →
      (alphabet d (value R.width) N:ℝ)/2≤b → b≤alphabet d (value R.width) N → 0≤t → t≤1 →
      let X := outer d N q h b t
      let y := childCap R N
      X/(2*(y:ℝ)^C)≤l → l≤X →
      let z := ⌊l⌋₊
      let e := exponent R N
      let u := FixedContentBand.index e z P
      0<z ∧ P≤z ∧ rootScale N≤u ∧ u≤3*rootScale N ∧ U≤u ∧ 64≤e ∧
      exp (-((ratio R/3+ε)*H N))≤FixedContentBand.dens e z P := by
  let E := value R.width
  let T := value R.child
  let A := 1/d+d*E
  have dp := constants.1
  have wp := (realRow row).1
  have tp := (realRow row).2.1
  have ap : 0<A := add_pos (one_div_pos.mpr dp) (mul_pos dp wp)
  let L := fun N=>center d E N-cost d 2049 N-(2*log 2+C*log (childCap R N:ℝ)+2049*H N)
  let V := fun N=>center d E N+cost d 2049 N
  have chi := centerScale d E dp wp
  have costLimit := costScale d 2049 dp
  have small := ((workTop.inv_tendsto_atTop.const_mul (2*log 2)).add
    ((AuxiliaryCroppedDensity.cutoffWork (childD R) T (posDegree R).1 tp).const_mul C)).add
    (timeFraction.const_mul 2049)
  have low := (chi.sub costLimit).sub small
  have high := chi.add costLimit
  simp only [mul_zero,add_zero,sub_zero] at low high
  have lo : Tendsto (fun N=>L N/workScale N) atTop (𝓝 A) := low.congr (fun N=>by dsimp only [L,childCap,T,Pi.inv_apply];ring)
  have hi : Tendsto (fun N=>V N/workScale N) atTop (𝓝 A) := high.congr (fun N=>by dsimp only [V,Pi.inv_apply];ring)
  have alph := alphabetScale (childD R) T (posDegree R).1 tp
  have bounds := AuxiliaryUniformDensity.axesBoth A T (1/10) U ap tp (by norm_num) L V (exponent R) lo hi alph
  have smooth := AuxiliaryUniformDensity.density rh A T ε ap tp ep L V (exponent R) lo hi alph
  have cap := AuxiliaryPointDensity.cap mainD 2048 constants.2.2.1 (by norm_num)
  filter_upwards [bounds,smooth,cap,lo.eventually (lt_mem_nhds ap),workTop.eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N rng pay cap Lbig wn hn xn np
  intro q h b P t l qp hp Pp qc Pc hlo hhi bl bu t0 t1 X y bot top z e u
  have mp : 0<height d N := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul] at hhi
    exact (not_le_of_gt (Nat.cast_pos.mpr hp : (0 : ℝ) < h)) hhi
  have ql := cap q qp qc
  have pl := cap P Pp Pc
  norm_num only [show (2048:ℝ)+1=2049 by norm_num] at ql pl
  obtain ⟨xp,debt⟩ := endpoint (δ:=d) (E:=E) (K:=2049) (p:=1) np mp qp (by decide) hp hlo hhi bl bu t0 t1 ql
    (by simp only [Nat.cast_one,log_one];positivity)
  simp only [Nat.cast_one,div_one] at xp debt
  change 0<X at xp
  change |log X-center d E N|≤cost d 2049 N at debt
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have divp := div_pos xp (mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yp C))
  have lp := divp.trans_le bot
  have lb := log_le_log divp bot
  rw [log_div xp.ne' (mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yp C)).ne',log_mul (by norm_num : (2:ℝ)≠0)
    (rpow_pos_of_pos yp C).ne',log_rpow yp] at lb
  have ub := log_le_log lp top
  have lows := (abs_le.mp debt).1
  have highs := (abs_le.mp debt).2
  have Lp : 0<L N := by
    simpa only [zero_mul] using (lt_div_iff₀ wn).mp Lbig
  change 0<center d E N-cost d 2049 N-(2*log 2+C*log (y:ℝ)+2049*H N) at Lp
  have l2 : log 2≤log l := by linarith only [Lp,lows,lb,hn]
  have floors := floorExpLog l2
  rw [exp_log lp] at floors
  obtain ⟨zp,zl,zu⟩ := floors
  change 0<z at zp
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  let B := (z:ℝ)/P
  have bp : 0<B := div_pos zr pr
  have eqn : log B=log (z:ℝ)-log (P:ℝ) := log_div zr.ne' pr.ne'
  change log l-log 2≤log (z:ℝ) at zl
  change log (z:ℝ)≤log l at zu
  have A₁ : L N≤log B := by
    rw [eqn]
    change center d E N-cost d 2049 N-(2*log 2+C*log (y:ℝ)+2049*H N)≤_
    linarith only [zl,lows,lb,pl]
  have A₂ : log B≤V N := by
    rw [eqn];change _≤center d E N+cost d 2049 N
    linarith only [zu,ub,highs,log_natCast_nonneg P]
  obtain ⟨left,bits,thresh,right,_,_,_⟩ := rng B bp A₁ A₂
  have b1 : 1<B := (log_pos_iff bp.le).mp (Lp.trans_le A₁)
  have Plz : P≤z := Nat.cast_le.mp ((one_le_div pr).mp b1.le)
  have Rb := ratioBounds row
  change ratio R/2*rootScale N≤u at left
  change u≤(ratio R+1/10)*rootScale N at right
  have up : ratio R+1/10≤3 := by linarith only [Rb.2.1]
  have lo1 : 1≤ratio R/2 := by linarith only [Rb.1]
  have dfrac : A/(3*T)=ratio R/3 := by dsimp only [A,E,T,ratio];ring
  have sg := pay B bp A₁ A₂
  rw [dfrac] at sg
  have reach : rootScale N≤ratio R/2*rootScale N := by simpa only [one_mul] using mul_le_mul_of_nonneg_right lo1 xn.le
  exact ⟨zp,Plz,reach.trans left,
    right.trans (mul_le_mul_of_nonneg_right up xn.le),thresh,bits,sg⟩

end AuxiliaryDividedAnchors
#print axioms AuxiliaryDividedAnchors.window
