module

public import AuxiliaryPrintedNativeMoments
public import LateAuxiliaryNearScale
public import PhysicalLateAuxiliarySpectrum

@[expose] public section

/-! Astra 6.2. Native ordinary short-row lower bound for each divided
parent tag in the exact late auxiliary boxes. -/
noncomputable section
namespace LateAuxiliaryLowerWindows
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open OriginalMainCalibration OriginalUniformSignedScales OriginalUniformCellGeometry ActualFieldDegree
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open PhysicalPointTest SignedPhysicalScore PhysicalGeometricCells FixedContentBand
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open OriginalMainOrdinaryWindows
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open scoped Classical BigOperators Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem rows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ} (late : 12≤ idx) {R : Row} (row : R∈table idx) :
    ∀ᶠ N : ℕ in atTop,∀(q p P Q r : ℕ),0<q → 0<p → 0<P →
    q≤alphabet mainD 2048 N → P≤alphabet mainD 2048 N →
    Q∈fieldPrimes (fieldHeight idx N) → r∈offsets (fieldHeight idx N) →
    ∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p (baseCut idx N) (fieldHeight idx N)
      (widthAt idx R N) Q r s,
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X₀ := AuxiliaryPointDensity.radius (du idx) N q Q r v
    let X := X₀/(P:ℝ)
    let T := X/(8*(N.size:ℝ)^11)
    let Y := levelY (exponent idx R N)
    let u := log ((⌊X₀⌋₊:ℝ)/P)/Y
    let k := ⌈u⌉₊
    let f := smallWidth N.size k
    let len := PhysicalCentralRows.length ((N.size:ℝ)*(f*T))
    let y := (2^exponent idx R N:ℕ)
    let dens := FixedContentBand.dens (exponent idx R N) ⌊X₀⌋₊ P
    ∀(c : ℝ) (j : ℕ),j.Coprime h → |c|≤X/2 →
    4≤T ∧ T/64≤((k*len:ℕ):ℝ) ∧ ((k*len:ℕ):ℝ)≤T/32 ∧
    ∀i<k,let x := start c T len i
      ((len:ℝ)/h)*dens/8≤∑m∈ProgressionSieve.progression (x+1) len h j,ScalarPopulations.ordinary y m := by
  obtain ⟨C,C0,phase⟩ := OrdinaryUnitWindowMobius.pricedPhase rh grh
  obtain ⟨u₀,phase⟩ := eventually_atTop.mp phase
  obtain ⟨bp,dp,_⟩ := scalePos late R
  have margins := LateAuxiliaryRows.all late R row
  have width0 := (bp.trans_le margins.childLower).trans margins.room
  have widthLo : (1/2:ℝ)<R.width := (by linarith only [(baseRange late).1] : (1/2:ℝ)<base idx).trans
    (margins.childLower.trans_lt margins.room)
  have du1 : 1≤du idx := by unfold du;linarith only [(baseRange late).1]
  filter_upwards [LateAuxiliaryWindow.atBox rh late row 0 (1/1000) (by norm_num),
    PhysicalLateAuxiliaryScaleBounds.actual late row,
    saddleScale 20 1 (by norm_num), overhead, PhysicalLateAuxiliarySpectrum.priced late row,
    OriginalMainNearScale.rowLengths C C0,OriginalMainOrdinaryEulerPrices.prices,OriginalMainOrdinaryTailPrices.prices,
    (alphabetScale (du idx) R.width dp width0).eventually (lt_mem_nhds widthLo),
    (AuxiliaryCroppedDensity.cutoffWork (du idx) R.width dp width0).eventually (gt_mem_nhds zero_lt_one),
    AuxiliaryFieldGeometry.logHeightBound (du idx) dp,FifthOwnRationalPopulation.workTop.eventually_ge_atTop 1,
    timeTop.eventually_ge_atTop 120,scaleTop.eventually_ge_atTop (max 1 (2*u₀)),
    InputDegreeScale.sizeTop.eventually_gt_atTop 0]
    with N anchors scales saddles overheadBounds spectral rowPrice euler tails vLo vHi mHi Wbig Hbig a1 jp0
  intro q p P Q r qp pp Pp qY PY hQ hr s v hv h X₀ X T Y u k f len y d₀ c j unit center
  let d := d₀
  let V := widthAt idx R N
  let M := fieldHeight idx N
  let t := (v.1:ℝ)/v.2
  let z := (⌊X₀⌋₊:ℝ)/P
  let A := 512*(N.size:ℝ)^11*(k:ℝ)
  let e' := exponent idx R N
  let β := SmoothRatios.saddle e' (u*Y)
  let g := OriginalMainOrdinaryTailPrices.cutoff N
  let R₀ := PhysicalPointTest.Request.ordinary (e:=e')
  let a := j
  have vd : PointData q (max (baseCut idx N) p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vd).ne'
  have hV : h≤M*V := stepBound vd
  have hL := AuxiliaryOriginalPair.stepLower vd
  have hVR : (h:ℝ)≤(M:ℝ)*(V:ℝ) := by exact_mod_cast hV
  have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
  have bU := denominatorLe vd.denominator
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vd.below
  have t1' : t≤1 := t1.trans (by norm_num)
  have pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  have X₀p : 0<X₀ := by
    dsimp only [X₀,AuxiliaryPointDensity.radius,outer]
    have degree : 0<degree (du idx) N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (Nat.cast_pos.mpr jp0) _)) (Nat.cast_pos.mpr (Nat.pow_pos (by decide))))
      (Nat.cast_pos.mpr hp)) (pow_pos (Nat.cast_pos.mpr vb) _))
      (zero_lt_one.trans_le (FifthHighEndpoint.rowLower degree t))) (Nat.cast_pos.mpr qp)
  have Xp : 0<X := div_pos X₀p pr
  let box : BoxSite idx R N := ⟨h,v.2,t,hp,hL,hV,bL,bU,t0,t1'⟩
  obtain ⟨zNat0,_pz,ul,uh,dl₀⟩ := anchors q P qp qY Pp PY box X₀
    (by rw [rpow_zero,mul_one]; exact div_le_self X₀p.le (by norm_num)) le_rfl
  have x0 : 0≤rootScale N := zero_le_one.trans ((le_max_left _ _).trans a1)
  have ul' : rootScale N≤2*u := ul
  have uGood : u₀≤u := by
    have x := (le_max_right _ _).trans a1
    linarith only [x,ul']
  have uz : rootScale N/10≤u := by linarith only [x0,ul']
  have uu : u≤3*rootScale N := uh
  have ⟨j2,kp,uk,fp,f1,Ap,bigA,etaA,five⟩ := overheadBounds u uz uu
  have jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le j2)
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
  have j1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr ((by decide : 1≤2).trans j2)
  have T0 : 0<T := div_pos Xp (mul_pos (by norm_num) (pow_pos jp _))
  have Xeq : 8*(N.size:ℝ)^11*T=X := by dsimp only [T];field_simp [jp.ne']
  obtain ⟨YL,YH,_,_,_,_,_,MH⟩ := scales
  have Hp : 0<H N := (by norm_num : (0:ℝ)<120).trans_le Hbig
  have Yp : 0<Y := by linarith only [YL,Hp]
  have uLeft : rootScale N≤20*u := by linarith only [uz,x0]
  have ⟨wide,up,uY,Yu,βL,β1,βgap⟩ := saddles e' u uLeft
    (uu.trans (mul_le_mul_of_nonneg_right (by norm_num) x0))
    (by change _≤20*Y;linarith only [YL,Hp])
    (by change Y≤20*workScale N;linarith only [YH,Yp])
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Vle : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have A₀ : A≤V := by
    change (1/2:ℝ)<log (V:ℝ)/H N at vLo
    have z := ((lt_div_iff₀ Hp).mp vLo).le
    exact (log_le_log_iff Ap Vp).mp (bigA.trans (by linarith only [z]))
  have guard : 1/f≤8*(V:ℝ)^2 := by
    have a : 1/f≤A := by
      dsimp only [f,smallWidth,A]
      rw [one_div_div]
      have p := le_self_pow₀ j1 (by decide : (11:ℕ)≠0)
      nlinarith only [mul_le_mul_of_nonneg_right p kr.le,
        mul_nonneg (pow_nonneg jp.le 11) kr.le]
    exact a.trans (A₀.trans ((le_self_pow₀ Vle (by decide)).trans
      (le_mul_of_one_le_left (sq_nonneg (V:ℝ)) (by norm_num))))
  have pay := spectral q p P Q r qp pp Pp qY PY hQ hr s v hv (1/f) (div_pos zero_lt_one fp) guard
  change (workScale N+rootScale N*Y)/10≤15*log X₀-33*log ((h:ℝ)*(1/f))-15*log (P:ℝ) at pay
  have logs : 15*log X₀-33*log ((h:ℝ)*(1/f))-15*log (P:ℝ)=
      15*log X-33*log ((h:ℝ)/f) := by
    change _=15*log (X₀/(P:ℝ))-33*log ((h:ℝ)/f)
    rw [log_div X₀p.ne' pr.ne',←mul_one_div]
    ring_nf
  rw [logs,←Xeq] at pay
  have price := rowPrice h 1 1 T f f Y R₀ hp hp T0 fp le_rfl f1 Yp.le rfl
    (by simpa only [mul_one_div,Nat.cast_one,one_mul,log_one,mul_zero,sub_zero] using pay)
  obtain ⟨T4,cover,strip,lenp,shape⟩ := mesh N.size k j2 kp c T u (by linarith only [up]) uk
    (by rwa [Xeq]) price.1
  have hN : h≤N := hV.trans MH
  have hs : (h.size:ℝ)≤8*workScale N := by
    have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun z=>by rw [z,zero_mul] at hV;omega))
    have lg := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)<h) hVR
    rw [log_mul m0.ne' Vp.ne'] at lg
    have a := mHi.2.2
    have b := ((div_lt_iff₀ (zero_lt_one.trans_le Wbig)).mp vHi).le
    have c : 1/du idx≤1 := (div_le_iff₀ dp).2 (by rw [one_mul];exact du1)
    change log (M:ℝ)≤(1/du idx+1)*workScale N at a
    change log (V:ℝ)≤1*workScale N at b
    have a' := a.trans (mul_le_mul_of_nonneg_right (show 1/du idx+1≤2 by linarith only [c])
      (zero_le_one.trans Wbig))
    linarith only [lg,logSize hp,a',b,Wbig]
  have ej := euler y h u Y β hp hN uz uu (by linarith only [YL,Hp]) βL β1 βgap
  have zp : 0<z := div_pos (Nat.cast_pos.mpr zNat0) pr
  have xEq : exp (u*Y)=z := by
    have id : u*Y=log z := div_mul_cancel₀ _ Yp.ne'
    rw [id,exp_log zp]
  have dl' : exp (-(9/10:ℝ)*H N)≤d := by
    have rate : LateAuxiliaryWindow.ratio idx R/3+1/1000≤(9/10:ℝ) := by
      linarith only [(ratioBounds late row).2]
    rw [neg_mul]
    exact (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right rate Hp.le))).trans dl₀
  have dn : exp (-H N)≤d := (exp_le_exp.mpr (by linarith only [Hp])).trans dl'
  have g0 : exp (20*H N)≤(g:ℝ) := Nat.le_ceil _
  have gp : 0<(g:ℝ) := (exp_pos _).trans_le g0
  have gl : log (g:ℝ)≤21*H N := by
    have G : (g:ℝ)≤2*exp (20*H N) := by
      have zz := Nat.ceil_lt_add_one (exp_pos (20*H N)).le
      change (g:ℝ)<exp (20*H N)+1 at zz
      have o : 1≤exp (20*H N) := one_le_exp (mul_nonneg (by norm_num) Hp.le)
      linarith only [zz,o]
    have l := log_le_log gp G
    rw [log_mul (by norm_num) (exp_ne_zero _),log_exp] at l
    linarith only [l,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have spare : exp (-H N)/2≤d/8 := by
    have val : exp (-H N)*4≤exp (-(9/10:ℝ)*H N) := by
      rw [mul_comm,←exp_log (by norm_num : (0:ℝ)<4),←exp_add,exp_le_exp]
      linarith only [Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [val,dl']
  refine ⟨T4,cover,strip,?_⟩
  intro i hi x
  obtain ⟨xpos,xLower,xUpper,rlo,rhi,lengthBound⟩ := shape i hi
  rw [Xeq] at xUpper
  have xz : (x:ℝ)≤z := by
    have xx : (((x+len)*P:ℕ):ℝ)≤X₀ := by
      rw [Nat.cast_mul]
      exact (le_div_iff₀ pr).mp xUpper
    have b : (x+len)*P≤⌊X₀⌋₊ := (Nat.le_floor_iff X₀p.le).mpr xx
    have r : (((x+len)*P:ℕ):ℝ)≤(⌊X₀⌋₊:ℝ) := Nat.cast_le.mpr b
    rw [Nat.cast_mul] at r
    exact (Nat.cast_le.mpr (Nat.le_add_right x len) : (x:ℝ)≤((x+len:ℕ):ℝ)).trans ((le_div_iff₀ pr).mpr r)
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xpos
  have lenH : ((x+len:ℕ):ℝ)≤(len:ℝ)*exp (H N) :=
    lengthBound.trans (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp Ap).mp (by linarith only [bigA,Hp])) (Nat.cast_nonneg _))
  have gPrice := tails h x len d hp hs dn lenH
  have rad : (z:ℝ)/x≤A := by
    apply (div_le_iff₀ xr).mpr
    have zX : z≤X := div_le_div_of_nonneg_right (Nat.floor_le X₀p.le) pr.le
    have q := mul_le_mul_of_nonneg_left xLower Ap.le
    have exactPrice : A*(T/4)=16*(k:ℝ)*X := by dsimp only [A];rw [←Xeq];ring
    rw [exactPrice] at q
    exact zX.trans ((le_mul_of_one_le_left Xp.le (by linarith only [k1])).trans q)
  have range (j : ℕ) (hj : j∈h.divisors.filter (SmoothIntervals.smooth y)) (small : j≤g) :
      |log ((z:ℝ)/((x:ℝ)/j))|≤Y*(TiltedPrimeBand.L u)^5 := by
    have j0 : 0<(j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hj).1).1 hp)
    have j1 : (1:ℝ)≤j := Nat.one_le_cast.mpr (Nat.cast_pos.mp j0)
    have le := div_le_self xr.le j1
    rw [abs_of_nonneg (log_nonneg ((one_le_div (div_pos xr j0)).mpr (le.trans xz))),log_div zp.ne'
      (div_pos xr j0).ne',log_div xr.ne' j0.ne']
    have l := log_le_log (div_pos zp xr) rad
    rw [log_div zp.ne' xr.ne'] at l
    have jj := (log_le_log j0 (Nat.cast_le.mpr small)).trans gl
    have room := mul_le_mul_of_nonneg_left five Yp.le
    linarith only [l,bigA,jj,room,YL,Hp]
  have r0 : exp (-(TiltedLimits.eta u))≤(len:ℝ)/x := by
    apply le_trans _ rlo
    rw [exp_neg,one_div]
    exact inv_anti₀ Ap ((log_le_iff_le_exp Ap).mp etaA)
  have loss := price.2.2.2.2 x (by rwa [Xeq])
  have E : PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C h x len≤((len:ℝ)/h)*d/8 := by
    apply loss.trans
    have q := mul_le_mul_of_nonneg_left spare (div_nonneg (Nat.cast_nonneg len : (0:ℝ)≤len) (Nat.cast_nonneg h : (0:ℝ)≤h))
    exact (by ring : ((len:ℝ)/h)*exp (-H N)/2=((len:ℝ)/h)*(exp (-H N)/2)).le.trans
      (q.trans_eq (by ring))
  have xEq' : exp (u*log ((2^e':ℕ):ℝ))=z := xEq
  have take := phase u uGood e' x len h g a wide xpos lenp hp gPrice.1 unit
  simp only [xEq'] at take
  exact take xz βL β1 uY Yu r0 rhi range ej.1 ej.2 gPrice.2.1 gPrice.2.2 E



end LateAuxiliaryLowerWindows
#print axioms LateAuxiliaryLowerWindows.rows
