module

public import LateInternalSpectrum
public import LateInternalCalibration
public import OriginalMainOrdinaryWindows

@[expose] public section

/-! Astra 6.2. Ordinary progression lower counts at the divided radii
of every eligible rounded late main internal box. -/
noncomputable section
namespace LateInternalLowerWindows
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open OriginalMainCalibration OriginalUniformSignedScales OriginalUniformCellGeometry ActualFieldDegree
open PhysicalPointTest SignedPhysicalScore PhysicalGeometricCells FixedContentBand
open FifthOwnRationalPopulation (fieldHeight rootScale workScale scaleTop timeTop workTop)
open OriginalMainOrdinaryWindows
open NativeLateMainSchedule
open NativeLateMainDenominator (outer)
open LateInternalGeometry
open LateInternalEndpoint (outerRange)
open LateInternalAnchors (dividedAnchors)
open scoped Classical BigOperators Topology
set_option maxRecDepth 21000
set_option maxHeartbeats 11000000
set_option linter.hashCommand false

theorem rows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ} (late : 15≤ idx) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b P : ℕ) (t : ℝ),LateInternalProfile.eligible idx N e →
    0<q → q≤2^e → 0<h → h≤fieldHeight N*width idx N e →
    (width idx N e:ℝ)/2≤b → b≤width idx N e → 0≤t → t≤1 →
    0<P → P≤2^e →
    let X₀ := outer idx N q h b t
    let X := X₀/(P:ℝ)
    let T := X/(8*(N.size:ℝ)^11)
    let Y := levelY (cut idx N e)
    let u := log ((⌊X₀⌋₊:ℝ)/P)/Y
    let k := ⌈u⌉₊
    let f := smallWidth N.size k
    let len := PhysicalCentralRows.length ((N.size:ℝ)*(f*T))
    let y := (2^cut idx N e:ℕ)
    let dens := FixedContentBand.dens (cut idx N e) ⌊X₀⌋₊ P
    ∀(c : ℝ) (j : ℕ),j.Coprime h → |c|≤X/2 →
    4≤T ∧ T/64≤((k*len:ℕ):ℝ) ∧ ((k*len:ℕ):ℝ)≤T/32 ∧
    ∀i<k,let x := start c T len i
      ((len:ℝ)/h)*dens/8≤∑m∈ProgressionSieve.progression (x+1) len h j,ScalarPopulations.ordinary y m := by
  obtain ⟨C,C0,phase⟩ := OrdinaryUnitWindowMobius.pricedPhase rh grh
  obtain ⟨u₀,phase⟩ := eventually_atTop.mp phase
  filter_upwards [dividedAnchors late rh 0 le_rfl,outerRange late,LateInternalProfile.actual late,
    saddleScale 20 1 (by norm_num),LateInternalGeometry.reserveReady late,MainInternalPhysicalScale.bounds,overhead,LateInternalSpectrum.margin late,
    LateInternalProfile.integers late,OriginalMainNearScale.rowLengths C C0,
    OriginalMainOrdinaryEulerPrices.prices,OriginalMainOrdinaryTailPrices.prices,
    workTop.eventually_ge_atTop 1000,timeTop.eventually_ge_atTop 1000,
    scaleTop.eventually_ge_atTop (max 1000 (10*u₀))]
    with N anchors radii bounds saddles ready phys overheadBounds spectral ints rowPrice euler tails Wbig Hbig a1
  intro e q h b P t eligible qp qY hp hV bL bU t0 t1 Pp PY X₀ X T Y u k f len y d₀ c j unit center
  have level := bounds e eligible
  let d := d₀
  let V := width idx N e
  let M := fieldHeight N
  let z := (⌊X₀⌋₊:ℝ)/P
  let A := 512*(N.size:ℝ)^11*(k:ℝ)
  let e' := cut idx N e
  let β := SmoothRatios.saddle e' (u*Y)
  let g := OriginalMainOrdinaryTailPrices.cutoff N
  let R₀ := PhysicalPointTest.Request.ordinary (e:=e')
  have pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  have X₀p : 0<X₀ := (radii e q h b t eligible.1 eligible.2 level.1 qp qY hp hV bL bU t0 t1).1
  have Xp : 0<X := div_pos X₀p pr
  obtain ⟨zNat0,_pz,ul,uh,dl₀⟩ := anchors e q h b P t X₀ eligible.1 eligible.2 level.1 qp qY hp hV bL bU t0 t1 Pp PY
    (by rw [rpow_zero,mul_one]; exact div_le_self X₀p.le (by norm_num)) le_rfl
  have x0 : 0≤rootScale N := (by norm_num : (0:ℝ)≤1000).trans ((le_max_left _ _).trans a1)
  have ul' : rootScale N≤10*u := ul
  have uGood : u₀≤u := by
    have x := (le_max_right _ _).trans a1
    linarith only [x,ul']
  have uz : rootScale N/10≤u := by linarith only [ul']
  have uu : u≤3*rootScale N := uh.trans (by linarith only [x0])
  have ⟨j2,kp,uk,fp,f1,Ap,bigA,etaA,five⟩ := overheadBounds u uz uu
  have jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le j2)
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
  have j1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr ((by decide : 1≤2).trans j2)
  have T0 : 0<T := div_pos Xp (mul_pos (by norm_num) (pow_pos jp _))
  have Xeq : 8*(N.size:ℝ)^11*T=X := by dsimp only [T];field_simp [jp.ne']
  have YL : (24/25:ℝ)*H N≤Y := level.2.2.1
  have YH : Y≤workScale N := level.2.2.2.1
  have Hp : 0<H N := (by norm_num : (0:ℝ)<1000).trans_le Hbig
  have Yp : 0<Y := by linarith only [YL,Hp]
  have uLeft : rootScale N≤20*u := by linarith only [uz,x0]
  have ⟨wide,up,uY,Yu,βL,β1,βgap⟩ := saddles e' u uLeft
    (uu.trans (mul_le_mul_of_nonneg_right (by norm_num) x0))
    (by change _≤20*Y;linarith only [YL,Hp])
    (by change Y≤20*workScale N;linarith only [YH,Yp])
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Vle : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have A₀ : A≤V := by
    have low := ready.2.2.2.2.2.1
    have base := baseWidth (k:=idx) (N:=N) (e:=e) eligible.1
    have b0 : 0≤FifthHighBoxes.E (LateInternalGeometry.lower idx N) :=
      mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    have width : (24/25:ℝ)*H N≤log (V:ℝ) := by linarith only [low,base,b0]
    exact (log_le_log_iff Ap Vp).mp (bigA.trans (by linarith only [width,Hp]))
  have guard : 1/f≤8*(V:ℝ)^2 := by
    have a : 1/f≤A := by
      dsimp only [f,smallWidth,A]
      rw [one_div_div]
      have p := le_self_pow₀ j1 (by decide : (11:ℕ)≠0)
      nlinarith only [mul_le_mul_of_nonneg_right p kr.le,
        mul_nonneg (pow_nonneg jp.le 11) kr.le]
    exact a.trans (A₀.trans ((le_self_pow₀ Vle (by decide)).trans
      (le_mul_of_one_le_left (sq_nonneg (V:ℝ)) (by norm_num))))
  have pay := spectral e q h b P t (1/f) eligible.1 eligible.2 level.1 qp qY hp hV bL bU t0 t1 Pp PY
    (div_pos zero_lt_one fp) guard
  rw [←LateInternalProfile.yEq] at pay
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
  have kfit : 1≤2*V^2 := by have v:0<V:=Nat.cast_pos.mp Vp;have z:=Nat.pow_pos (n:=2) v;omega
  have hN : h≤N := (ints e eligible h 1 P hp hV (by decide) kfit Pp PY).1
  have hs : (h.size:ℝ)≤8*workScale N := by
    have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun z=>by
      change h≤M*V at hV
      rw [z,zero_mul] at hV
      omega))
    have lg := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)<h) (by exact_mod_cast hV : (h:ℝ)≤(M:ℝ)*(V:ℝ))
    rw [log_mul m0.ne' Vp.ne'] at lg
    have a : log (M:ℝ)≤(121/100:ℝ)*workScale N := phys.height
    have b : log (V:ℝ)≤(350/1000:ℝ)*workScale N := level.2.2.2.2.2.2.1
    linarith only [lg,logSize hp,a,b,Wbig]
  have ej := euler y h u Y β hp hN uz uu (by linarith only [YL,Hp]) βL β1 βgap
  have zp : 0<z := div_pos (Nat.cast_pos.mpr zNat0) pr
  have xEq : exp (u*Y)=z := by
    have id : u*Y=log z := div_mul_cancel₀ _ Yp.ne'
    rw [id,exp_log zp]
  have dl' : exp (-(9655/10000:ℝ)*H N)≤d := dl₀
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
    have val : exp (-H N)*4≤exp (-(9655/10000:ℝ)*H N) := by
      calc
        _ = exp (-H N+log 4) := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<4)]
        _ ≤ _ := exp_le_exp.mpr (by
          linarith only [Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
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
  have take := phase u uGood e' x len h g j wide xpos lenp hp gPrice.1 unit
  simp only [xEq'] at take
  exact take xz βL β1 uY Yu r0 rhi range ej.1 ej.2 gPrice.2.1 gPrice.2.2 E



end LateInternalLowerWindows
set_option linter.hashCommand false in
#print axioms LateInternalLowerWindows.rows
