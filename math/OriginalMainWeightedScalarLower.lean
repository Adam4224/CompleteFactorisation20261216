module

public import OriginalMainOrdinaryScalarLower

@[expose] public section

/-! Astra 6.2. Physical ordinary rows after dividing by each individual
parent in a complete weighted octave. -/
noncomputable section
namespace OriginalMainWeightedScalarLower

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainOrdinaryWindows OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open scoped Topology Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem dividedRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (e q h b p : ℕ) (θ t c : ℝ) (a : ℕ),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e → a.Coprime h →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    0<p → p≤2^e →
    let X₀ := ShortScorePhysicalWidth.outer N q h b t
    let X := X₀/(p:ℝ)
    let T := X/(8*(N.size:ℝ)^11)
    let Y := logCut N e θ
    let u := log ((⌊X₀⌋₊:ℝ)/p)/Y
    let k := ⌈u⌉₊
    let f := smallWidth N.size k
    let len := PhysicalCentralRows.length ((N.size:ℝ)*(f*T))
    let y : ℕ := 2^next N e θ
    let d := FixedContentBand.dens (next N e θ) ⌊X₀⌋₊ p
    |c|≤X/2 →
    4≤T ∧ T/64≤((k*len:ℕ):ℝ) ∧ ((k*len:ℕ):ℝ)≤T/32 ∧
    ∀i<k,let x := start c T len i
      ((len:ℝ)/h)*d/8≤∑m∈ProgressionSieve.progression (x+1) len h a,ScalarPopulations.ordinary y m := by
  obtain ⟨C,C0,phase⟩ := OrdinaryUnitWindowMobius.pricedPhase rh grh
  obtain ⟨u₀,phase⟩ := eventually_atTop.mp phase
  filter_upwards [OriginalMainCalibration.dividedAnchors rh 0 le_rfl,outerRange,cutBounds,saddleScale 20 1 (by norm_num),
    overhead,MainInternalRational.boxExcess,MainInternalSpectral.margin,OriginalMainNearScale.rowLengths C C0,
    OriginalMainOrdinaryEulerPrices.prices,OriginalMainOrdinaryTailPrices.prices,
    OriginalMainOrdinaryTailPrices.height,OriginalMainPhysicalVolume.integerSize,
    scaleTop.eventually_ge_atTop (10*u₀),timeTop.eventually_ge_atTop 120,geometry]
    with N reference outer cuts saddles overheadBounds excess spectral rowPrice euler tails height integerSize uBig Hbig geo
  intro e q h b p θ t c a elo ehi θp θU ne qp qE hp hV unit bL bU t0 t1 pp pY X₀ X T Y u k f len y d center
  let z := (⌊X₀⌋₊:ℝ)/p
  let A := 512*(N.size:ℝ)^11*(k:ℝ)
  let e' := next N e θ
  let β := SmoothRatios.saddle e' (u*Y)
  let V := internalWidth N e
  let g := OriginalMainOrdinaryTailPrices.cutoff N
  let R := PhysicalPointTest.Request.ordinary (e:=e')
  have ⟨X₀p,_,_⟩ := outer e q h b θ t elo ehi θp θU ne qp qE hp hV bL bU t0 t1
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have Xp : 0<X := div_pos X₀p pr
  have ref := reference e q h b p θ t X₀ elo ehi θp θU ne qp qE hp hV bL bU t0 t1 pp pY
    (by simp only [rpow_zero,mul_one];linarith only [X₀p]) le_rfl
  obtain ⟨zNat0,_pz,ul,uh,dl⟩ := ref
  have uz : rootScale N/10≤u := (div_le_iff₀ (by norm_num : (0:ℝ)<10)).mpr (by
    change rootScale N≤10*u at ul
    linarith only [ul])
  have x0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have uu : u≤3*rootScale N := uh.trans (mul_le_mul_of_nonneg_right (by norm_num) x0)
  have ⟨j2,kp,uk,fp,f1,Ap,bigA,etaA,five⟩ := overheadBounds u uz uu
  have jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le j2)
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
  have j1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr ((by decide : 1≤2).trans j2)
  have T0 : 0<T := div_pos Xp (mul_pos (by norm_num) (pow_pos jp _))
  have Xeq : 8*(N.size:ℝ)^11*T=X := by dsimp only [T];field_simp [jp.ne']
  have ⟨YL,YH,_⟩ := cuts e θ θp ne ehi
  have Hp : 0<H N := (by norm_num : (0:ℝ)<120).trans_le Hbig
  change (24/25:ℝ)*H N≤Y at YL
  change Y≤workScale N at YH
  have Yp : 0<Y := by linarith only [YL,Hp]
  have uLeft : rootScale N≤20*u := by linarith only [uz,x0]
  have ⟨wide,up,uY,Yu,βL,β1,βgap⟩ := saddles e' u uLeft
    (uu.trans (mul_le_mul_of_nonneg_right (by norm_num) x0))
    (by change _≤20*Y;linarith only [YL,Hp])
    (by change Y≤20*workScale N;linarith only [YH,Yp])
  have uGood : u₀≤u := by linarith only [uz,uBig]
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((Nat.pow_pos (by decide) : 0<2^baseBits N).trans_le (widthRange elo ehi).1)
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have guard : 1/f≤8*(V:ℝ)^2/q := by
    have a : 1/f≤A := by
      dsimp only [f,smallWidth,A]
      rw [one_div_div]
      have p := le_self_pow₀ j1 (by decide : (11:ℕ)≠0)
      nlinarith only [mul_le_mul_of_nonneg_right p kr.le,
        mul_nonneg (pow_nonneg jp.le 11) kr.le]
    have z := excess e q qp qE
    change (979/1000:ℝ)*H N≤2*log (V:ℝ)-log (q:ℝ) at z
    have p : A≤(V:ℝ)^2/q := by
      apply (log_le_log_iff Ap (div_pos (sq_pos_of_pos Vp) qr)).mp
      rw [log_div (pow_ne_zero _ Vp.ne') qr.ne',log_pow,Nat.cast_ofNat]
      linarith only [bigA,z,Hp]
    have upper : (V:ℝ)^2/q≤8*((V:ℝ)^2/q) :=
      le_mul_of_one_le_left (div_nonneg (sq_nonneg _) qr.le) (by norm_num : (1:ℝ)≤8)
    exact a.trans (p.trans (upper.trans_eq (by ring)))
  have pay := spectral e q h b p θ t (1/f) elo ehi θp ne qp qE hp hV bL bU t0 t1
    pp pY (div_pos zero_lt_one fp) guard
  change (workScale N+rootScale N*Y)/10≤15*log X₀-33*log ((h:ℝ)*(1/f))-15*log (p:ℝ) at pay
  have logs : 15*log X₀-33*log ((h:ℝ)*(1/f))-15*log (p:ℝ)=
      15*log X-33*log ((h:ℝ)/f) := by
    have logX : log X = log X₀ - log (p:ℝ) :=
      log_div X₀p.ne' pr.ne'
    rw [mul_one_div, logX]
    ring
  rw [logs,←Xeq] at pay
  have price := rowPrice h 1 1 T f f Y R hp hp T0 fp le_rfl f1 Yp.le rfl
    (by simpa only [mul_one_div,Nat.cast_one,log_one,mul_zero,sub_zero] using pay)
  obtain ⟨T4,cover,strip,lenp,shape⟩ := mesh N.size k j2 kp c T u (by linarith only [up]) uk
    (by rwa [Xeq]) price.1
  have hN : h≤N := by
    have v0 : 0<V := Nat.cast_pos.mp Vp
    have p : 1≤2*V^2 := by
      have s := Nat.pow_pos (n:=2) v0
      omega
    exact (integerSize e h 1 θ elo ehi θp θU ne hp hV (by decide) p).1
  have hs : (h.size:ℝ)≤8*workScale N := height e h elo ehi hp hV
  have ej := euler y h u Y β hp hN uz uu (by linarith only [YL,Hp]) βL β1 βgap
  have zp : 0<z := div_pos (Nat.cast_pos.mpr zNat0) pr
  have xEq : exp (u*Y)=z := by
    have id : u*Y=log z := div_mul_cancel₀ _ Yp.ne'
    rw [id,exp_log zp]
  have dl' : exp (-(966/1000:ℝ)*H N)≤d := dl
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
    have val : exp (-H N)*4≤exp (-(966/1000:ℝ)*H N) := by
      rw [mul_comm,←exp_log (by norm_num : (0:ℝ)<4),←exp_add,exp_le_exp]
      linarith only [Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [val,dl']
  refine ⟨T4,cover,strip,?_⟩
  intro i hi x
  obtain ⟨xpos,xLower,xUpper,rlo,rhi,lengthBound⟩ := shape i hi
  rw [Xeq] at xUpper
  have xz : (x:ℝ)≤z := by
    have xx : (((x+len)*p:ℕ):ℝ)≤X₀ := by
      rw [Nat.cast_mul]
      exact (le_div_iff₀ pr).mp xUpper
    have b : (x+len)*p≤⌊X₀⌋₊ := (Nat.le_floor_iff X₀p.le).mpr xx
    have r : (((x+len)*p:ℕ):ℝ)≤(⌊X₀⌋₊:ℝ) := Nat.cast_le.mpr b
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

end OriginalMainWeightedScalarLower

#print axioms OriginalMainWeightedScalarLower.dividedRows
