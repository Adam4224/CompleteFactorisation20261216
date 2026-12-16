module

public import OriginalMainOrdinaryWindows

@[expose] public section

/-! Astra 6.2. The ordinary unit rows at their actual narrower widths on
every printed main step, followed by the true original scalar mean. -/
noncomputable section
namespace OriginalMainOrdinaryScalarLower

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainOrdinaryWindows OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open OriginalMainLocalCount OriginalSignedRootTape FifthChildAlgebra
open scoped Topology Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem nativeRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (e q h b : ℕ) (θ t c : ℝ) (a : ℕ),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e → a.Coprime h →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let T := X/(8*(N.size:ℝ)^11)
    let Y := logCut N e θ
    let u := log (⌊X⌋₊:ℝ)/Y
    let k := ⌈u⌉₊
    let f := smallWidth N.size k
    let len := PhysicalCentralRows.length ((N.size:ℝ)*(f*T))
    let y : ℕ := 2^next N e θ
    let d := SmoothRatios.Ψ y ⌊X⌋₊/⌊X⌋₊
    |c|≤X/2 →
    4≤T ∧ T/64≤((k*len:ℕ):ℝ) ∧ ((k*len:ℕ):ℝ)≤T/32 ∧
    ∀i<k,let x := start c T len i
      ((len:ℝ)/h)*d/8≤∑m∈ProgressionSieve.progression (x+1) len h a,ScalarPopulations.ordinary y m := by
  obtain ⟨C,C0,phase⟩ := OrdinaryUnitWindowMobius.pricedPhase rh grh
  obtain ⟨u₀,phase⟩ := eventually_atTop.mp phase
  filter_upwards [retained rh 0 le_rfl,outerRange,cutBounds,saddleScale 20 1 (by norm_num),
    overhead,MainInternalRational.boxExcess,MainInternalSpectral.margin,OriginalMainNearScale.rowLengths C C0,
    OriginalMainOrdinaryEulerPrices.prices,OriginalMainOrdinaryTailPrices.prices,
    OriginalMainOrdinaryTailPrices.height,OriginalMainPhysicalVolume.integerSize,
    scaleTop.eventually_ge_atTop (10*u₀),timeTop.eventually_ge_atTop 100,geometry]
    with N reference outer cuts saddles overheadBounds excess spectral rowPrice euler tails height integerSize uBig Hbig geo
  intro e q h b θ t c a elo ehi θp θU ne qp qE hp hV unit bL bU t0 t1 X T Y u k f len y d center
  let z := ⌊X⌋₊
  let A := 512*(N.size:ℝ)^11*(k:ℝ)
  let e' := next N e θ
  let β := SmoothRatios.saddle e' (u*Y)
  let V := internalWidth N e
  let g := OriginalMainOrdinaryTailPrices.cutoff N
  let R := PhysicalPointTest.Request.ordinary (e:=e')
  have ⟨Xp,_,_⟩ := outer e q h b θ t elo ehi θp θU ne qp qE hp hV bL bU t0 t1
  have ref := reference e q h b θ t X elo ehi θp θU ne qp qE hp hV bL bU t0 t1
    (by simp only [rpow_zero,mul_one];linarith only [Xp]) le_rfl
  obtain ⟨z13,ul,uh,dl⟩ := ref
  have uz : rootScale N/10≤u := ul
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
  have Hp : 0<H N := (by norm_num : (0:ℝ)<100).trans_le Hbig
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
  have pay := spectral e q h b 1 θ t (1/f) elo ehi θp ne qp qE hp hV bL bU t0 t1
    (by decide) (Nat.one_le_pow _ _ (by decide)) (div_pos zero_lt_one fp) guard
  change (workScale N+rootScale N*Y)/10≤15*log X-33*log ((h:ℝ)*(1/f))-15*log ((1:ℕ):ℝ) at pay
  rw [←Xeq,Nat.cast_one,log_one,mul_zero,sub_zero] at pay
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
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr ((by decide : 0<13).trans_le z13)
  have xEq : exp (u*Y)=(z:ℝ) := by
    have id : u*Y=log (z:ℝ) := div_mul_cancel₀ _ Yp.ne'
    rw [id,exp_log zp]
  have dl' : exp (-(965/1000:ℝ)*H N)≤d := dl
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
    have val : exp (-H N)*4≤exp (-(965/1000:ℝ)*H N) := by
      rw [mul_comm,←exp_log (by norm_num : (0:ℝ)<4),←exp_add,exp_le_exp]
      linarith only [Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [val,dl']
  refine ⟨T4,cover,strip,?_⟩
  intro i hi x
  obtain ⟨xpos,xLower,xUpper,rlo,rhi,lengthBound⟩ := shape i hi
  rw [Xeq] at xUpper
  have xz : (x:ℝ)≤z := by
    apply Nat.cast_le.mpr
    exact (Nat.le_add_right x len).trans ((Nat.le_floor_iff Xp.le).mpr xUpper)
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xpos
  have lenH : ((x+len:ℕ):ℝ)≤(len:ℝ)*exp (H N) :=
    lengthBound.trans (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp Ap).mp (by linarith only [bigA,Hp])) (Nat.cast_nonneg _))
  have gPrice := tails h x len d hp hs dn lenH
  have rad : (z:ℝ)/x≤A := by
    apply (div_le_iff₀ xr).mpr
    have zX := Nat.floor_le Xp.le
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
  have xEq' : exp (u*log ((2^e':ℕ):ℝ))=(z:ℝ) := xEq
  have take := phase u uGood e' x len h g a wide xpos lenp hp gPrice.1 unit
  simp only [xEq'] at take
  exact take xz βL β1 uY Yu r0 rhi range ej.1 ej.2 gPrice.2.1 gPrice.2.2 E

/-- The ordinary one-point mean on the true printed main root and on
the same completed coefficient tape as every other point. -/
theorem originalAt (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := OriginalMainRootedResidual.printedTheta N e
    ∀A : BaseFamily N n, ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    ∀v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    let f := fieldForm A Q r
    let d := MainInternalPointReference.density N e q Q r θ v
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    OriginalMainScalarObservation.scalarConstant (1/512)*d≤
      finiteMean N.size σ E
        (fun x => ScalarPopulations.ordinary (2^next N e θ) (FifthChildPointCase.value q Q r f v x)) := by
  filter_upwards [nativeRows rh grh,OriginalMainScalarObservation.originalAt rh (1/512) (by norm_num),
    OriginalMainRootedResidual.printedStep,OriginalMainRootedResidual.widthHeight,
    OriginalMainRootedResidual.actualCenter,MainInternalPointReference.point rh,
    MainInternalRational.baseTop.eventually_ge_atTop 3,InputDegreeScale.sizeTop.eventually_ge_atTop 2]
    with N rows lower step heights centers density base3 size
  intro n e q deg elo ehi pr qL qE rough θ A Q hQ r hr s hs v hv f d σ E
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let t := (v.1:ℝ)/v.2
  let B := A Q hQ r hr
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := ShortScorePhysicalWidth.outer N q h v.2 t
  let T := X/(8*(N.size:ℝ)^11)
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qL)
  have vd : PointData q (y N) (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
  let R := FifthChildAnyModulus.scalarRoot f q2 hs vd
  let c := FifthSourceIdealPair.center R
  let G := ScalarPopulations.ordinary (2^next N e θ)
  have ⟨rq,rh,rf,_,_⟩ := OriginalMainScalarObservation.actual f q2 hs vd
  change R.q=(q:ℤ) at rq
  change R.h.natAbs=h at rh
  change R.F=FieldIncidences.evaluation f v at rf
  have s0 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr ((by decide : 1≤2).trans size)
  have Tc : FifthSourceIdealPair.dividedWidth R (FifthSourceIdealPair.scalarWidth n v σ)=T := by
    dsimp only [FifthSourceIdealPair.dividedWidth,FifthSourceIdealPair.scalarWidth,T]
    rw [rq,rh,Int.cast_natCast]
    dsimp only [X,ShortScorePhysicalWidth.outer]
    rw [←deg,show n+2-1=n+1 by omega]
    field_simp [(zero_lt_one.trans_le s0).ne',(Nat.cast_pos.mpr pr.pos : (0:ℝ)<q).ne']
    ring
  have fB : f=B.form := fieldForm_at A hQ hr
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vd).ne'
  have roughF : IsCoprime R.F R.h := by
    change IsCoprime (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v)
    have fb : baseForm 2 f=baseForm 2 B.form := congrArg (baseForm 2) fB
    have parity := FifthSourceUnit.binaryParity f v vd.primitive (by omega) (fb.symm ▸ B.binary)
      (fb.symm ▸ B.monic) (fb.symm ▸ B.degree)
    exact FifthChildPointCase.roughUnit (heights e elo ehi) hQ s vd f rough
      (by rw [fB];exact B.evaluation) parity
  have rtUnit := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit R roughF)
  change R.x₀.natAbs.gcd R.h.natAbs=1 at rtUnit
  rw [rh,Nat.gcd_comm] at rtUnit
  let a := PhysicalCentralRows.residue (reflect c*R.x₀) h
  have reflectS : reflect c=1 ∨ reflect c= -1 := by unfold reflect;split;exact Or.inl rfl;exact Or.inr rfl
  have unit : a.Coprime h := by
    have k := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0) rtUnit rh (reflect c) reflectS
    exact (by simpa only [mul_zero,sub_zero,Nat.mul_one,a] using k : h.Coprime a).symm
  have cent : |c|≤X/2 := by
    change |(R.F:ℝ)/(R.q:ℝ)|≤X/2
    rw [rq,rf,Int.cast_natCast,fB]
    exact centers n q (y N) Q r V B.c B.b s v deg pr.pos hQ hr vd B.anchor B.digits B.bits
  obtain ⟨θp,θU,ne,_⟩ := step e elo ehi
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
  have bU := denominatorLe vd.denominator
  have bound := rows e q h v.2 θ t c a elo ehi θp θU ne pr.pos qE hp (stepBound vd) unit bL bU t0
    (t1.trans (by norm_num)) cent
  have d0 : 0≤d := (exp_pos _).le.trans (density e q θ elo ehi θp θU ne pr.pos qE Q hQ r hr s v hv)
  let u := log (⌊X⌋₊:ℝ)/logCut N e θ
  let k := ⌈u⌉₊
  let f₀ := smallWidth N.size k
  let len := PhysicalCentralRows.length ((N.size:ℝ)*(f₀*T))
  have check := lowerFromRows R.x₀ h k len hp c T d G
    (fun m => (PhysicalSignedPhase.Test.unit (.ordinary (y:=2^next N e θ)) m).1)
    bound.1 d0 bound.2.2.1 bound.2.1 bound.2.2.2
  have scalar := lower n e q deg elo ehi pr qL qE Q hQ r hr s hs f v hv q2
  apply scalar
  change _≤∑i∈GaussianSlice.window _ _ R.x₀ c 4,G (PhysicalCentralRows.physical R.x₀ _ i).natAbs
  rw [Tc,rh]
  exact check

/-- The actual normalized ordinary count in every printed internal main
box. All admitted root marks retain their original finite tape weights. -/
theorem normalizedMean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := OriginalMainRootedResidual.printedTheta N e
    ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (A : BaseFamily N n),
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let f := fieldForm A
    let count := fun Q r s (x : Fin (n+2)→ℤ) => ∑v∈childBox q (y N) (M N) V Q r s,
      ScalarPopulations.ordinary (2^next N e θ) (FifthChildPointCase.value q Q r (f Q r) v x)
    let u := FifthIncomingPublic.originalSampler N large sp
    let M₀ := FifthIncomingPublic.markedMean u (M N) f (fun _ _ (_ : ZMod q) _ => 1)
    let EZ := FifthIncomingPublic.markedMean u (M N) f
      (fun Q r s xs => count Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    1/8≤M₀ ∧ M₀≤3 ∧
      (OriginalMainScalarObservation.scalarConstant (1/512)/48)*m*exp (-(965/1000:ℝ)*H N)≤EZ/M₀ := by
  let c := OriginalMainScalarObservation.scalarConstant (1/512)
  have cp : 0<c := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  filter_upwards [originalAt rh grh,OriginalMainMeanNormalization.lowerGivenScalar rh grh c cp] with N point mean
  intro n e q deg elo ehi pr qL qE rough θ large sp A V _m f count u _M₀ _EZ
  apply mean n e q deg elo ehi pr qL qE large sp f
  intro Q hQ r hr s hs _ v hv
  with_reducible exact point n e q deg elo ehi pr qL qE rough A Q hQ r hr s hs v hv

end OriginalMainOrdinaryScalarLower

#print axioms OriginalMainOrdinaryScalarLower.nativeRows

#print axioms OriginalMainOrdinaryScalarLower.originalAt

#print axioms OriginalMainOrdinaryScalarLower.normalizedMean
