module

public import OriginalMainNearScale

@[expose] public section

/-! Astra 6.2. Central positive Gaussian row for the actual main-field
axes, with the sine scale before any angular separation. -/
noncomputable section
namespace OriginalMainNearGeometry

open Filter Real Finset IntegerInputScales FifthWindowCase MainInternalRational FifthIncomingNormalization
open MainInternalPhysicalEndpoint OriginalMainCalibration OriginalMainNearScale
open FifthOwnRationalPopulation (rootScale workScale)
open PhysicalCentralRows PhysicalPointTest GaussianPair GaussianMarginals GaussianFibres
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open scoped Topology Classical BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem setup (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (T₀ C ω : ℝ) (P₀ : ℕ)
    (C0 : 0≤C) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b k : ℕ) (θ t T τ f : ℝ) (o : Mode e (next N e θ) ω ω0),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    0<k → k≤2*(internalWidth N e)^2 → 0<T → 0<τ → τ≤f → f≤1 →
    (k:ℝ)/τ≤8*(internalWidth N e:ℝ)^2/q →
    let R := (N.size:ℝ)
    let X := 8*R^11*T
    X=ShortScorePhysicalWidth.outer N q h b t →
    ∀(Z : Mesh) (c : ℝ) (u h₀ j : ℤ),
    Z.width=f*T → Z.step=((h*k:ℕ):ℝ) → h₀.natAbs=h → h.Coprime u.natAbs →
    |c|≤X/2+R*T →
    let d := ref o.ask ⌊X⌋₊ h
    64≤next N e θ ∧ exp (-H N)≤d ∧
    Nonempty (AllAngleGaussianField.Setup o.ask T₀ C P₀ h k (u-h₀*j) Z c R
      (FifthSourcePositiveRows.allowance R ((D N)^(300000:ℝ)) d)) := by
  filter_upwards [capAtOuter rh grh T₀ ω P₀ ω0,rowLengths C C0,angleBudget,cutBounds,
    MainInternalSpectral.margin,OriginalMainPhysicalVolume.integerSize,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2,geometry] with N cap width angle cut spectral integers big geo
  intro e q h b k θ t T τ f o elo ehi θp θhi nextLe qp qY hp hV bL bU t0 t1 kp kV Tp τp τf f1 angular
    R X Xeq Z c u h₀ j ZW Zstep hEq unit center d
  let e' := next N e θ
  let Y := logCut N e θ
  let y : ℕ := 2^e'
  let S := f*T
  let p := PhysicalProgressionMargin.parent (test o.ask)
  let ξ := (k:ℝ)/τ
  let G := 16*R^11*(y:ℝ)*ξ
  let len := length (R*S)
  have ⟨hN,kN,lk⟩ := integers e h k θ elo ehi θp θhi nextLe hp hV kp kV
  have ⟨K,z,split,cop,supported⟩ := PhysicalPhases.split h k kp
  have Kp : 0<K := Nat.pos_of_ne_zero (fun h => kp.ne' (by simpa [h] using split))
  have Kk : K≤k := Nat.le_of_dvd kp ⟨z,split⟩
  have hm := Nat.mul_pos hp kp
  have hmK : K≤h*k := Kk.trans (Nat.le_mul_of_pos_left k hp)
  have fp := τp.trans_le τf
  have ξp : 0<ξ := div_pos (Nat.cast_pos.mpr kp) τp
  have Sp : 0<S := mul_pos fp Tp
  have R2 : 2≤R := Nat.cast_le.mpr big
  have Rp := (by norm_num : (0:ℝ)<2).trans_le R2
  have Xp : 0<X := mul_pos (mul_pos (by norm_num) (pow_pos Rp 11)) Tp
  have ST : S≤T := mul_le_of_le_one_left Tp.le f1
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) H0).trans (cut e θ θp nextLe ehi).1
  have pay := spectral e q h b p θ t ξ elo ehi θp nextLe qp qY hp hV bL bU t0 t1
    o.spectralParent.1 o.spectralParent.2 ξp angular
  rw [←Xeq] at pay
  change _≤15*log X-33*log ((h:ℝ)*((k:ℝ)/τ))-15*log (p:ℝ) at pay
  rw [←mul_div_assoc,←Nat.cast_mul] at pay
  obtain ⟨one,wide,_,long,discrepancy⟩ := width (h*k) p K T τ f Y o.ask hm hmK Tp τp τf f1 Y0 rfl pay
  obtain ⟨Gp,Glog⟩ := angle e q θ ξ ehi θp θhi nextLe qp ξp angular
  have Klog := (log_le_log (Nat.cast_pos.mpr Kp) (Nat.cast_le.mpr Kk)).trans lk
  obtain ⟨bits,X13,dL,ready,ceiling⟩ := cap e q h b K len θ t G o elo ehi θp θhi nextLe qp qY hp hV hN
    Kp (Kk.trans kN) bL bU t0 t1 Gp Glog Klog long
  rw [←Xeq] at X13 dL ready ceiling
  have X0 : 0<⌊X⌋₊ := (by decide : 0<(13:ℕ)).trans_le X13
  have Slen : S≤(len:ℝ) := by
    have a := Nat.le_ceil (2*(R*S))
    have b := mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ)≤2).trans R2) Sp.le
    change S≤((⌈2*(R*S)⌉₊+2:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [a,b,Sp.le]
  have y0 : 0≤(y:ℝ) := Nat.cast_nonneg _
  have budget : 2*(⌊X⌋₊:ℝ)*(y:ℝ)*(K:ℝ)/len≤G := by
    have kK : (K:ℝ)/f≤ξ := by
      calc
        _≤(k:ℝ)/f := div_le_div_of_nonneg_right (Nat.cast_le.mpr Kk) fp.le
        _≤_ := div_le_div_of_nonneg_left (Nat.cast_nonneg k) τp τf
    have first := Nat.floor_le Xp.le
    have both := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ)≤2)) y0) (Nat.cast_nonneg K)
    apply (div_le_div_of_nonneg_right both (Nat.cast_nonneg len)).trans
    apply (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Xp.le) y0) (Nat.cast_nonneg K)) Sp Slen).trans
    have eq : 2*X*(y:ℝ)*(K:ℝ)/S=16*R^11*(y:ℝ)*((K:ℝ)/f) := by
      dsimp only [S,X]
      field_simp [Tp.ne',fp.ne']
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left kK (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Rp.le _)) y0)
  have radius : X≤(⌊X⌋₊:ℝ)+1 := (Nat.lt_floor_add_one X).le
  obtain ⟨fit,lo,hi⟩ := FifthSourcePositiveRows.centralFit R2 Sp ST X13 radius
    (center.trans (add_le_add_left (div_le_div_of_nonneg_right radius (by norm_num)) (R*T)))
  have pay₁ := discrepancy (start c (R*S)) ((Nat.cast_le.mpr lo).trans (Nat.floor_le Xp.le))
  have pay₂ := discrepancy (start (-c) (R*S)) ((Nat.cast_le.mpr hi).trans (Nat.floor_le Xp.le))
  have d0 := (exp_pos _).le.trans dL
  have x := mul_le_mul_of_nonneg_left dL (div_nonneg (Nat.cast_nonneg len) (Nat.cast_nonneg (h*k)))
  have y₁ := pay₁.trans (div_le_div_of_nonneg_right x (by norm_num : (0:ℝ)≤2))
  have y₂ := pay₂.trans (div_le_div_of_nonneg_right x (by norm_num : (0:ℝ)≤2))
  have price := centralPrice o.ask C R S c G _ d ((D N)^(300000:ℝ)) Rp.le one d0
    (rpow_nonneg (zero_le_one.trans geo.1) _) hp kp ceiling wide y₁ y₂
  refine ⟨bits,dL,⟨
    { K := K, b := z, X := ⌊X⌋₊, G := G,
      γ := OriginalUniformSignedScales.tilt e' (FixedContentBand.index e' ⌊X⌋₊ o.edge), hp := hp, kp := Kp, mp := hm,
      split := split, cop := cop, supported := supported, size := ?_, positive := X0, fits := ?_,
      budget := ?_, parameters := ?_, unit := FifthSourcePositiveRows.residueUnit hp kp unit hEq,
      price := ?_ }⟩⟩
  · rw [ZW];exact wide
  · rw [ZW];exact fit
  · rw [ZW];exact budget
  · rw [ZW];exact ready
  · rw [GaussianPair.Mesh.scale,ZW,Zstep]
    exact price

/-- The central rows control the original positive pair law even when
the slopes are closer than one cell of the printed angle grid. -/
theorem positivePair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(g : Geometry) (n e : ℕ) (root : Root g n) (a : Input g n root) (θ : ℝ),
    n+2=mainDegree N → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) → g.width=(internalWidth N e:ℝ) →
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → root.q.natAbs≤2^e →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (internalWidth N e:ℝ)/2≤(g.b:ℝ) → (internalWidth N e:ℝ)/2≤(g.B:ℝ) →
    a.h.natAbs≤M N*internalWidth N e → a.h'.natAbs≤M N*internalWidth N e →
    let s := (g.a:ℝ)/g.b; let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 →
    let j := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a j; let y := Y g n root a j
    let A := 8*(N.size:ℝ)^11*x.width; let A' := 8*(N.size:ℝ)^11*y.width
    |x.center|≤A/2 → |y.center|≤A'/2 →
    ∀o o' : Mode e (next N e θ) ω ω0,
    let d := ref o.ask ⌊A⌋₊ a.h.natAbs; let d' := ref o'.ask ⌊A'⌋₊ a.h'.natAbs
    let P := (D N)^(300000:ℝ)
    let R := (N.size:ℝ)
    let U := (2*R+3)*(5*P+1)+1
    exp (-H N)≤d ∧ exp (-H N)≤d' ∧
      |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a (test o.ask).read (test o'.ask).read)|≤8*(U^2+2)*d*d' ∧
      |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a (test o.ask).read (fun _ => 1))|≤8*(U*(2*R+3)+2)*d := by
  obtain ⟨T₀,C,P₀,C0,central⟩ := AllAngleGaussianField.central rh grh
  filter_upwards [setup rh grh T₀ C ω P₀ C0 ω0,OriginalUniformGaussianEnvelope.axis (1/10) 256 (by norm_num) (by norm_num),
    MainInternalSpectral.margin,cutBounds,FifthRetainedPair.gaussianDebtsNarrow,FifthChildAlgebra.actualRanges,geometry]
    with N rows geom spectral cuts tail ranges geo
  intro g n e root a θ dg σ box lo hi θp θU ne qY ux uy bL b'L hV h'V s t s0 s1 t0 t1 j x y A A' xc yc o o' d d' P R U
  let q := root.q.natAbs
  let h := a.h.natAbs
  let h' := a.h'.natAbs
  let k := root.k.natAbs
  let V := internalWidth N e
  let τ := sinAngle g n
  have hp := Int.natAbs_pos.mpr a.hpos.ne'
  have h'p := Int.natAbs_pos.mpr a.h'pos.ne'
  have qp := Int.natAbs_pos.mpr root.qpos.ne'
  have kp := Int.natAbs_pos.mpr (kNonzero g n root)
  have sU := s1.trans (by norm_num : (11/12:ℝ)≤1)
  have tU := t1.trans (by norm_num : (11/12:ℝ)≤1)
  have sabs : |s|≤11/12 := by rwa [abs_of_nonneg s0]
  have tabs : |t|≤11/12 := by rwa [abs_of_nonneg t0]
  obtain ⟨τp,sumτ⟩ := PhysicalPairOmission.angles g n
  have τ1 : τ≤1 := by change sinAngle g n≤1;nlinarith only [sumτ,τp,sq_nonneg (corr g n)]
  have corr1 : |corr g n|≤1 := by rw [abs_le];constructor <;> nlinarith only [sumτ,sq_nonneg (sinAngle g n)]
  have angular : (k:ℝ)/τ≤8*(V:ℝ)^2/q := by
    simpa only [Nat.cast_one,mul_one,one_mul,div_eq_mul_inv] using
      OriginalUniformCellGeometry.periodAngle g n root a 1 (V:ℝ) box.le sabs tabs
  have det := FifthChildAlgebra.fullDeterminantSize g n root V box.le
  have kV : k≤2*V^2 := (Nat.le_mul_of_pos_left k qp).trans det
  have v₁ : (V:ℝ)/2≤g.b.natAbs := by rw [FifthSourcePositiveRows.absCast a.bpos];exact bL
  have v₂ : (V:ℝ)/2≤g.B.natAbs := by rw [FifthSourcePositiveRows.absCast a.Bpos];exact b'L
  have u₁ : g.b.natAbs≤V := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤V by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bb)
  have u₂ : g.B.natAbs≤V := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤V by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bB)
  obtain ⟨eX,mX⟩ := ShortScorePhysicalWidth.leftAxisRadius N n g root a j dg σ
  obtain ⟨eY,mY⟩ := FifthSourcePositiveRows.rightAxisRadius N n g root a j dg σ
  have ξp : 0<(k:ℝ)/τ := div_pos (Nat.cast_pos.mpr kp) τp
  have p₁ := spectral e q h g.b.natAbs _ θ s ((k:ℝ)/τ) lo hi θp ne qp qY hp hV v₁ u₁ s0 sU
    o.spectralParent.1 o.spectralParent.2 ξp angular
  have p₂ := spectral e q h' g.B.natAbs _ θ t ((k:ℝ)/τ) lo hi θp ne qp qY h'p h'V v₂ u₂ t0 tU
    o'.spectralParent.1 o'.spectralParent.2 ξp angular
  rw [eX,←mul_div_assoc,←Nat.cast_mul] at p₁
  rw [eY,←mul_div_assoc,←Nat.cast_mul] at p₂
  let dY := OriginalUniformSignedScales.levelY (next N e θ)
  let W := ShortDescent.work N
  have a1 : (W+(D N)^(1/3:ℝ)*dY)/10 ≤ 15*log A-33*log (((h*k:ℕ):ℝ)/τ)-
      15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := p₁
  have a2 : (W+(D N)^(1/3:ℝ)*dY)/10 ≤ 15*log A'-33*log (((h'*k:ℕ):ℝ)/τ)-
      15*log (PhysicalProgressionMargin.parent (test o'.ask):ℝ) := p₂
  have Ylo := (cuts e θ θp ne hi).1
  have gx := geom (next N e θ) (h*k) (PhysicalProgressionMargin.parent (test o.ask)) x.width τ
    (mul_pos hp kp) o.spectralParent.1 x.wp τp τ1 Ylo
    (by change (1/10:ℝ)*(W+(D N)^(1/3:ℝ)*dY)≤15*log A-33*log (((h*k:ℕ):ℝ)/τ)-
      15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ);linarith only [a1])
  have gy := geom (next N e θ) (h'*k) (PhysicalProgressionMargin.parent (test o'.ask)) y.width τ
    (mul_pos h'p kp) o'.spectralParent.1 y.wp τp τ1 Ylo
    (by change (1/10:ℝ)*(W+(D N)^(1/3:ℝ)*dY)≤15*log A'-33*log (((h'*k:ℕ):ℝ)/τ)-
      15*log (PhysicalProgressionMargin.parent (test o'.ask):ℝ);linarith only [a2])
  have ax : thetaError (1*x.width/x.step)≤1/2 := mX.symm ▸ gx.2.2.1
  have ay : thetaError (τ*y.width/y.step)≤1/2 := mY.symm ▸ gy.2.2.2.1
  have R0 : 0≤R := Nat.cast_nonneg _
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  let L := FifthSourcePositiveRows.allowance R P d
  let L' := FifthSourcePositiveRows.allowance R P d'
  have outer (j : Fin root.k.natAbs) :
      AllAngleGaussianField.Setup o.ask T₀ C P₀ h k (a.x-a.h*(j.val:ℤ))
        ((X g n root a j).mesh 1 zero_lt_one ax) (X g n root a j).center R L := by
    have cx : |(X g n root a j).center|≤A/2+R*x.width := by
      change |x.center|≤_
      exact xc.trans (le_add_of_nonneg_right (mul_nonneg R0 x.wp.le))
    exact Classical.choice (rows e q h g.b.natAbs k θ s x.width τ 1 o lo hi θp θU ne qp qY hp hV v₁ u₁ s0 sU
      kp kV x.wp τp τ1 le_rfl angular eX.symm ((X g n root a j).mesh 1 zero_lt_one ax) (X g n root a j).center
      a.x a.h j.val rfl mX rfl ux cx).2.2
  have inner (j : Fin root.k.natAbs) (i : ℤ)
      (iMem : i∈((X g n root a j).mesh 1 zero_lt_one ax).central (X g n root a j).center R) :
      AllAngleGaussianField.Setup o'.ask T₀ C P₀ h' k (a.y-a.h'*(slopePower g n*(j.val:ℤ)))
        ((Y g n root a j).mesh τ τp ay)
        (centre (X g n root a j) (Y g n root a j) (corr g n) i) R L' := by
    have b := FifthSourcePositiveRows.centreOfMember (X g n root a j) (Y g n root a j) i corr1 ax iMem
    change _≤|y.center|+R*y.width at b
    have cy : |centre (X g n root a j) (Y g n root a j) (corr g n) i|≤A'/2+R*y.width := by
      linarith only [b,yc]
    exact Classical.choice (rows e q h' g.B.natAbs k θ t y.width τ τ o' lo hi θp θU ne qp qY h'p h'V v₂ u₂ t0 tU
      kp kV y.wp τp le_rfl τ1 angular eY.symm ((Y g n root a j).mesh τ τp ay)
      (centre (X g n root a j) (Y g n root a j) (corr g n) i)
      a.y a.h' (slopePower g n*j.val) rfl mY rfl uy cy).2.2
  have one := rows e q h g.b.natAbs k θ s x.width τ 1 o lo hi θp θU ne qp qY hp hV v₁ u₁ s0 sU
    kp kV x.wp τp τ1 le_rfl angular eX.symm (x.mesh 1 zero_lt_one ax) x.center a.x a.h j.val rfl mX rfl ux
    (xc.trans (le_add_of_nonneg_right (mul_nonneg R0 x.wp.le)))
  have two := rows e q h' g.B.natAbs k θ t y.width τ τ o' lo hi θp θU ne qp qY h'p h'V v₂ u₂ t0 tU
    kp kV y.wp τp le_rfl τ1 angular eY.symm (y.mesh τ τp ay) y.center a.y a.h' j.val rfl mY rfl uy
    (yc.trans (le_add_of_nonneg_right (mul_nonneg R0 y.wp.le)))
  have d0 := (exp_pos _).le.trans one.2.1
  have d'0 := (exp_pos _).le.trans two.2.1
  have P0' : 0≤P := rpow_nonneg (zero_le_one.trans geo.1) _
  have A0 : 0≤(2*R+3)*(5*P+1) := mul_nonneg (by linarith only [R0]) (by linarith only [P0'])
  have out (j : Fin root.k.natAbs) := central _ _ _ _ _ _ _ _ _ one.1 (outer j)
    (fun i => (PhysicalCellCover.position g n root a (j,i,0)).1)
  have inn (j : Fin root.k.natAbs) (i : ℤ) (iMem : i∈((X g n root a j).mesh 1 zero_lt_one ax).central (X g n root a j).center R) :=
    central _ _ _ _ _ _ _ _ _ two.1 (inner j i iMem) (fun z => (PhysicalCellCover.position g n root a (j,0,z)).2)
  have raw := PhysicalPositiveLaw.fromCentral g n root a (test o.ask).read (test o'.ask).read
    (test o.ask).unit (test o'.ask).unit R0 (mul_nonneg A0 d0) (mul_nonneg A0 d'0) ax ay out inn
  have rowConst (v : Mesh) (c : ℝ) : (∑ _i∈v.central c R,(1:ℝ))≤v.scale*(2*R+2) := by
    have q : GaussianFibres.gaussian v.width 0=1 := by simp [GaussianFibres.gaussian]
    have q' : v.w v.origin 0=1 := by
      change GaussianFibres.gaussian v.width (v.origin+v.step*(0:ℤ)-v.origin)=1
      simpa only [Int.cast_zero,mul_zero,add_zero,sub_self] using q
    have z := ((v.bounds v.origin).1).le_tsum (0:ℤ) (fun i _ => (v.w_pos v.origin i).le)
    rw [q'] at z
    have flat := z.trans (v.bounds v.origin).2.2
    have h := GaussianProxyMoment.windowCard v.step_pos v.width_pos R0 (a:=v.origin) (c:=c)
    simp only [sum_const,nsmul_eq_mul,mul_one]
    change ((v.central c R).card:ℝ)≤_
    apply h.trans
    change 1≤2*(v.width/v.step) at flat
    change 1+2*R*v.width/v.step≤(v.width/v.step)*(2*R+2)
    rw [mul_div_assoc]
    linarith only [flat]
  have marg := PhysicalPositiveLaw.fromCentral g n root a (test o.ask).read (fun _ => 1)
    (test o.ask).unit (fun _ => ⟨zero_le_one,le_rfl⟩) R0 (mul_nonneg A0 d0)
    (show 0≤2*R+2 by linarith only [R0]) ax ay out (fun j i _ => rowConst _ _)
  have VU : g.width≤(parentV N:ℝ) := box.trans_le (Nat.cast_le.mpr ((widthRange lo hi).2.trans ranges.widthHigh))
  obtain ⟨far,dist⟩ := tail g n dg VU σ
  have Hg : 0≤FifthRadialDensity.stripDebt N := by
    change 0≤4096*H N+80*(D N)^(13/100:ℝ)
    linarith only [H0,rpow_nonneg (zero_le_one.trans geo.1) (13/100:ℝ)]
  have split : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-H N) := exp_le_exp.mpr (by linarith only [Hg])
  have prod : exp (-(FifthRadialDensity.stripDebt N+H N))≤d*d' := by
    have paid := mul_le_mul one.2.1 two.2.1 (exp_pos _).le d0
    rw [←exp_add] at paid
    refine (exp_le_exp.mpr ?_).trans paid
    change -(4096*H N+80*(D N)^(13/100:ℝ)+H N)≤_
    linarith only [H0,rpow_nonneg (zero_le_one.trans geo.1) (13/100:ℝ)]
  let tailR := GaussianSlice.tail R
  have t0' : 0≤tailR := (exp_pos _).le
  have l₁ : 4*tailR≤d := by change 64*tailR≤_ at far;linarith only [far,split,one.2.1,t0']
  have l₂ : 4*tailR≤d' := by change 64*tailR≤_ at far;linarith only [far,split,two.2.1,t0']
  have l₃ : 8*tailR≤2*(d*d') := by change 64*tailR≤_ at far;linarith only [far,prod,t0']
  have qdist : (1+err g)^n/(1-err g)^n≤2 := by
    have z := split.trans (exp_le_one_iff.mpr (neg_nonpos.mpr H0))
    linarith only [dist,z]
  have a₁ : L+4*tailR≤U*d := by dsimp only [L,U,FifthSourcePositiveRows.allowance];nlinarith only [l₁]
  have a₂ : L'+4*tailR≤U*d' := by dsimp only [L',U,FifthSourcePositiveRows.allowance];nlinarith only [l₂]
  have c₁ := mul_le_mul a₁ a₂ (add_nonneg (mul_nonneg A0 d'0) (mul_nonneg (by norm_num) t0'))
    (mul_nonneg (by dsimp only [U];linarith only [A0]) d0)
  have area : 0≤4*((L+4*tailR)*(L'+4*tailR)+8*tailR) := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg A0 d0) (mul_nonneg (by norm_num) t0'))
      (add_nonneg (mul_nonneg A0 d'0) (mul_nonneg (by norm_num) t0'))) (mul_nonneg (by norm_num) t0'))
  refine ⟨one.2.1,two.2.1, raw.trans ?_,marg.trans ?_⟩
  · apply (mul_le_mul_of_nonneg_right qdist area).trans
    nlinarith only [c₁,l₃]
  · have l₀ : 4*tailR≤1 := by
      have z := split.trans (exp_le_one_iff.mpr (neg_nonpos.mpr H0))
      change 64*tailR≤_ at far
      linarith only [far,z,t0']
    have m1 : 2*R+2+4*tailR≤2*R+3 := by linarith only [l₀]
    have m2 := mul_le_mul a₁ m1 (add_nonneg (show 0≤2*R+2 by linarith only [R0]) (mul_nonneg (by norm_num) t0'))
      (mul_nonneg (by dsimp only [U];linarith only [A0]) d0)
    have area : 0≤4*((L+4*tailR)*(2*R+2+4*tailR)+8*tailR) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg A0 d0) (mul_nonneg (by norm_num) t0'))
        (add_nonneg (by linarith only [R0]) (mul_nonneg (by norm_num) t0'))) (mul_nonneg (by norm_num) t0'))
    apply (mul_le_mul_of_nonneg_right qdist area).trans
    nlinarith only [m2,l₁]

end OriginalMainNearGeometry

#print axioms OriginalMainNearGeometry.setup
#print axioms OriginalMainNearGeometry.positivePair
