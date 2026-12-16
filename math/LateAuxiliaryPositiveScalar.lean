module

public import LateAuxiliaryNearGeometry
public import LateAuxiliaryRootLaw
public import PhysicalAuxiliaryBaseCenter
public import PhysicalLateAuxiliarySpectrum
public import LateAuxiliaryWeightedSieve
public import OriginalMainScalarObservation

@[expose] public section

/-! Astra 6.2. A positive one-point cap on the actual finite auxiliary
tape, independent of whether the rational fibre contains a second site. -/
noncomputable section
namespace LateAuxiliaryPositiveScalar

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open PhysicalPointTest GaussianPair GaussianSlice GaussianFibres PhysicalCentralRows
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint ActualFieldDegree
open FifthSourcePairCase (fixed evaluate)
open FifthChildPointCase (value unitOfCoprimeHeight)
open FifthChildPairAtSearch (strip)
open FifthWindowCase (baseForm)
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open OriginalUniformSignedScales (levelY)
open OriginalMainCalibration (Mode)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 8500000
set_option maxRecDepth 19000

private def ownRoot (F h : ℤ) (h0 : h≠0) : ScalarConditioned.Root :=
  ⟨F,h,1,0,F,by decide,h0,⟨1,0,by ring⟩,by ring⟩

private theorem ownLaw {n Q a : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (h0 : FifthSourceIdealPair.multiplier Q a v≠0) (σ : ℝ) (G : ℕ→ℝ) :
    let R := ownRoot (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q a v) h0
    FibreWeights.mean (CoefficientLaw.raw σ) (fun c => G (value 1 Q a f v c)) =
      FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2) R.allowed
        (fun j => G (R.divide j).natAbs) := by
  intro R
  have all (j : ℤ) : j∈R.allowed := by change (1:ℤ)∣_; exact one_dvd _
  have same (c : Fin (n+2)→ℤ) :
      (R.divide (ScalarCoefficientPlane.target n v.1 v.2 c)).natAbs=value 1 Q a f v c := by
    unfold value
    rw [FifthSourceIdealPair.listedObservation]
    rfl
  unfold FibreWeights.conditioned FibreWeights.mean
  simp only [Set.indicator_of_mem (all _),same,mul_one]

theorem singleTail : ∀ᶠ N : ℕ in atTop,
    4*GaussianSlice.tail (N.size:ℝ)≤exp (-H N) := by
  filter_upwards [AuxiliaryActualRootLaw.wide 1 zero_lt_one,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000] with N wide big
  have R1 : (1:ℝ)≤N.size := by exact_mod_cast (by omega : 1≤N.size)
  have R2 : (2000:ℝ)≤N.size := Nat.cast_le.mpr big
  have r0 : (0:ℝ)≤N.size := Nat.cast_nonneg _
  have hs : sqrt (N.size:ℝ)≤N.size :=
    (sqrt_le_iff.mpr ⟨r0,le_self_pow₀ R1 (by decide : (2:ℕ)≠0)⟩)
  have hH : H N≤N.size := (show H N≤sqrt (N.size:ℝ) from by simpa only [one_mul] using wide).trans hs
  have p := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (N.size:ℝ))
  have t := mul_le_mul_of_nonneg_right R2 r0
  have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  rw [GaussianSlice.tail,←exp_log (by norm_num : (0:ℝ)<4),←exp_add,exp_le_exp]
  nlinarith only [hH,p,t,lg,R2]

private theorem coefficientUpper {n : ℕ} {v : ℕ×ℕ} {σ : ℝ} (R : ScalarConditioned.Root)
    (sp : 1≤σ) (vb : 0<v.2) (prim : v.1.Coprime v.2)
    (fine : FifthSourceIdealPair.scalarError v σ<1)
    (factor : (1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)≤2)
    (G : ℕ→ℝ) (G0 : ∀m,0≤G m ∧ G m≤1) :
    let S := FifthSourceIdealPair.scalarWidth n v σ
    FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
      R.allowed (fun z=>G (R.divide z).natAbs) ≤
        2*FibreWeights.mean
          (GaussianSlice.weight (FifthSourceIdealPair.dividedWidth R S) R.h.natAbs R.x₀ (FifthSourceIdealPair.center R))
          (fun i=>G (physical R.x₀ R.h.natAbs i).natAbs) := by
  intro S
  let F := fun u : ℤ => G u.natAbs
  have range (u : ℤ) : 0≤F u ∧ F u≤1 := G0 _
  have Fn (u : ℤ) : |F u|≤1 := by rw [abs_of_nonneg (range u).1];exact (range u).2
  obtain ⟨a,b,bez⟩ := prim.isCoprime
  have cap := R.conditionedLaw n (v.1:ℤ) (v.2:ℤ) a b (Int.natCast_pos.mpr vb) bez sp F Fn
  simp only [Int.cast_natCast] at cap
  have C := cap fine
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
    R.allowed (fun j => F (R.divide j))|≤
    |FibreWeights.mean (R.gaussianWeight S) (fun i => F (R.value i))|+_*
      FibreWeights.mean (R.gaussianWeight S) (fun i => |F (R.value i)|) at C
  simp_rw [abs_of_nonneg (range _).1] at C
  let model := FibreWeights.mean (R.gaussianWeight S) (fun i=>F (R.value i))
  have m0 : 0≤model :=
    div_nonneg (tsum_nonneg fun i=>mul_nonneg (exp_pos _).le (range _).1)
      (tsum_nonneg fun i=>(exp_pos _).le)
  have same := OriginalMainScalarObservation.oriented R S F
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
    R.allowed (fun j=>F (R.divide j))|≤|model|+_*model at C
  rw [abs_of_nonneg m0] at C
  have two : model+((1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)-1)*model≤2*model := by
    calc
      _ = ((1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
          (1-FifthSourceIdealPair.scalarError v σ)^(n+1))*model := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right factor m0
  exact (le_abs_self _).trans (C.trans (two.trans_eq (congrArg (fun x : ℝ=>2*x) same)))

private theorem gaussianMeanUpper (M : Mesh) (c R A : ℝ) (R0 : 0≤R) (A0 : 0≤A)
    (G : ℤ→ℝ) (G0 : ∀i,0≤G i ∧ G i≤1) (count : ∑i∈M.central c R,G i≤M.scale*A) :
    FibreWeights.mean (M.w c) G ≤ 2*(A+4*GaussianSlice.tail R) := by
  have x := M.testBound c R A R0 G (fun i=>(G0 i).1) (fun i=>(G0 i).2) count
  have low := (M.bounds c).2.1
  have p := half_pos M.scale_pos
  have pay : 0≤M.scale*(A+4*GaussianSlice.tail R) :=
    mul_nonneg M.scale_pos.le (add_nonneg A0 (mul_nonneg (by norm_num) (exp_pos _).le))
  unfold FibreWeights.mean
  exact (div_le_div₀ pay x p low).trans_eq (by field_simp [M.scale_pos.ne'] <;> ring)

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {idx : ℕ} (late : 12≤ idx) {r : Row} (row : r∈table idx)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q a : ℕ) (c b : ℕ→ℤ),
      n+2=fieldDegree idx N → 0<p → N.Coprime p →
      (q=1 ∨ q.Prime ∧ baseCut idx N≤q) → requests idx r N q p →
      let M := fieldHeight idx N
      let V := widthAt idx r N
      let y := baseCut idx N
      Q∈fieldPrimes M → a∈offsets M → (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
      FifthBaseCenter.homogeneous c (fieldDegree idx N) (a:ℤ) (Q:ℤ)=N →
      (∀j : ℕ,0<j → j≤fieldDegree idx N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀j,0≤b j ∧ b j≤1) →
      let f := fixed n Q a c b
      FieldIncidences.evaluation f (a,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 → ∀s : ZMod q,(q=1 ∨ admissible q Q a s) →
      ∀v∈AuxiliaryTaggedPoints.points q p y M V Q a s,
      ∀o : Mode (parentExp idx r N) (exponent idx r N) ω ω0,
      let X := AuxiliaryPointDensity.radius (du idx) N q Q a v
      let h := (FifthSourceUnit.step Q a v).natAbs
      let d := ref o.ask ⌊X⌋₊ h
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      exp (-H N)≤d ∧ AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s
        (fun z=>(test o.ask).read (value q Q a f v z))≤(4*U+1)*d := by
  obtain ⟨bp,dp,_⟩ := scalePos late r
  have step := LateAuxiliaryRows.all late r row
  have wp := (bp.trans_le step.childLower).trans step.room
  have dlt : du idx<2 := by unfold du;linarith only [(baseRange late).2]
  obtain ⟨T₀,C,P₀,C0,central⟩ := AllAngleGaussianField.central rh grh
  filter_upwards [LateAuxiliaryNearGeometry.setup rh grh late row T₀ C ω P₀ C0 ω0,
    OriginalUniformGaussianEnvelope.axis (1/10) 256 (by norm_num) (by norm_num),
    PhysicalLateAuxiliaryScaleBounds.actual late row,PhysicalLateAuxiliarySpectrum.priced late row,
    PhysicalAuxiliaryLatticeTail.room (du idx) r.width dp wp,
    PhysicalAuxiliaryBaseCenter.center (du idx) dp dlt,LateAuxiliaryRootLaw.guards late,
    LateAuxiliaryRootLaw.finite late,OriginalSignedRootTape.precisionRate 1 (by norm_num),
    LateAuxiliaryWeightedSieve.space (du idx) (du idx) r.width dp dp wp,
    requestCaps late row,InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    (AuxiliaryRationalReference.alphTop mainD (base idx) (by norm_num [mainD]) bp).eventually_gt_atTop 2,
    singleTail,timeTop.eventually_gt_atTop 0,geometry] with N rows envelope scales price room center guards tape
      precision space caps big y2 tail H0 geo
  intro n q p Q a c b deg pp tag kind req M V y hQ ha rough hc digits bits f fa bin mon bd s ad v hv o X h d U
  have vv : PointData q (max y p) M V Q a s v := by
    with_reducible exact pointData s hQ ha (AuxiliaryTaggedPoints.physicalWithTag s pp hQ ha hv)
  let t := (v.1:ℝ)/v.2
  let σ := noise N
  let R := (N.size:ℝ)
  let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let T := S*(h:ℝ)/(q:ℝ)
  let P := (D N)^(300000:ℝ)
  let L := FifthSourcePositiveRows.allowance R P d
  have qp : 0<q := kind.elim (fun e=>e ▸ (by decide : 0<1)) (fun h=>h.1.pos)
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qcap := (caps q p qp pp req).2.1
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have hR : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have hL : (M:ℝ)*(V:ℝ)/8≤h := AuxiliaryOriginalPair.stepLower vv
  have hV : h≤M*V := stepBound vv
  obtain ⟨bL,t0,t1⟩ := strip vv
  have tU := t1.trans (by norm_num : (11/12:ℝ)≤1)
  have bU := denominatorLe vv.denominator
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vv.below
  have G2 : 2≤R := Nat.cast_le.mpr ((by decide : 2≤2000).trans big)
  have R0 : 0≤R := Nat.cast_nonneg _
  have sp : 1≤(σ:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have S0 : 0<S := by
    dsimp only [S,FifthSourceIdealPair.scalarWidth]
    exact mul_pos (zero_lt_one.trans_le sp) (mul_pos (pow_pos (Nat.cast_pos.mpr vb) _)
      (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have T0p : 0<T := div_pos (mul_pos S0 hR) qR
  have eqX : 8*R^11*T=X := by
    change _=AuxiliaryPointDensity.radius (du idx) N q Q a v
    dsimp only [R,T,S,AuxiliaryPointDensity.radius,outer,FifthSourceIdealPair.scalarWidth]
    rw [show degree (du idx) N=n+2 from deg.symm,show n+2-1=n+1 by omega]
    ring
  have aCap := o.spectralParent
  have Kfit : (1:ℝ)≤8*(V:ℝ)^2 := by
    have a := one_le_pow₀ (n := 2) (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)) : (1:ℝ)≤V)
    linarith only [a]
  have pay := price q p (PhysicalProgressionMargin.parent (test o.ask)) Q a qp pp aCap.1 qcap
    (aCap.2.trans scales.2.2.2.2.1) hQ ha s v hv 1 zero_lt_one Kfit
  have pay' : (workScale N+rootScale N*levelY (exponent idx r N))/10≤
      15*log (8*R^11*T)-33*log (((h*1:ℕ):ℝ)/(1:ℝ))-
        15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := by
    rw [eqX]
    simpa only [Nat.mul_one,div_one,mul_one] using pay
  have flat : thetaError (T/(h:ℝ))≤1/2 := by
    have strict : (1/10:ℝ)*(workScale N+rootScale N*levelY (exponent idx r N))≤
        15*log (8*R^11*T)-33*log (((h*1:ℕ):ℝ)/(1:ℝ))-
          15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := by
      linarith only [pay']
    have x := envelope (exponent idx r N) (h*1) (PhysicalProgressionMargin.parent (test o.ask)) T 1
      (Nat.mul_pos hp (by decide)) aCap.1 T0p zero_lt_one le_rfl scales.1 strict
    simpa only [one_mul,Nat.mul_one] using x.2.2.1
  have vn : (v.2:ℝ)≤(σ:ℝ)/(2*R) := by
    have Vp : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have hroot : (2:ℝ)≤sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have vbound : (v.2:ℝ)≤(V:ℝ)^2 := (Nat.cast_le.mpr bU).trans (le_self_pow₀ Vp (by decide))
    have Rpos : 0<R := (by norm_num : (0:ℝ)<2).trans_le G2
    apply (le_div_iff₀ (mul_pos (by norm_num) Rpos)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*R) := mul_le_mul_of_nonneg_right vbound (by positivity)
      _ = (R*2)*(V:ℝ)^2 := by ring
      _ ≤ (R*sqrt 6)*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot R0) (by positivity)
      _ ≤ _ := room
  have gg := guards q qp qcap
  have fit := FifthOwnProxyLaw.kernelFactor (show (2000:ℝ)≤N.size from Nat.cast_le.mpr big)
    (deg.symm ▸ gg.2.1) (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) (Nat.cast_pos.mpr vb) vn
  have uF := unitOfCoprimeHeight space.2 hQ s vv f (AuxiliaryTaggedPoints.coprimeHeight s pp tag rough hv) fa
    (FifthSourceUnit.binaryParity f v vv.primitive (by omega) bin mon bd)
  have baseCenter : |((FieldIncidences.evaluation f v:ℤ):ℝ)/(q:ℝ)|≤X/2 := by
    rw [evaluate,deg]
    exact center q (max y p) V Q a c b s v qp hQ ha vv hc digits bits
  let u := fun z=>(test o.ask).read (value q Q a f v z)
  have G0 : ∀m,0≤(test o.ask).read m ∧ (test o.ask).read m≤1 := (test o.ask).unit
  have model (root : ScalarConditioned.Root) (qeq : root.q=(q:ℤ))
      (heq : root.h.natAbs=h) (eqF : root.F=FieldIncidences.evaluation f v)
      (cop : IsCoprime root.F root.h) :
      exp (-H N)≤d ∧ FibreWeights.conditioned (CoefficientLaw.raw (σ:ℝ))
        (ScalarCoefficientPlane.target n v.1 v.2) root.allowed
        (fun z=>(test o.ask).read (root.divide z).natAbs)≤4*U*d := by
    let x := root.x₀
    let cf := FifthSourceIdealPair.center root
    let Z : Mesh := ⟨T,h,x,T0p,hR,flat⟩
    have wT : FifthSourceIdealPair.dividedWidth root S=T := by
      unfold FifthSourceIdealPair.dividedWidth
      rw [heq,qeq,Int.cast_natCast]
    have cf0 : |cf|≤X/2 := by dsimp only [cf,FifthSourceIdealPair.center];rw [eqF,qeq,Int.cast_natCast];exact baseCenter
    have fx := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit root cop).symm
    change root.h.natAbs.Coprime root.x₀.natAbs at fx
    have px : h.Coprime x.natAbs := heq ▸ fx
    have cpos : |cf|≤8*R^11*T/2+R*T := by rw [eqX];exact cf0.trans (le_add_of_nonneg_right (mul_nonneg R0 T0p.le))
    have Vp : 0<V := Nat.pow_pos (by decide : 0<(2:ℕ))
    have shape := rows q h v.2 1 t T 1 1 o qp qcap hp hL hV bL bU t0 tU
      (by decide) (Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0<(2:ℕ)) (Nat.pow_pos Vp)))
      T0p zero_lt_one le_rfl le_rfl (by simpa only [Nat.cast_one,div_one] using Kfit) eqX pay'
      Z cf x root.h 0 (by simp only [Z,one_mul]) (by simp only [Z,Nat.mul_one]) heq px cpos
    have refEq : ref o.ask ⌊8*(N.size:ℝ)^11*T⌋₊ h=d := by
      change ref o.ask ⌊8*R^11*T⌋₊ h=ref o.ask ⌊X⌋₊ h
      rw [eqX]
    rw [refEq] at shape
    have setup := Classical.choice shape.2.2
    have count := central _ h 1 o.ask (x-root.h*(0:ℤ)) Z cf R L shape.1 setup (by
      intro i
      dsimp only [Z,GaussianSlice.pos,PhysicalCentralRows.physical]
      simp only [Nat.mul_one,mul_zero,sub_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast])
    have count' : ∑ i∈Z.central cf R,(test o.ask).read (physical x h i).natAbs≤Z.scale*L := by
      simpa only [Nat.mul_one,mul_zero,sub_zero] using count
    have d0 : 0≤d := (exp_pos _).le.trans shape.2.1
    have P0 : 0≤P := rpow_nonneg (zero_le_one.trans geo.1) _
    have L0 : 0≤L := mul_nonneg (mul_nonneg (by linarith only [R0]) (by linarith only [P0])) d0
    have g := gaussianMeanUpper Z cf R L R0 L0 (fun i=>(test o.ask).read (physical x h i).natAbs)
      (fun _=>G0 _) count'
    have f := coefficientUpper root sp vb vv.primitive fit.1 fit.2 (test o.ask).read G0
    dsimp only at f
    change _≤2*FibreWeights.mean (GaussianSlice.weight (FifthSourceIdealPair.dividedWidth root S)
      root.h.natAbs x cf) (fun i=>(test o.ask).read (physical x root.h.natAbs i).natAbs) at f
    rw [wT,heq] at f
    have out := f.trans (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤2))
    refine ⟨shape.2.1,out.trans ?_⟩
    have ts := tail.trans shape.2.1
    dsimp only [L,U,R,P,FifthSourcePositiveRows.allowance]
    nlinarith only [ts]
  have g : exp (-H N)≤d ∧ AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=a) N f s u≤4*U*d := by
    rcases kind with eq|⟨prime,low⟩
    · subst q
      have hn : FifthSourceIdealPair.multiplier Q a v≠0 := by
        have ht := (stepPositive vv).ne'
        rw [FifthSourceUnit.step] at ht
        exact neg_ne_zero.mp ht
      let root := ownRoot (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q a v) hn
      have heq : root.h.natAbs=h := by
        dsimp only [root,ownRoot,h]
        rw [FifthSourceUnit.step,Int.natAbs_neg]
      have law := model root rfl heq rfl (by
        change IsCoprime (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q a v)
        exact uF)
      simp only [AuxiliaryFiniteTransfer.ideal,if_pos rfl]
      change exp (-H N)≤d ∧ FibreWeights.mean (CoefficientLaw.raw (σ:ℝ))
        (fun z=>(test o.ask).read (value 1 Q a f v z))≤4*U*d
      rw [ownLaw f v hn _ (test o.ask).read]
      exact law
    · letI : Fact q.Prime := ⟨prime⟩
      have q2 := y2.trans_le low
      have hs := ad.resolve_left prime.ne_one
      let root := FifthChildAnyModulus.scalarRoot f q2 hs vv
      have re := OriginalMainScalarObservation.actual f q2 hs vv
      have cc : IsCoprime root.F root.h := by
        change IsCoprime (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q a v)
        exact uF
      have law := model root re.1 re.2.1 rfl cc
      simp only [AuxiliaryFiniteTransfer.ideal,if_neg prime.ne_one,u]
      rw [OriginalMainScalarObservation.rootLaw f q2 hs vv (test o.ask).read]
      exact law
  have qkind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,y2.trans_le z.2⟩)
  have fin := tape n q Q a deg qcap qkind f s ad u (fun x=>
    (abs_of_nonneg (G0 _).1).le.trans (G0 _).2)
  have er := precision q qp gg.2.2.1 (exp (-H N)) (by simp)
  have B0 : 0≤IntegerInputScales.B N := by unfold IntegerInputScales.B;positivity
  have pow1 := rpow_le_one_of_one_le_of_nonpos geo.1
    (show -8*IntegerInputScales.B N≤0 from mul_nonpos_of_nonpos_of_nonneg (by norm_num) B0)
  have er' := er.trans (mul_le_of_le_one_right (sq_nonneg (exp (-H N))) pow1)
  have e1 : (exp (-H N))^2≤d := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr H0.le))).trans g.1
  refine ⟨g.1,?_⟩
  have pay := le_abs_self (AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s u-
    AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=a) N f s u)
  nlinarith only [pay,g.2,fin.2.2,er',e1]

end LateAuxiliaryPositiveScalar
#print axioms LateAuxiliaryPositiveScalar.actual
