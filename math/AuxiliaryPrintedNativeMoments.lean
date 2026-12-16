module

public import AuxiliaryNormalizedResidual
public import OriginalMainProxyMoment
public import OriginalMainWeightedPointLower
public import OriginalMainCountAtPrintedStep

@[expose] public section

/-! Astra 6.2. Positive count moments for the original finite auxiliary tape.
The one-point lower bound covers every eligible point, including singleton
fibres and unmarked requests. The normalized moments retain the original
weights of the rationally deficient fibres. -/
noncomputable section
namespace AuxiliaryPrintedNativeMoments
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open OriginalMainCalibration OriginalUniformSignedScales OriginalUniformCellGeometry ActualFieldDegree
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryPrintedEndpoint
open PhysicalPointTest SignedPhysicalScore PhysicalGeometricCells FixedContentBand
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

def proxy {e : ℕ} (N h : ℕ) (o : Request e) (X : ℝ) (m : ℕ) :=
  (test o).read m-AuxiliaryOriginalPair.residual N h o X m

theorem near (rh : RiemannHypothesis) {R : Row} (row : R∈table) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q h b : ℕ) (t : ℝ) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let V := alphabet AuxiliaryPrintedProfile.d (value R.width) N
    let M := height AuxiliaryPrintedProfile.d N
    0<q → q≤alphabet mainD 2048 N → 0<h → (M:ℝ)*(V:ℝ)/8≤h → h≤M*V →
    (V:ℝ)/2≤b → b≤V → 0≤t → t≤1 →
    let X := outer AuxiliaryPrintedProfile.d N q h b t
    ∀m : ℕ,OriginalMainProxyRadial.threshold N X<(m:ℝ) → proxy N h o.ask X m≤8*ref o.ask ⌊X⌋₊ h := by
  filter_upwards [window rh row 256 1 0 (by norm_num) zero_lt_one,
    AuxiliarySignedScales.scales row,saddleScale 20 1 (by norm_num),
    scaleTop.eventually_ge_atTop 2048,timeTop.eventually_ge_atTop 100,
    PhysicalOuterComparison.shift rh 1 (1/4) (by norm_num) (by norm_num),
    ShortDescent.logarithmBudget 640 (by norm_num) 16 (by norm_num : (0:ℝ)<1/3),
    IntegerInputScales.schedule 2,OriginalMainProxyRadial.sizePrice,geometry,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0] with N anchors sizes saddle large Hbig shift small sc ssize geo jpos
  intro q h b t o V M qp qY hp hL hV bL bU t0 t1 X m mhi
  let e' := exponent R N
  let y : ℕ := 2^e'
  let a := rootScale N
  let Y := levelY e'
  let r := exp (-(printedMeshCost N 100 (degree AuxiliaryPrintedProfile.d N)))
  let B' := X/(y:ℝ)^(256:ℝ)
  let J := radialCount X r B'
  obtain ⟨Ylo,YU,_,_,ptop,_,_,MH⟩ := sizes
  have hN := hV.trans MH
  have hVR : (h:ℝ)≤(M:ℝ)*(V:ℝ) := by exact_mod_cast hV
  have vb : 0<(b:ℝ) := (half_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide)) : 0<(V:ℝ))).trans_le bL
  have dp : 0<degree AuxiliaryPrintedProfile.d N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have Xp : 0<X := by
    dsimp only [X,outer]
    have Rpos := zero_lt_one.trans_le (FifthHighEndpoint.rowLower dp t)
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (Nat.cast_pos.mpr jpos) _)) (Nat.cast_pos.mpr (Nat.pow_pos (by decide))))
      (Nat.cast_pos.mpr hp)) (pow_pos vb _)) Rpos) (Nat.cast_pos.mpr qp)
  have bot : X/(2*(y:ℝ)^(256:ℝ))≤X := by
    apply div_le_self Xp.le
    have yp : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    linarith only [one_le_rpow yp (show (0:ℝ)≤256 by norm_num)]
  have xx := (anchors q h b 1 t X qp hp (by decide) qY
    (Nat.pow_pos (by decide))
    hL hVR bL bU t0 t1 bot le_rfl)
  have Yp0 : 0<Y := (mul_pos (by norm_num : (0:ℝ)<24/25) ((by norm_num : (0:ℝ)<100).trans_le Hbig)).trans_le Ylo
  have XL : a*Y≤log X := by
    have c := (le_div_iff₀ Yp0).mp xx.2.2.1
    change a*Y≤log ((⌊X⌋₊:ℝ)/((1:ℕ):ℝ)) at c
    simp only [Nat.cast_one,div_one] at c
    exact c.trans (log_le_log (Nat.cast_pos.mpr xx.1) (Nat.floor_le Xp.le))
  have Y1 : 1≤Y := by linarith only [Ylo,Hbig]
  have Yp := zero_lt_one.trans_le Y1
  have r0 : 0<r := exp_pos _
  have r1 : r≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by
    have degree : (1:ℝ)≤degree AuxiliaryPrintedProfile.d N := by
      exact Nat.one_le_cast.mpr dp
    have A : 0≤10*B N*log (D N) := mul_nonneg (mul_nonneg (by norm_num) (by unfold B; positivity)) (log_nonneg geo.1)
    have C : 0≤2*(D N)^(1/6:ℝ)*(lam N)^2 := mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) (sq_nonneg _)
    exact add_nonneg (add_nonneg A (log_nonneg (by linarith only [degree]))) C))
  have y1 : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have yp := zero_lt_one.trans_le y1
  have Bp : 0<B' := div_pos Xp (rpow_pos_of_pos yp _)
  have BX : B'≤X := div_le_self Xp.le (one_le_rpow y1 (by norm_num))
  have base : 4≤B' := by
    apply (log_le_log_iff (by norm_num) Bp).mp
    dsimp only [B']
    rw [log_div Xp.ne' (rpow_pos_of_pos yp _).ne',log_rpow yp]
    change _≤log X-256*Y
    have c := mul_le_mul_of_nonneg_right large Yp.le
    change (2048:ℝ)*Y≤a*Y at c
    linarith only [XL,c,Y1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have bigL : 16≤L N := sc.2.1
  have HL : (L N)^16≤H N := sc.2.2.2.2.2.2.1
  have L1 : 1≤L N := by linarith only [bigL]
  have L2 : (L N)^2≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
  have hsmall : (h.size:ℝ)/(y:ℝ)≤1/2 := by
    apply (div_le_iff₀ yp).mpr
    have b := (Nat.cast_le.mpr (Nat.size_le_size hN) : (h.size:ℝ)≤N.size).trans ssize
    apply b.trans
    rw [show (1/2:ℝ)*(y:ℝ)=y/2 by ring]
    apply (log_le_log_iff (exp_pos _) (half_pos yp)).mp
    rw [log_exp,log_div yp.ne' (by norm_num : (2:ℝ)≠0)]
    change _≤Y-log 2
    have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith only [bigL,HL,L2,Ylo,log2]
  have nearCut : 1≤X*exp (-(L N)^16) := by
    apply (log_le_log_iff zero_lt_one (mul_pos Xp (exp_pos _))).mp
    rw [log_one,log_mul Xp.ne' (exp_pos _).ne',log_exp]
    have ab := mul_le_mul_of_nonneg_right large Yp.le
    change (2048:ℝ)*Y≤a*Y at ab
    linarith only [XL,ab,HL,Ylo,Y1]
  obtain ⟨j,last,jnext⟩ := PhysicalGeometricCells.stop Bp BX r0
  have next' : level X r (j+1)<B' := by
    rw [PhysicalGeometricCells.edge (X:=X) r0 j] at jnext
    exact (mul_lt_mul_iff_right₀ (by linarith only [r0] : 0<1+r)).mp jnext
  have Jj : J=j := radialCountAt Xp.le r0 ⟨last,next'⟩
  have a0 : 0≤a := by linarith only [large]
  have W0 : 0≤workScale N := Yp.le.trans YU
  have YL : H N≤20*levelY e' := by change H N≤20*Y;linarith only [Ylo,Y1]
  have YH : levelY e'≤20*ShortDescent.work N := YU.trans (le_mul_of_one_le_left W0 (by norm_num))
  change (test o.ask).read m-SinglePointResidual.read o.ask h N J 2 X r m≤_
  unfold SinglePointResidual.read
  split
  · rename_i existsCell
    let i := Classical.choose existsCell
    have cell : m∈block X r i.val := Classical.choose_spec existsCell
    let x := node X r (i.val+1)
    have leJ : i.val+1≤j := Jj ▸ Nat.succ_le_of_lt i.isLt
    have enough := last.trans (down Xp.le r0 leJ)
    have real0 : 0≤level X r (i.val+1) := Bp.le.trans enough
    have dust := Nat.lt_floor_add_one (level X r (i.val+1))
    change level X r (i.val+1)<(x:ℝ)+1 at dust
    have near : X/(2*(y:ℝ)^(256:ℝ))≤(x:ℝ) := by
      rw [mul_comm (2:ℝ),←div_div]
      change B'/2≤(x:ℝ)
      linarith only [dust,enough,base]
    have far : (x:ℝ)≤X := (Nat.floor_le real0).trans (by
      simpa only [level,pow_zero,div_one] using down Xp.le r0 (Nat.zero_le (i.val+1)))
    have near' : X*exp (-(L N)^16)≤(x:ℝ) := by
      by_contra! below
      have mU : (m:ℝ)≤level X r i.val := (Nat.cast_le.mpr (mem_Ioc.mp cell).2).trans
        (Nat.floor_le ((down Xp.le r0 (Nat.le_succ i.val)).trans' real0))
      rw [PhysicalGeometricCells.edge r0 i.val] at mU
      have a := (mul_le_mul_of_nonneg_left dust.le (by linarith only [r0] : 0≤1+r))
      have b := mul_le_mul_of_nonneg_right (show 1+r≤2 by linarith only [r1])
        (show 0≤(x:ℝ)+1 by positivity)
      have lim := mU.trans (a.trans b)
      change 4*X*exp (-(L N)^16)<(m:ℝ) at mhi
      linarith only [mhi,lim,nearCut,below]
    have compare (p : ℕ) (pj : p∈parents o.ask h) :
        SaddleFormula.corrected (dens e' x p) (beta e' x p) h y≤4*dens e' ⌊X⌋₊ p := by
      obtain ⟨pp,pY⟩ := o.parentBounds pj
      obtain ⟨xp,px,uL,uH,_,_,dL⟩ := anchors q h b p t (x:ℝ) qp hp pp qY (pY.trans ptop) hL hVR bL bU t0 t1 near far
      have ypow := one_le_rpow y1 (show (0:ℝ)≤256 by norm_num)
      have Z : X/(2*(y:ℝ)^(256:ℝ))≤X := div_le_self Xp.le (by linarith only [ypow])
      obtain ⟨zp,pz,UL,UH,_,_,DL⟩ := anchors q h b p t X qp hp pp qY (pY.trans ptop) hL hVR bL bU t0 t1 Z le_rfl
      have F : ⌊(x:ℝ)⌋₊=x := Nat.floor_natCast _
      rw [F] at xp px uL uH dL
      let u := index e' x p
      let U := index e' ⌊X⌋₊ p
      let z' := (⌊X⌋₊:ℝ)
      let J' := log (z'/x)
      have zR : 0<z' := Nat.cast_pos.mpr zp
      have xR : 0<(x:ℝ) := Nat.cast_pos.mpr xp
      have pR : 0<(p:ℝ) := Nat.cast_pos.mpr pp
      have zX : z'≤X := Nat.floor_le Xp.le
      have xz : (x:ℝ)≤z' := Nat.cast_le.mpr (Nat.le_floor far)
      have J0 : 0≤J' := log_nonneg ((one_le_div xR).mpr xz)
      have Jcap : J'≤(L N)^16 := by
        apply (log_le_iff_le_exp (div_pos zR xR)).mpr
        apply (div_le_iff₀ xR).mpr
        apply zX.trans
        rw [mul_comm,←div_le_iff₀ (exp_pos ((L N)^16)),div_eq_mul_inv,←exp_neg]
        exact near'
      have uh : u≤3*a := uH
      have Uhi : U≤3*a := UH
      have u0 : 0≤u := by linarith only [uL,a0]
      obtain ⟨_,_,_,_,s,s1,_⟩ := saddle e' u (by change a≤20*u;linarith only [uL,u0])
        (by change u≤20*a;linarith only [uh,a0]) YL YH
      have xEq : u*Y=log ((x:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
      have zEq : U*Y=log (z'/p) := div_mul_cancel₀ _ Yp.ne'
      change 3/4≤SmoothRatios.saddle e' (u*Y) at s
      change SmoothRatios.saddle e' (u*Y)≤1 at s1
      rw [xEq] at s s1
      have Jfit : |J'|≤1*a := by
        rw [abs_of_nonneg J0,one_mul]
        exact Jcap.trans (by change 640*(L N)^16≤a at small;linarith only [small,Jcap,J0])
      have priced := shift e' U J' (by linarith only [UL,a0]) Uhi Ylo YU Jfit
      change |log (PhysicalSmoothProjection.density y (exp (U*Y-J'))/
        PhysicalSmoothProjection.density y (exp (U*Y)))|≤160*|J'|/a+1/4 at priced
      rw [zEq,exp_log (div_pos zR pR)] at priced
      have push : exp (log (z'/p)-J')=(x:ℝ)/p := by
        rw [exp_sub,exp_log (div_pos zR pR)]
        dsimp only [J']
        rw [exp_log (div_pos zR xR)]
        field_simp [zR.ne',xR.ne',pR.ne'] <;> ring
      rw [push,abs_of_nonneg J0] at priced
      have dl : 0<dens e' x p := (exp_pos _).trans_le dL
      have Dl : 0<dens e' ⌊X⌋₊ p := (exp_pos _).trans_le DL
      have pay : 160*J'/a≤1/4 := (div_le_iff₀ (show 0<a by linarith only [large])).mpr (by
        change 640*(L N)^16≤a at small
        linarith only [small,Jcap])
      have log2 : (1/2:ℝ)≤log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
      have dNear : dens e' x p≤2*dens e' ⌊X⌋₊ p := (div_le_iff₀ Dl).mp
        ((log_le_log_iff (div_pos dl Dl) (by norm_num : (0:ℝ)<2)).mp (by
          have z := (abs_le.mp priced).2
          exact z.trans (by linarith only [pay,log2])))
      exact (OriginalMainProxyRadial.euler h y _ _ hp (by dsimp [y];positivity) hsmall dl.le (by linarith only [s]) s1).trans (by linarith only [dNear])
    have bound : correctedRef o.ask h x≤4*ref o.ask ⌊X⌋₊ h := by
      rw [OriginalMainProxyRadial.expansion,mul_sum];unfold correctedRef
      exact sum_le_sum (fun p pj => (mul_le_mul_of_nonneg_left (compare p pj) (weights o.ask h p pj)).trans_eq (by ring))
    change (test o.ask).read m-((test o.ask).read m-PhysicalSignedPhase.proxy _ x _ h _ _
      (correctedRef o.ask h x) _)≤_
    rw [sub_sub_cancel]
    exact (min_le_right _ _).trans (by linarith only [bound])
  · rw [sub_self]
    exact mul_nonneg (by norm_num) (refNonneg _ _ _)


open OriginalMainProxyMoment (strip stripBounds)
open GaussianContent ScalarConditioned GaussianFibres
open AuxiliaryFiniteTransfer (finite ideal)
open AuxiliarySquareExpansion (mass)

private theorem scalarStrip {n : ℕ} {v : ℕ×ℕ} {σ : ℝ} (R : ScalarConditioned.Root)
    (sp : 1≤σ) (vb : 0<v.2) (prim : v.1.Coprime v.2)
    (fine : FifthSourceIdealPair.scalarError v σ<1)
    (factor : (1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)≤2)
    (z : ℝ) (z0 : 0≤z) :
    let S := FifthSourceIdealPair.scalarWidth n v σ
    let T := FifthSourceIdealPair.dividedWidth R S
    let h := R.h.natAbs
    0<T → thetaError (T/h)≤1/2 →
    FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
      R.allowed (fun j => strip z (R.divide j).natAbs)≤4*((h:ℝ)/T+2*z/T) := by
  intro S T h Tp flat
  let F := fun u : ℤ => strip z u.natAbs
  have range (u : ℤ) : 0≤F u ∧ F u≤1 := stripBounds _ _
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
  have model := OriginalMainProxyMoment.modelStrip R S z
  change FibreWeights.mean (R.gaussianWeight S) (fun j => F (R.value j))=_ at model
  rw [model] at C
  let c := FifthSourceIdealPair.center R
  let p := GaussianContent.prob R.x₀ h T c (GaussianProxyMoment.low R.x₀ h z)
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
    R.allowed (fun j => F (R.divide j))|≤|p|+_ *p at C
  have p0 : 0≤p := div_nonneg (tsum_nonneg fun _ => (exp_pos _).le) (tsum_nonneg fun _ => (exp_pos _).le)
  rw [abs_of_nonneg p0] at C
  have two : p+((1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)-1)*p≤2*p := by
    calc
      _ = ((1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
        (1-FifthSourceIdealPair.scalarError v σ)^(n+1))*p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right factor p0
  have small := GaussianProxyMoment.strip R.x₀ h (Int.natAbs_pos.mpr R.hn) T c z Tp z0 flat
  exact (le_abs_self _).trans (C.trans (two.trans ((mul_le_mul_of_nonneg_left small (by norm_num)).trans_eq (by ring))))

private def ownRoot (F h : ℤ) (h0 : h≠0) : ScalarConditioned.Root :=
  ⟨F,h,1,0,F,by decide,h0,⟨1,0,by ring⟩,by ring⟩

private theorem ownScalarEq {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (h0 : FifthSourceIdealPair.multiplier Q r v≠0) (σ : ℝ) (G : ℕ→ℝ) :
    let R := ownRoot (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v) h0
    FibreWeights.mean (CoefficientLaw.raw σ) (fun c => G (FifthChildPointCase.value 1 Q r f v c)) =
    FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2) R.allowed
      (fun j => G (R.divide j).natAbs) := by
  intro R
  have all (j : ℤ) : j∈R.allowed := by change (1:ℤ)∣_; exact one_dvd _
  have same (a : Fin (n+2)→ℤ) :
      (R.divide (ScalarCoefficientPlane.target n v.1 v.2 a)).natAbs=
        FifthChildPointCase.value 1 Q r f v a := by
    unfold FifthChildPointCase.value
    rw [FifthSourceIdealPair.listedObservation]
    rfl
  unfold FibreWeights.conditioned FibreWeights.mean
  simp only [Set.indicator_of_mem (all _),same,mul_one]


private theorem stripPrices :
    ∀ᶠ N : ℕ in atTop,∀(h : ℕ) (X : ℝ),0<h → h≤N → 0<X →
    workScale N/150≤log X-log (h:ℝ) →
    let T := X/(8*(N.size:ℝ)^11)
    let z := OriginalMainProxyRadial.threshold N X
    0<T ∧ 2≤T/(h:ℝ) ∧
    4*((h:ℝ)/T+2*z/T)+(exp (-H N))^2≤exp (-(18000*L N)) ∧
    2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,Ltop.eventually_ge_atTop 10000000,
    IntegerInputScales.schedule 2,scaleTop.eventually_ge_atTop 1,InputDegreeScale.sizeTop.eventually_gt_atTop 0]
    with N size large sch a1 jp
  intro h X hp hN Xp spread T z
  have hR : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr jp
  have Tp : 0<T := div_pos Xp (by positivity)
  have HL : (L N)^16≤H N := sch.2.2.2.2.2.2.1
  have L1 : 1≤L N := by linarith only [large]
  have L2 : (L N)^2≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
  have H0 : 0≤H N := (pow_nonneg (zero_le_one.trans L1) 16).trans HL
  have huge : 10000000*L N≤(L N)^16 := (mul_le_mul_of_nonneg_right large (zero_le_one.trans L1)).trans
    (by simpa only [pow_two] using L2)
  have Wbig : 10000000*L N≤workScale N := (huge.trans HL).trans (le_mul_of_one_le_left H0 a1)
  have jlog := (log_le_iff_le_exp j0).mpr size
  have log8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have eH : (exp (-H N))^2≤exp (-(19000*L N)) := by
    rw [pow_two,←exp_add,exp_le_exp]
    linarith only [HL,huge,L1]
  have hr : (h:ℝ)/T≤exp (-(19000*L N)) := (log_le_iff_le_exp (div_pos hR Tp)).mp (by
    dsimp only [T]
    rw [log_div hR.ne' Tp.ne',log_div Xp.ne' (by positivity : 8*(N.size:ℝ)^11≠0),
      log_mul (by norm_num : (8:ℝ)≠0) (pow_pos j0 11).ne',log_pow]
    push_cast
    linarith only [spread,jlog,log8,Wbig,L1])
  have half : exp (-(19000*L N))≤(1/2:ℝ) := by
    rw [←exp_log (by norm_num : (0:ℝ)<1/2),exp_le_exp,
      log_div one_ne_zero (by norm_num : (2:ℝ)≠0),log_one]
    have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [L1,log2]
  have two : 2≤T/(h:ℝ) := (le_div_iff₀ hR).mpr (by
    have r := (div_le_iff₀ Tp).mp (hr.trans half)
    linarith only [r])
  have zr : z/T≤32*exp (-(19000*L N)) := by
    have eq : z/T=32*(N.size:ℝ)^11*exp (-(L N)^16) := by
      dsimp only [z,T,OriginalMainProxyRadial.threshold]
      field_simp [Xp.ne',j0.ne'] <;> ring
    rw [eq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [←exp_log (pow_pos j0 11),←exp_add,log_pow,exp_le_exp]
    push_cast
    linarith only [jlog,huge,L1]
  have debt : 261*exp (-(19000*L N))≤exp (-(18000*L N)) := by
    rw [←exp_log (by norm_num : (0:ℝ)<261),←exp_add,exp_le_exp]
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<261)
    linarith only [lg,L1]
  have hh : (h.size:ℝ)≤exp (3*L N) := (Nat.cast_le.mpr (Nat.size_le_size hN)).trans size
  have cap : 2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (exp_pos _).le).trans
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add,exp_le_exp]
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [lg,L1]
  have addDebt : 4*((h:ℝ)/T+2*z/T)+(exp (-H N))^2≤261*exp (-(19000*L N)) := by
    rw [mul_div_assoc (2:ℝ) z T]
    linarith only [hr,zr,eH]
  exact ⟨Tp,two,addDebt.trans debt,cap⟩


private theorem finiteScale {n q Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (c : ℝ) (g : (Fin (n+2)→ℤ)→ℝ) :
    finite (Q:=Q) (r:=r) N f s (fun a=>c*g a)=c*finite (Q:=Q) (r:=r) N f s g := by
  by_cases own : q=1
  · simp only [finite,if_pos own]
    exact FifthOwnFieldCount.meanScale _ _ _ c g
  · simp only [finite,if_neg own]
    exact OriginalMainProxyMoment.rootMeanScale _ _ _ c g

theorem point (rh : RiemannHypothesis) {R : Row} (row : R∈table) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q r : ℕ) [NeZero q],n+2=degree d N → 0<p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),(q=1 ∨ admissible q Q r s) →
    ∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
      (alphabet d (value R.width) N) Q r s,
    ∀o : Mode (parentExp R N) (exponent R N) ω ω0,
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X := AuxiliaryPointDensity.radius d N q Q r v
    let δ := AuxiliaryLocalCount.density N q Q r o.ask v
    finite (Q:=Q) (r:=r) N f s (fun c=>(proxy N h o.ask X (FifthChildPointCase.value q Q r f v c))^2)≤65*δ^2 := by
  filter_upwards [near rh row ω ω0, AuxiliaryProxyCap.point rh row ω ω0, stripPrices,
    AuxiliarySignedScales.priced row, AuxiliarySignedScales.scales row, requestCaps row,
    AuxiliaryGaussianTail.room _ (realRow row).1, AuxiliaryFiniteTransfer.guards row,
    AuxiliaryFiniteTransfer.original row, OriginalSignedRootTape.precisionRate 1 (by norm_num),
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000, timeTop.eventually_ge_atTop 0, geometry]
    with N regular cap price spec scales caps noiseRoom guard transfer precision qmin big H0 geo
  intro n q p Q r inst deg pp kind req hQ hr f s adm v hv o h X δ
  let M := height d N
  let V := alphabet d (value R.width) N
  let y := alphabet mainD a N
  let σ := noise N
  let τ := (v.1:ℝ)/v.2
  let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let T := X/(8*(N.size:ℝ)^11)
  let z := OriginalMainProxyRadial.threshold N X
  let B := fun c=>strip z (FifthChildPointCase.value q Q r f v c)
  let A := fun c=>proxy N h o.ask X (FifthChildPointCase.value q Q r f v c)
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have hn := (stepPositive vv).ne'
  have hp : 0<h := Int.natAbs_pos.mpr hn
  have hL : (M:ℝ)*(V:ℝ)/8≤h := AuxiliaryOriginalPair.stepLower vv
  have hV : h≤M*V := stepBound vv
  have hN := hV.trans scales.2.2.2.2.2.2.2
  have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have t1' : τ≤1 := t1.trans (by norm_num)
  have bU := denominatorLe vv.denominator
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vv.below
  have qp := NeZero.pos q
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qY := (caps q p qp pp req).2.1
  have P1 : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have K1 : (1:ℝ)≤8*(V:ℝ)^2 := by
    have z : (1:ℝ)≤(V:ℝ)^2 := one_le_pow₀ (n := _) (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)))
    linarith only [z]
  have spectral := spec q p 1 Q r qp pp (by decide) qY P1 hQ hr s v hv 1 zero_lt_one K1
  change (workScale N+rootScale N*levelY (exponent R N))/10≤15*log X-33*log ((h:ℝ)*1)-15*log ((1:ℕ):ℝ) at spectral
  simp only [Nat.cast_one,log_one,mul_zero,sub_zero,mul_one] at spectral
  have Y0 : 0≤levelY (exponent R N) := (mul_nonneg (by norm_num) H0).trans scales.1
  have ay : 0≤rootScale N*levelY (exponent R N) :=
    mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) Y0
  have lh := log_nonneg (Nat.one_le_cast.mpr hp)
  have spread : workScale N/150≤log X-log (h:ℝ) := by linarith only [spectral, ay, lh]
  have j0 : 0<N.size := (by decide : 0<2000).trans_le big
  have jr : 0<(N.size:ℝ) := Nat.cast_pos.mpr j0
  have sp : 1≤(σ:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have Sr : 0<S := by
    dsimp only [S,FifthSourceIdealPair.scalarWidth]
    exact mul_pos (zero_lt_one.trans_le sp) (mul_pos (pow_pos (Nat.cast_pos.mpr vb) _)
      (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have Xeq : X=8*(N.size:ℝ)^11*(S*(h:ℝ)/q) := by
    dsimp only [X,AuxiliaryPointDensity.radius,outer,S,FifthSourceIdealPair.scalarWidth]
    rw [←deg,show n+2-1=n+1 by omega]
    ring
  have Xp : 0<X := Xeq ▸ mul_pos (mul_pos (by norm_num) (pow_pos jr _))
    (div_pos (mul_pos Sr (Nat.cast_pos.mpr hp)) qr)
  have Teq : T=S*(h:ℝ)/q := by
    dsimp only [T]
    rw [Xeq]
    field_simp [jr.ne'] <;> ring
  have ⟨Tp,Th,paid,poly⟩ := price h X hp hN Xp spread
  have z0 : 0≤z := by dsimp only [z,OriginalMainProxyRadial.threshold];positivity
  have nSmall := (guard q qp qY).2.1
  have bnoise : (v.2:ℝ)≤(σ:ℝ)/(2*N.size) := by
    have Vp : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have hroot : (2:ℝ)≤sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have vbound : (v.2:ℝ)≤(V:ℝ)^2 := (Nat.cast_le.mpr bU).trans (le_self_pow₀ Vp (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jr)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right vbound (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot jr.le) (by positivity)
      _ ≤ _ := noiseRoom
  have fit := FifthOwnProxyLaw.kernelFactor (show 2000≤(N.size:ℝ) by exact_mod_cast big)
    (deg.symm ▸ nSmall) (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) (Nat.cast_pos.mpr vb) bnoise
  have flat := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) Th).trans GaussianContent.flatTwo
  have stripAt (R₀ : ScalarConditioned.Root) (rQ : R₀.q=(q:ℤ)) (rH : R₀.h.natAbs=h) :
      FibreWeights.conditioned (CoefficientLaw.raw (σ:ℝ)) (ScalarCoefficientPlane.target n v.1 v.2)
        R₀.allowed (fun l=>strip z (R₀.divide l).natAbs)≤4*((h:ℝ)/T+2*z/T) := by
    have width : FifthSourceIdealPair.dividedWidth R₀ S=T := by
      dsimp only [FifthSourceIdealPair.dividedWidth]
      rw [rH,rQ,Int.cast_natCast,Teq]
    have b := scalarStrip (n:=n) R₀ sp vb vv.primitive fit.1 fit.2 z z0
    dsimp only at b
    rw [width,rH] at b
    exact b Tp flat
  have idealBound : ideal (Q:=Q) (r:=r) N f s B≤4*((h:ℝ)/T+2*z/T) := by
    rcases kind with rfl|⟨pr,qa⟩
    · simp only [ideal,if_pos rfl]
      have h0 : FifthSourceIdealPair.multiplier Q r v≠0 := by
        rw [FifthSourceUnit.step] at hn
        exact neg_ne_zero.mp hn
      let A₀ := ownRoot (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v) h0
      rw [ownScalarEq f v h0 _ (strip z)]
      apply stripAt A₀ rfl
      change (FifthSourceIdealPair.multiplier Q r v).natAbs=(FifthSourceUnit.step Q r v).natAbs
      rw [FifthSourceUnit.step,Int.natAbs_neg]
    · letI : Fact q.Prime := ⟨pr⟩
      have q2 : 2<q := qmin.trans_le qa
      have ad := adm.resolve_left pr.ne_one
      simp only [ideal,if_neg pr.ne_one]
      rw [OriginalMainScalarObservation.rootLaw f q2 ad vv (strip z)]
      exact stripAt _ (OriginalMainScalarObservation.actual f q2 ad vv).1
        (OriginalMainScalarObservation.actual f q2 ad vv).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun b=>⟨b.1,qmin.trans_le b.2⟩)
  have data := transfer n q Q r deg qY qKind f s adm B (fun x=>by
    have b := stripBounds z (FifthChildPointCase.value q Q r f v x)
    exact (abs_of_nonneg b.1).le.trans b.2)
  have mp : 0<mass (Q:=Q) (r:=r) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) qr)).trans_le data.1
  have debt := precision q qp (guard q qp qY).2.2.1 (exp (-H N)) (by simp)
  have pow1 : (D N)^(-8*IntegerInputScales.B N)≤1 := by
    have b : 0≤IntegerInputScales.B N := by unfold IntegerInputScales.B;positivity
    exact rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [b])
  have short : finite (Q:=Q) (r:=r) N f s B≤exp (-(18000*L N)) := by
    have small := debt.trans (mul_le_of_le_one_right (sq_nonneg (exp (-H N))) pow1)
    have first := (sub_le_iff_le_add.mp (abs_le.mp data.2.2).2)
    change 4*((h:ℝ)/T+2*z/T)+(exp (-H N))^2≤exp (-(18000*L N)) at paid
    exact first.trans ((add_le_add small idealBound).trans (by rw [add_comm]; exact paid))
  have δ0 : 0≤δ := refNonneg _ _ _
  have pw (c : Fin (n+2)→ℤ) : (A c)^2≤64*δ^2+(exp (18000*L N)*δ^2)*B c := by
    let m := FifthChildPointCase.value q Q r f v c
    have C := cap q h v.2 τ o qp qY hp hL hV bL bU t0 t1' m
    have A0 : 0≤A c := C.2.1
    by_cases small : (m:ℝ)≤z
    · have Ax : A c≤exp (9000*L N)*δ := C.2.2.trans (mul_le_mul_of_nonneg_right poly δ0)
      rw [show B c=1 from if_pos small,mul_one]
      calc
        _ ≤ (exp (9000*L N)*δ)^2 := pow_le_pow_left₀ A0 Ax 2
        _ = exp (18000*L N)*δ^2 := by rw [mul_pow,pow_two (exp _),←exp_add];congr 2;ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _))
    · have Ax : A c≤8*δ := regular q h v.2 τ o qp qY hp hL hV bL bU t0 t1' m (lt_of_not_ge small)
      rw [show B c=0 from if_neg small,mul_zero,add_zero,←show (8*δ)^2=64*δ^2 by ring]
      exact pow_le_pow_left₀ A0 Ax 2
  have final : finite (Q:=Q) (r:=r) N f s (fun c=>(A c)^2)≤
      finite (Q:=Q) (r:=r) N f s (fun _=>64*δ^2)+(exp (18000*L N)*δ^2)*finite (Q:=Q) (r:=r) N f s B := by
    have h := AuxiliarySquareExpansion.mono (Q:=Q) (r:=r) j0 f s mp.le pw
    rw [AuxiliarySquareExpansion.add] at h
    rw [finiteScale (Q:=Q) (r:=r) (N:=N) f s (exp (18000*L N)*δ^2) B] at h
    exact h
  have init := AuxiliarySquareExpansion.constant (Q:=Q) (r:=r) j0 f s mp
    (mul_nonneg (by norm_num : (0:ℝ)≤64) (sq_nonneg δ))
  have tail := mul_le_mul_of_nonneg_left short (mul_nonneg (exp_pos (18000*L N)).le (sq_nonneg δ))
  have same : exp (18000*L N)*δ^2*exp (-(18000*L N))=δ^2 := by
    rw [mul_right_comm,←exp_add]
    simp
  rw [same] at tail
  change finite (Q:=Q) (r:=r) N f s (fun c=>(A c)^2)≤65*δ^2
  linarith only [init,final,tail]

open AuxiliaryOriginalMoment (avg avgMono avgAdd avgScale count)
open AuxiliaryFieldGeometry AuxiliaryTaggedEnergy

/-- Original observed count, with the actual rational tag and physical
point test. It lies between zero and the realized rational population. -/
def hits {e n q : ℕ} (R : Row) (N p : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (o : Request e)
    (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
    (alphabet d (value R.width) N) Q r s,
      (test o).read (FifthChildPointCase.value q Q r (f Q r) v x)

def weight {n q : ℕ} (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q : ℕ) (t : ℕ×ZMod q) :=
  (q:ℝ)*mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2

theorem hitsRange {e n q : ℕ} (R : Row) (N p : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (o : Request e)
    (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) :
    0≤hits R N p f o Q r s x ∧
    hits R N p f o Q r s x≤count q p (alphabet mainD a N) (height d N)
      (alphabet d (value R.width) N) Q (r,s) := by
  unfold hits
  refine ⟨sum_nonneg (fun _ _=>(test o).unit _ |>.1),?_⟩
  exact (sum_le_sum (fun _ _=>(test o).unit _ |>.2)).trans_eq (by simp [count])

private theorem proxySum {n q Q r N : ℕ} (j0 : 0<N.size)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (mp : 0<mass (Q:=Q) (r:=r) N f s)
    (P : Finset (ℕ×ℕ)) (A : (ℕ×ℕ)→(Fin (n+2)→ℤ)→ℝ) (d : ℝ)
    (point : ∀v∈P,finite (Q:=Q) (r:=r) N f s (fun x=>(A v x)^2)≤65*d^2) :
    finite (Q:=Q) (r:=r) N f s (fun x=>(∑v∈P,A v x)^2)≤65*d^2*(P.card:ℝ)^2 := by
  have first := AuxiliarySquareExpansion.mono (Q:=Q) (r:=r) j0 f s mp.le
    (fun x=>sq_sum_le_card_mul_sum_sq (s:=P) (f:=fun v=>A v x))
  rw [finiteScale,AuxiliarySquareExpansion.sum] at first
  have b := mul_le_mul_of_nonneg_left (sum_le_sum point) (Nat.cast_nonneg P.card)
  exact first.trans (b.trans_eq (by simp only [sum_const,nsmul_eq_mul];ring))

/-- The positive second moment integrates over every original rational
environment and coefficient tape, including deficient populations and
unmarked coefficient exhaustion. -/
theorem numerator (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let m := AuxiliaryTwentyReferences.ref R N q p
    let b := AuxiliaryLocalCount.envelope R N q p o.ask
    let f := base.form
    let Z := hits R N p f o.ask
    avg q M (fun Q t=>weight N f Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
      (fun x=>(Z Q t.1 t.2 x)^2))≤(4*(D N)^(-7*B N)+15600)*(m*b)^2 := by
  filter_upwards [point rh row ω ω0,AuxiliaryLocalCount.original rh grh row ω ω0,
    AuxiliaryRationalSquare.prices rh grh row,AuxiliaryFiniteTransfer.original row,
    requestCaps row,(AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0] with N point signed rational transfer caps qmin j0
  intro n q p inst deg pp tag pc kind req rough B₂ mon irr bd base o M m b f Z
  let V := alphabet d (value R.width) N
  let y := alphabet mainD a N
  let P := AuxiliaryTaggedPoints.points q p y M V
  let T := m*b
  let D₂ := (D N)^(-7*B N)
  let A := fun Q r v x=>proxy N (FifthSourceUnit.step Q r v).natAbs o.ask
    (AuxiliaryPointDensity.radius d N q Q r v) (FifthChildPointCase.value q Q r (f Q r) v x)
  let F := fun Q r v x=>AuxiliaryOriginalPair.residual N (FifthSourceUnit.step Q r v).natAbs o.ask
    (AuxiliaryPointDensity.radius d N q Q r v) (FifthChildPointCase.value q Q r (f Q r) v x)
  let U := fun Q (t : ℕ×ZMod q)=>weight N f Q t*
    finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun x=>(∑v∈P Q t.1 t.2,F Q t.1 v x)^2)
  let cnt := count q p y M V
  have qp := NeZero.pos q
  have qY := (caps q p qp pp req).2.1
  obtain ⟨_,mp,_,cm,_⟩ := rational q p pp pc kind req
  obtain ⟨room,signedBound⟩ := signed n q p deg pp tag pc kind req rough B₂ mon irr bd base o
  have bp := pos_of_mul_pos_right ((exp_pos _).trans_le room) mp.le
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      weight N f Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
        (fun x=>(Z Q t.1 t.2 x)^2)≤2*U Q t+(390*b^2)*(cnt Q t)^2 := by
    have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
    have ok : q=1 ∨ admissible q Q t.1 t.2 := by
      rcases kind with h|⟨pr,_⟩
      · exact Or.inl h
      · letI : Fact q.Prime := ⟨pr⟩
        exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
    have so := transfer n q Q t.1 deg qY (kind.imp_right (fun h=>⟨h.1,qmin.trans_le h.2⟩))
      (f Q t.1) t.2 ok (fun _=>0) (by simp)
    have massp : 0<mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2 :=
      (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le so.1
    have W0 : 0≤weight N f Q t := mul_nonneg (Nat.cast_nonneg q) massp.le
    have C := proxySum (Q:=Q) (r:=t.1) j0 (f Q t.1) t.2 massp (P Q t.1 t.2) (A Q t.1) b
      (fun v hv => (point n q p Q t.1 deg pp kind req hQ hr (f Q t.1) t.2 ok v hv o).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (refNonneg _ _ _)
          (AuxiliaryLocalCount.bound R N q p o.ask t.2 hQ hr hv) 2) (by norm_num)))
    have split (x : Fin (n+2)→ℤ) : Z Q t.1 t.2 x =
        (∑v∈P Q t.1 t.2,F Q t.1 v x)+(∑v∈P Q t.1 t.2,A Q t.1 v x) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro v _
      simp [hits,Z,A,F,proxy]
    have cmp := AuxiliarySquareExpansion.mono (Q:=Q) (r:=t.1) j0 (f Q t.1) t.2 massp.le
      (fun x=>show (Z Q t.1 t.2 x)^2≤2*(∑v∈P Q t.1 t.2,F Q t.1 v x)^2+
        2*(∑v∈P Q t.1 t.2,A Q t.1 v x)^2 by
        rw [split x]
        nlinarith only [sq_nonneg ((∑v∈P Q t.1 t.2,F Q t.1 v x)-(∑v∈P Q t.1 t.2,A Q t.1 v x))])
    rw [AuxiliarySquareExpansion.add,finiteScale,finiteScale] at cmp
    apply (mul_le_mul_of_nonneg_left cmp W0).trans
    let w := weight N f Q t
    have bound : w≤3 := so.2.1
    have s := mul_le_mul_of_nonneg_left C (mul_nonneg W0 (by norm_num : (0:ℝ)≤2))
    have z := mul_le_mul_of_nonneg_right bound (show 0≤2*(65*b^2*(cnt Q t)^2) by positivity)
    change w*(2*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun x=>(∑v∈P Q t.1 t.2,F Q t.1 v x)^2) +
      2*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun x=>(∑v∈P Q t.1 t.2,A Q t.1 v x)^2))≤_
    change 0≤w at W0
    change w*2*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun x=>(∑v∈P Q t.1 t.2,A Q t.1 v x)^2)≤
      w*2*(65*b^2*(cnt Q t)^2) at s
    change _≤2*(w*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
      (fun x=>(∑v∈P Q t.1 t.2,F Q t.1 v x)^2))+(390*b^2)*(cnt Q t)^2
    nlinarith only [s,z]
  have all := avgMono (q:=q) (M:=M) per
  rw [avgAdd,avgScale,avgScale] at all
  refine all.trans ?_
  change avg q M U≤2*D₂*T^2 at signedBound
  have one := mul_le_mul_of_nonneg_left signedBound (by norm_num : (0:ℝ)≤2)
  have two := mul_le_mul_of_nonneg_left cm (mul_nonneg (by norm_num : (0:ℝ)≤390) (sq_nonneg b))
  exact (add_le_add one two).trans_eq (by dsimp only [D₂,T];ring)


open OriginalMainOrdinaryWindows

private theorem widthFloor {R : Row} (row : R∈table) : (1/2:ℝ)<AuxiliaryPrintedProfile.value R.width := by
  have law := realRow row
  have ratio := ratioBounds row
  have charge : AuxiliaryPrintedProfile.value R.parent≤z R := by
    change ((units R.parent:ℚ):ℝ)≤((AuxiliaryPrintedProfile.charge R:ℚ):ℝ)
    apply Rat.cast_le.mpr
    unfold AuxiliaryPrintedProfile.charge
    exact le_add_of_nonneg_right (by split <;> first | exact (rowFits row).2.1.le | exact le_rfl)
  have penalty : 0<1/d/(3*a) :=
    div_pos (one_div_pos.mpr constants.1) (mul_pos (by norm_num) constants.2.1)
  linarith only [law.2.2.2.2.1,law.2.2.2.2.2.1,ratio.2.2.1,charge,penalty]

private theorem auxiliaryRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p P Q r : ℕ),0<q → 0<p → 0<P →
    q≤alphabet mainD 2048 N → P≤alphabet mainD 2048 N →
    Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
    ∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
      (alphabet d (value R.width) N) Q r s,
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X₀ := AuxiliaryPointDensity.radius d N q Q r v
    let X := X₀/(P:ℝ)
    let T := X/(8*(N.size:ℝ)^11)
    let Y := levelY (exponent R N)
    let u := log ((⌊X₀⌋₊:ℝ)/P)/Y
    let k := ⌈u⌉₊
    let f := smallWidth N.size k
    let len := PhysicalCentralRows.length ((N.size:ℝ)*(f*T))
    let y := (2^exponent R N:ℕ)
    let dens := FixedContentBand.dens (exponent R N) ⌊X₀⌋₊ P
    ∀(c : ℝ) (j : ℕ),j.Coprime h → |c|≤X/2 →
    4≤T ∧ T/64≤((k*len:ℕ):ℝ) ∧ ((k*len:ℕ):ℝ)≤T/32 ∧
    ∀i<k,let x := start c T len i
      ((len:ℝ)/h)*dens/8≤∑m∈ProgressionSieve.progression (x+1) len h j,ScalarPopulations.ordinary y m := by
  obtain ⟨C,C0,phase⟩ := OrdinaryUnitWindowMobius.pricedPhase rh grh
  obtain ⟨u₀,phase⟩ := eventually_atTop.mp phase
  filter_upwards [window rh row 0 (1/1000) u₀ le_rfl (by norm_num), AuxiliarySignedScales.scales row,
    saddleScale 20 1 (by norm_num), overhead, AuxiliarySignedScales.priced row, OriginalMainNearScale.rowLengths C C0,
    OriginalMainOrdinaryEulerPrices.prices,OriginalMainOrdinaryTailPrices.prices,
    (alphabetScale d (value R.width) constants.1 (realRow row).1).eventually (lt_mem_nhds (widthFloor row)),
    (AuxiliaryCroppedDensity.cutoffWork d (value R.width) constants.1 (realRow row).1).eventually (gt_mem_nhds zero_lt_one),
    AuxiliaryFieldGeometry.logHeightBound d constants.1,FifthOwnRationalPopulation.workTop.eventually_ge_atTop 1,
    timeTop.eventually_ge_atTop 120,scaleTop.eventually_ge_atTop 1,InputDegreeScale.sizeTop.eventually_gt_atTop 0]
    with N anchors scales saddles overheadBounds spectral rowPrice euler tails vLo vHi mHi Wbig Hbig a1 jp0
  intro q p P Q r qp pp Pp qY PY hQ hr s v hv h X₀ X T Y u k f len y d₀ c j unit center
  let d := d₀
  let V := alphabet AuxiliaryPrintedProfile.d (value R.width) N
  let M := height AuxiliaryPrintedProfile.d N
  let t := (v.1:ℝ)/v.2
  let z := (⌊X₀⌋₊:ℝ)/P
  let A := 512*(N.size:ℝ)^11*(k:ℝ)
  let e' := exponent R N
  let β := SmoothRatios.saddle e' (u*Y)
  let g := OriginalMainOrdinaryTailPrices.cutoff N
  let R₀ := PhysicalPointTest.Request.ordinary (e:=e')
  let a := j
  have vd : PointData q (max (alphabet mainD AuxiliaryPrintedProfile.a N) p) M V Q r s v := by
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
    have degree : 0<degree AuxiliaryPrintedProfile.d N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (Nat.cast_pos.mpr jp0) _)) (Nat.cast_pos.mpr (Nat.pow_pos (by decide))))
      (Nat.cast_pos.mpr hp)) (pow_pos (Nat.cast_pos.mpr vb) _))
      (zero_lt_one.trans_le (FifthHighEndpoint.rowLower degree t))) (Nat.cast_pos.mpr qp)
  have Xp : 0<X := div_pos X₀p pr
  obtain ⟨zNat0,_pz,ul,uh,uGood,_,dl₀⟩ := anchors q h v.2 P t X₀ qp hp Pp qY PY hL hVR bL bU t0 t1'
    (by rw [rpow_zero,mul_one]; exact div_le_self X₀p.le (by norm_num)) le_rfl
  have x0 : 0≤rootScale N := zero_le_one.trans a1
  have uz : rootScale N/10≤u := (div_le_self x0 (by norm_num)).trans ul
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
    have logX : log X = log X₀ - log (P:ℝ) := log_div X₀p.ne' pr.ne'
    rw [mul_one_div, logX]
    ring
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
    have c : 1/AuxiliaryPrintedProfile.d≤1 := by norm_num [AuxiliaryPrintedProfile.d,delta,units,OneNorm.Auxiliary.scale,OneNorm.Auxiliary.degreeScale]
    linarith only [lg,logSize hp,a,b,c,mul_le_mul_of_nonneg_right c (zero_le_one.trans Wbig),Wbig]
  have ej := euler y h u Y β hp hN uz uu (by linarith only [YL,Hp]) βL β1 βgap
  have zp : 0<z := div_pos (Nat.cast_pos.mpr zNat0) pr
  have xEq : exp (u*Y)=z := by
    have id : u*Y=log z := div_mul_cancel₀ _ Yp.ne'
    rw [id,exp_log zp]
  have dl' : exp (-(966/1000:ℝ)*H N)≤d := by
    have rate : AuxiliaryDividedAnchors.ratio R/3+1/1000≤(966/1000:ℝ) := by
      linarith only [(ratioBounds row).2.1]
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
    have val : exp (-H N)*4≤exp (-(966/1000:ℝ)*H N) := by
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


private theorem scalarObservation {n q Q r N y M V : ℕ} (f : FieldIncidences.Form (n+2))
    (s : ZMod q) {v : ℕ×ℕ} (vv : PointData q y M V Q r s v)
    (qKind : q=1 ∨ q.Prime ∧ 2<q) (adm : q=1 ∨ admissible q Q r s) :
    ∃R₀ : ScalarConditioned.Root, R₀.q=(q:ℤ) ∧
      R₀.h=FifthSourceIdealPair.multiplier Q r v ∧ R₀.F=FieldIncidences.evaluation f v ∧
      ∀G : ℕ→ℝ, ideal (Q:=Q) (r:=r) N f s (fun x=>G (FifthChildPointCase.value q Q r f v x))=
        FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ))
          (ScalarCoefficientPlane.target n v.1 v.2) R₀.allowed (fun l=>G (R₀.divide l).natAbs) := by
  rcases qKind with rfl|⟨pr,q2⟩
  · have hn := (stepPositive vv).ne'
    rw [FifthSourceUnit.step] at hn
    have h0 := neg_ne_zero.mp hn
    refine ⟨ownRoot (FieldIncidences.evaluation f v) _ h0,rfl,rfl,rfl,?_⟩
    intro G
    simp only [ideal,if_pos rfl]
    exact ownScalarEq f v h0 _ G
  · letI : Fact q.Prime := ⟨pr⟩
    let R₀ := FifthChildAnyModulus.scalarRoot f q2 (adm.resolve_left pr.ne_one) vv
    refine ⟨R₀,rfl,rfl,rfl,?_⟩
    intro G
    simp only [ideal,if_neg pr.ne_one]
    exact OriginalMainScalarObservation.rootLaw f q2 (adm.resolve_left pr.ne_one) vv G

private theorem scalarCoreLower {n : ℕ} {v : ℕ×ℕ} {σ : ℝ} (R₀ : ScalarConditioned.Root)
    (sp : 1≤σ) (vb : 0<v.2) (prim : v.1.Coprime v.2)
    (fine : FifthSourceIdealPair.scalarError v σ<1)
    (factor : (1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)≤2)
    (G : ℕ→ℝ) (range : ∀m,0≤G m ∧ G m≤1) :
    let S := FifthSourceIdealPair.scalarWidth n v σ
    let T := FifthSourceIdealPair.dividedWidth R₀ S
    let h := (R₀.h.natAbs:ℝ)
    let c := FifthSourceIdealPair.center R₀
    let J := GaussianSlice.window T h R₀.x₀ c 4
    0<T → thetaError (T/h)≤1/2 →
    exp (-(16*Real.pi))*(∑i∈J,G (PhysicalCentralRows.physical R₀.x₀ R₀.h.natAbs i).natAbs)/(4*(T/h))≤
      FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
        R₀.allowed (fun j=>G (R₀.divide j).natAbs) := by
  intro S T h c J Tp flat
  have hp : 0<h := Nat.cast_pos.mpr (Int.natAbs_pos.mpr R₀.hn)
  let F := fun j : ℤ => G j.natAbs
  have g := OriginalMainScalarObservation.gaussianLower Tp hp R₀.x₀ c flat J
    (fun _ hi=>(GaussianSlice.windowIff hp _).mp hi)
    (fun i=>F (PhysicalCentralRows.physical R₀.x₀ R₀.h.natAbs i)) (fun _=>range _)
  have tilt := OriginalMainScalarObservation.scalarLower (n:=n) v vb prim sp R₀ fine factor F (fun _=>range _)
  dsimp only at tilt
  rw [OriginalMainScalarObservation.oriented R₀ S F] at tilt
  exact ((mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤1/2)).trans tilt).trans_eq' (by dsimp only [F];ring)


def lowerConstant : ℝ := OriginalMainScalarObservation.scalarConstant (1/512)

theorem lowerConstant_pos : 0<lowerConstant :=
  div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)

theorem meanAt (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    ∀Q∈fieldPrimes (height d N),∀r∈offsets (height d N),∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
    ∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
      (alphabet d (value R.width) N) Q r s,
    let δ := AuxiliaryLocalCount.density N q Q r o.ask v
    lowerConstant*δ≤finite (Q:=Q) (r:=r) N (base.form Q r) s
      (fun x=>(test o.ask).read (FifthChildPointCase.value q Q r (base.form Q r) v x)) := by
  filter_upwards [auxiliaryRows rh grh row,AuxiliaryFixedCenter.center,
    AuxiliaryActualBudget.space d (value R.width) constants.1 (realRow row).1,
    AuxiliaryCellCalibration.bandFloor rh grh row 0 ω (1/1000) (by norm_num) ω0 (by norm_num),
    stripPrices, AuxiliarySignedScales.priced row, AuxiliarySignedScales.scales row,requestCaps row,
    AuxiliaryGaussianTail.room _ (realRow row).1,AuxiliaryFiniteTransfer.guards row,
    AuxiliaryFiniteTransfer.original row,OriginalSignedRootTape.precisionRate 1 (by norm_num),
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    timeTop.eventually_ge_atTop (max 1 (-log lowerConstant)),geometry]
    with N rows centers space density price spec scales caps noiseRoom guard transfer precision qmin big late geo
  intro n q p inst deg pp tag kind req rough B₂ mon irr bd base o Q hQ r hr s adm v hv δ
  let f := base.form Q r
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := AuxiliaryPointDensity.radius d N q Q r v
  have H0 : 0≤H N := zero_le_one.trans ((le_max_left _ _).trans late)
  let M := height d N
  let V := alphabet d (value R.width) N
  let y := alphabet mainD a N
  let σ := noise N
  let τ := (v.1:ℝ)/v.2
  let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let T := X/(8*(N.size:ℝ)^11)
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have hL : (M:ℝ)*(V:ℝ)/8≤h := AuxiliaryOriginalPair.stepLower vv
  have hV : h≤M*V := stepBound vv
  have hN := hV.trans scales.2.2.2.2.2.2.2
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have t1' : τ≤1 := t1.trans (by norm_num)
  have bU := denominatorLe vv.denominator
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vv.below
  have qp := NeZero.pos q
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qY := (caps q p qp pp req).2.1
  have P1 : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have K1 : (1:ℝ)≤8*(V:ℝ)^2 := by
    have z : (1:ℝ)≤(V:ℝ)^2 := one_le_pow₀ (n := _) (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)))
    linarith only [z]
  have spectral := spec q p 1 Q r qp pp (by decide) qY P1 hQ hr s v hv 1 zero_lt_one K1
  change (workScale N+rootScale N*levelY (exponent R N))/10≤15*log X-33*log ((h:ℝ)*1)-15*log ((1:ℕ):ℝ) at spectral
  simp only [Nat.cast_one,log_one,mul_zero,sub_zero,mul_one] at spectral
  have Y0 : 0≤levelY (exponent R N) := (mul_nonneg (by norm_num) H0).trans scales.1
  have ay : 0≤rootScale N*levelY (exponent R N) :=
    mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) Y0
  have lh := log_nonneg (Nat.one_le_cast.mpr hp)
  have spread : workScale N/150≤log X-log (h:ℝ) := by linarith only [spectral, ay, lh]
  have j0 : 0<N.size := (by decide : 0<2000).trans_le big
  have jr : 0<(N.size:ℝ) := Nat.cast_pos.mpr j0
  have sp : 1≤(σ:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have Sr : 0<S := by
    dsimp only [S,FifthSourceIdealPair.scalarWidth]
    exact mul_pos (zero_lt_one.trans_le sp) (mul_pos (pow_pos (Nat.cast_pos.mpr vb) _)
      (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have Xeq : X=8*(N.size:ℝ)^11*(S*(h:ℝ)/q) := by
    dsimp only [X,AuxiliaryPointDensity.radius,outer,S,FifthSourceIdealPair.scalarWidth]
    rw [←deg,show n+2-1=n+1 by omega]
    ring
  have Xp : 0<X := Xeq ▸ mul_pos (mul_pos (by norm_num) (pow_pos jr _))
    (div_pos (mul_pos Sr (Nat.cast_pos.mpr hp)) qr)
  have Teq : T=S*(h:ℝ)/q := by
    dsimp only [T]
    rw [Xeq]
    field_simp [jr.ne'] <;> ring
  obtain ⟨Tp,Th,_,_⟩ := price h X hp hN Xp spread
  have nSmall := (guard q qp qY).2.1
  have bnoise : (v.2:ℝ)≤(σ:ℝ)/(2*N.size) := by
    have Vp : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have hroot : (2:ℝ)≤sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have vbound : (v.2:ℝ)≤(V:ℝ)^2 := (Nat.cast_le.mpr bU).trans (le_self_pow₀ Vp (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jr)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right vbound (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot jr.le) (by positivity)
      _ ≤ _ := noiseRoom
  have fit := FifthOwnProxyLaw.kernelFactor (show 2000≤(N.size:ℝ) by exact_mod_cast big)
    (deg.symm ▸ nSmall) (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) (Nat.cast_pos.mpr vb) bnoise
  have flat := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) Th).trans GaussianContent.flatTwo
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  obtain ⟨R₀,rq,rh₀,rf,equality⟩ := scalarObservation (N:=N) f s vv qKind adm
  have rH : R₀.h.natAbs=h := by
    change _=(FifthSourceUnit.step Q r v).natAbs
    rw [rh₀,FifthSourceUnit.step,Int.natAbs_neg]
  have divWidth : FifthSourceIdealPair.dividedWidth R₀ S=T := by
    unfold FifthSourceIdealPair.dividedWidth
    rw [rH,rq,Int.cast_natCast,Teq]
  let c := FifthSourceIdealPair.center R₀
  let G := (test o.ask).read
  have range (m : ℕ) : 0≤G m ∧ G m≤1 := (test o.ask).unit m
  obtain ⟨anchor,digits,bits,eval,poly⟩ := base.valid Q hQ r hr
  change FifthWindowCase.baseForm 2 f=B₂ at poly
  have roughF : IsCoprime R₀.F R₀.h := by
    rw [rf,rh₀]
    exact (FifthChildPointCase.unitOfCoprimeHeight space.2 hQ s vv f
      (AuxiliaryTaggedPoints.coprimeHeight s pp tag rough hv) eval
      (FifthSourceUnit.binaryParity f v vv.primitive (by omega)
        (by rw [poly];exact irr) (by rw [poly];exact mon) (by rw [poly];exact bd)))
  have unitR : IsCoprime R₀.x₀ (h:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    have z := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit R₀ roughF)
    change R₀.x₀.natAbs.gcd R₀.h.natAbs=1 at z
    change R₀.x₀.natAbs.gcd h=1
    exact rH ▸ z
  have cent : |c|≤X/2 := by
    change |(R₀.F:ℝ)/(R₀.q:ℝ)|≤X/2
    rw [rq,rf,Int.cast_natCast]
    change |(FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) v:ℝ)/q|≤_
    rw [FifthSourcePairCase.evaluate,deg]
    exact centers q (max y p) V Q r (base.c Q r) (base.e Q r) s v qp hQ hr vv (deg ▸ anchor) (deg ▸ digits) bits
  have dL : exp (-H N)≤δ := by
    have z := density q h v.2 τ X o qp qY hp hL hV bL bU t0 t1'
      (by simpa only [rpow_zero,mul_one,X,AuxiliaryPointDensity.radius,h,τ] using
        (div_le_self Xp.le (by norm_num : (1:ℝ)≤2))) le_rfl
    have hrate : AuxiliaryDividedAnchors.ratio R/3+1/1000≤(1:ℝ) := by
      linarith only [(ratioBounds row).2.1]
    have lower : exp (-H N)≤exp (-((AuxiliaryDividedAnchors.ratio R/3+1/1000)*H N)) := by
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hrate H0]
    exact lower.trans z.2
  have core : (1/512:ℝ)*δ*(T/h)≤∑i∈GaussianSlice.window T h R₀.x₀ c 4,
      G (PhysicalCentralRows.physical R₀.x₀ h i).natAbs := by
    have rowAt (P : ℕ) (Pp : 0<P) (PU : P≤parentCap R N) (w : ℤ) (unit : IsCoprime w (h:ℤ)) :
        (1/512:ℝ)*FixedContentBand.dens (exponent R N) ⌊X⌋₊ P*((T/(P:ℝ))/h)≤
          ∑i∈GaussianSlice.window (T/(P:ℝ)) h w (c/P) 4,
          ScalarPopulations.ordinary (2^exponent R N) (PhysicalCentralRows.physical w h i).natAbs := by
      let cp := c/(P:ℝ)
      let ap := PhysicalCentralRows.residue (reflect cp*w) h
      have reflectS : reflect cp=1 ∨ reflect cp= -1 := by unfold reflect;split;exact Or.inl rfl;exact Or.inr rfl
      have cop : h.Coprime w.natAbs := by
        have z := Int.isCoprime_iff_gcd_eq_one.mp unit
        rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast,Nat.gcd_comm] at z
        exact z
      have apUnit : ap.Coprime h := by
        have z := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0) cop rfl (reflect cp) reflectS
        exact (by simpa only [mul_zero,sub_zero,Nat.mul_one,ap] using z : h.Coprime ap).symm
      have Pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
      have center : |cp|≤(X/(P:ℝ))/2 := by
        dsimp only [cp];rw [abs_div,abs_of_pos Pr]
        exact (div_le_div_of_nonneg_right cent Pr.le).trans_eq (by ring)
      have z := rows q p P Q r qp pp Pp qY (PU.trans scales.2.2.2.2.1) hQ hr s v hv cp ap apUnit center
      let u := log ((⌊X⌋₊:ℝ)/P)/levelY (exponent R N)
      let k := ⌈u⌉₊
      let Tc := (X/(P:ℝ))/(8*(N.size:ℝ)^11)
      let len := PhysicalCentralRows.length ((N.size:ℝ)*(smallWidth N.size k*Tc))
      have Teq' : Tc=T/(P:ℝ) := by dsimp only [Tc,T];ring
      let dp := FixedContentBand.dens (exponent R N) ⌊X⌋₊ P
      have d0 : 0≤dp := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [←Teq']
      exact lowerFromRows w h k len hp cp Tc dp _ (fun m =>
        (PhysicalSignedPhase.Test.unit (.ordinary (y:=2^exponent R N)) m).1)
        z.1 d0 z.2.2.1 z.2.1 z.2.2.2
    cases o with
    | ordinary =>
      simpa [G,δ,AuxiliaryLocalCount.density,Mode.ask,PhysicalPointTest.ref,PhysicalPointTest.test,PhysicalSignedPhase.Test.read]
        using rowAt 1 (by decide) (Nat.pow_pos (by decide)) R₀.x₀ unitR
    | octave P wt lo hi wp =>
      have prime (j : ℕ) (hj : j∈CompleteBandMoment.band P) : j.Prime := (mem_filter.mp hj).2
      have nonneg (j : ℕ) (hj : j∈CompleteBandMoment.band P) : 0≤wt j := ω0.le.trans (wp j hj).1
      have cnt := CompleteBandScalarInjection.completeCore wt nonneg h (2^exponent R N) R₀.x₀ T c (1/512)
        (FixedContentBand.dens (exponent R N) ⌊X⌋₊) prime hp (by
          intro j hj w a hold
          have b := (mem_filter.mp hj).1
          obtain ⟨l,m,one⟩ := unitR
          have unit : IsCoprime w (h:ℤ) := ⟨l*j,m-l*a,by linear_combination one+l*hold⟩
          exact rowAt j (prime j b).pos ((mem_Ioc.mp (mem_filter.mp b).1).2.trans hi) w unit)
      exact (show (1/512:ℝ)*_*(T/h)≤_ by rw [mul_right_comm];exact cnt)
  let J := GaussianSlice.window T h R₀.x₀ c 4
  have raw := scalarCoreLower R₀ sp vb vv.primitive fit.1 fit.2 G range
  dsimp only at raw
  rw [divWidth,rH] at raw
  have idealLower : exp (-(16*Real.pi))*(∑i∈J,G (PhysicalCentralRows.physical R₀.x₀ h i).natAbs)/(4*(T/h))≤
      ideal (Q:=Q) (r:=r) N f s (fun x=>G (FifthChildPointCase.value q Q r f v x)) := by
    rw [equality G]
    exact raw Tp flat
  have rate : 2*lowerConstant*δ≤ ideal (Q:=Q) (r:=r) N f s (fun x=>G (FifthChildPointCase.value q Q r f v x)) := by
    have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left core (exp_pos (-(16*Real.pi))).le)
      (mul_nonneg (by norm_num : (0:ℝ)≤4) (div_nonneg Tp.le (Nat.cast_nonneg h)))
    have eq : exp (-(16*Real.pi))*((1/512:ℝ)*δ*(T/h))/(4*(T/h))=2*lowerConstant*δ := by
      unfold lowerConstant OriginalMainScalarObservation.scalarConstant
      have ratioPos : 0 < T/(h:ℝ) := div_pos Tp (Nat.cast_pos.mpr hp)
      rw [←mul_assoc _ _ (T/(h:ℝ)),mul_div_mul_right _ _ ratioPos.ne']
      ring
    rw [eq] at z
    exact z.trans idealLower
  have tape := transfer n q Q r deg qY qKind f s adm
    (fun x=>G (FifthChildPointCase.value q Q r f v x))
    (fun _=>by rw [abs_of_nonneg (range _).1];exact (range _).2)
  have rateD := precision q qp (guard q qp qY).2.2.1 (exp (-H N)) (by simp)
  have B0 : 0≤IntegerInputScales.B N := pow_nonneg (by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)]) 3
  have pow1 := rpow_le_one_of_one_le_of_nonpos geo.1 (show -8*IntegerInputScales.B N≤0 by linarith only [B0])
  have err := rateD.trans (mul_le_of_le_one_right (sq_nonneg _) pow1)
  have debt : (exp (-H N))^2≤lowerConstant*exp (-H N) := by
    rw [pow_two,←exp_add,←exp_log lowerConstant_pos,←exp_add,exp_le_exp]
    linarith only [(le_max_right _ _).trans late]
  have pay := debt.trans (mul_le_mul_of_nonneg_left dL lowerConstant_pos.le)
  have fin := (abs_le.mp (tape.2.2.trans err)).1
  change lowerConstant*δ≤_
  linarith only [rate,fin,pay]


private theorem admissibleLabel {q M Q : ℕ} [NeZero q] (kind : q=1 ∨ q.Prime)
    {t : ℕ×ZMod q} (ht : t∈labels q M Q) : q=1 ∨ admissible q Q t.1 t.2 := by
  rcases kind with eq|pr
  · exact Or.inl eq
  · letI : Fact q.Prime := ⟨pr⟩
    exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))

private theorem averageOneLower {q M : ℕ} [NeZero q] (kind : q=1 ∨ q.Prime)
    (qM : q≤3*M/4) (env : 0<envSize M) :
    (1:ℝ)/2≤avg q M (fun _ _=>1) := by
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have countOne (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) :
      (q:ℝ)/2≤∑s : ZMod q, if IsUnit ((r:ZMod q)-(Q:ZMod q)*s) then (1:ℝ) else 0 := by
    rcases kind with rfl|pr
    · have uv (s : ZMod 1) : IsUnit ((r:ZMod 1)-(Q:ZMod 1)*s) := by
        have e : (r:ZMod 1)-(Q:ZMod 1)*s=1 := Subsingleton.elim _ _
        rw [e]
        exact isUnit_one
      simp only [uv,ite_true,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card]
      norm_num
    · letI : Fact q.Prime := ⟨pr⟩
      let unit := FifthIncoming.fieldUnit q M Q qM
      have eq := FifthIncoming.fieldUnitVal qM hQ
      let root := (↑unit⁻¹ : ZMod q)*(r:ZMod q)
      have zeroIff (s : ZMod q) : ((r:ZMod q)-(Q:ZMod q)*s=0) ↔ s=root := by
        rw [sub_eq_zero,←eq]
        constructor
        · intro z
          dsimp only [root]
          rw [z,←mul_assoc,Units.inv_mul,one_mul]
        · intro z
          rw [z]
          dsimp only [root]
          rw [←mul_assoc,Units.mul_inv,one_mul]
      have same (s : ZMod q) :
          (if IsUnit ((r:ZMod q)-(Q:ZMod q)*s) then (1:ℝ) else 0) =
            if s∈(univ : Finset (ZMod q)).erase root then 1 else 0 := by
        simp only [isUnit_iff_ne_zero,ne_eq,zeroIff,mem_erase,mem_univ,and_true]
      simp_rw [same]
      rw [←sum_filter]
      have h : (univ : Finset (ZMod q)).filter (fun s=>s∈(univ : Finset (ZMod q)).erase root)=
          (univ : Finset (ZMod q)).erase root := by ext; simp
      rw [h,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ root),card_univ,ZMod.card,
        Nat.cast_sub pr.one_le,Nat.cast_one]
      have z : (2:ℝ)≤q := Nat.cast_le.mpr pr.two_le
      linarith only [z]
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) :
      ((offsets M).card:ℝ)*((q:ℝ)/2)≤∑_t∈labels q M Q,(1:ℝ) := by
    have z := sum_le_sum (s:=offsets M) (fun r _=>countOne Q hQ r)
    rw [labels,sum_filter,sum_product]
    simpa only [sum_const,nsmul_eq_mul] using z
  apply (le_div_iff₀ (mul_pos env qp)).mpr
  have z := sum_le_sum (s:=fieldPrimes M) per
  simp only [sum_const,nsmul_eq_mul] at z
  change _≤∑Q∈fieldPrimes M,∑_t∈labels q M Q,(1:ℝ)
  simp only [sum_const,nsmul_eq_mul]
  exact (by unfold envSize; ring : (1:ℝ)/2*(envSize M*(q:ℝ))=
    (fieldPrimes M).card*((offsets M).card*((q:ℝ)/2))).le.trans z

private theorem normalizeGlobal {T w mean s α C : ℝ}
    (Tp : 0<T) (αp : 0<α) (Cp : 0<C) (wl : (1:ℝ)/8≤w)
    (wu : w≤3) (m : (α/(32*C))*T≤mean) (sq : s≤15604*T^2) :
    (s/w)/(mean/w)^2≤8*15604/(α/(96*C))^2 := by
  have wp : 0<w := (by norm_num : (0:ℝ)<1/8).trans_le wl
  let k := α/(96*C)
  have kp : 0<k := div_pos αp (mul_pos (by norm_num) Cp)
  have lower : k*T≤mean/w := by
    apply (le_div_iff₀ wp).mpr
    calc
      _ ≤ (k*T)*3 := mul_le_mul_of_nonneg_left wu (mul_nonneg kp.le Tp.le)
      _ = (α/(32*C))*T := by dsimp only [k];ring
      _ ≤ _ := m
  have ap : 0<mean/w := (mul_pos kp Tp).trans_le lower
  have a := pow_le_pow_left₀ (mul_nonneg kp.le Tp.le) lower 2
  rw [mul_pow] at a
  have b := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤15604)
  have c := mul_le_mul_of_nonneg_left wl (show 0≤15604*(mean/w)^2 by positivity)
  change (s/w)/(mean/w)^2≤8*15604/k^2
  apply (div_le_div_iff₀ (sq_pos_of_pos ap) (sq_pos_of_pos kp)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ wp).mpr
  calc
    s*k^2 ≤ (15604*T^2)*k^2 := mul_le_mul_of_nonneg_right sq (sq_nonneg _)
    _ = 15604*(k^2*T^2) := by ring
    _ ≤ 15604*(mean/w)^2 := b
    _ ≤ 8*15604*(mean/w)^2*w := by linarith only [c]


/-- Both positive auxiliary second moments on the original law. The fibre
normalization integrates the deficient rational environments as well. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    let Z := hits R N p f o.ask
    let W := weight (q:=q) N f
    let μ := fun Q (t : ℕ×ZMod q)=>finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2)
    let U := fun Q (t : ℕ×ZMod q)=>W Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
      (fun x=>(Z Q t.1 t.2 x)^2)
    let w := avg q M W
    let μ₀ := avg q M (fun Q t=>W Q t*μ Q t)/w
    let C := AuxiliaryOuterBand.factor ω
    let G := fun Q (t : ℕ×ZMod q)=>AuxiliaryTwentyReferences.ref R N q p/2≤
      count q p (alphabet mainD a N) M (alphabet d (value R.width) N) Q t
    (1:ℝ)/8≤w ∧
    (avg q M U/w)/μ₀^2≤8*15604/(lowerConstant/(96*C))^2 ∧
    avg q M (fun Q t=>U Q t/(μ Q t)^2)/w≤
      8*(15604*(2*C/lowerConstant)^2+C/lowerConstant) ∧
    avg q M (fun Q t=>if G Q t then 0 else U Q t/(μ Q t)^2)≤
      (C/lowerConstant)*exp (-(1/(2*10^9):ℝ)*H N) := by
  filter_upwards [numerator rh grh row ω ω0,meanAt rh grh row ω ω0,
    AuxiliaryEnvelopeAtPoint.original rh grh row ω ω0,AuxiliaryActualRationalLaw.actual rh grh row,
    AuxiliaryActualRationalLaw.overReference rh grh row,AuxiliaryActualBudget.trueReference rh row,
    AuxiliaryFiniteTransfer.original row,requestCaps row,AuxiliaryActualBudget.space mainD 2048 constants.2.2.1 (by norm_num),
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually AuxiliaryFieldGeometry.priceSmall,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (96*(4*10^9):ℝ),
    geometry]
    with N mom onePoint sites rational exception mLower tape caps space qmin M32 Mprice j0 late geo
  intro n q p inst deg pp tag pc kind req rough B₂ mon irr bd base o M f Z W μ U w μ₀ C G
  let V := alphabet d (value R.width) N
  let y := alphabet mainD a N
  let m := AuxiliaryTwentyReferences.ref R N q p
  let b := AuxiliaryLocalCount.envelope R N q p o.ask
  let T := m*b
  let α := lowerConstant
  let k := α*b/C
  let cnt := count q p y M V
  let P := AuxiliaryTaggedPoints.points q p y M V
  let bad := AuxiliaryActualRationalLaw.failures q p y M V
  let A := fun Q (t : ℕ×ZMod q)=>finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
    (fun x=>(Z Q t.1 t.2 x)^2)
  let L := fun Q t=>U Q t/(μ Q t)^2
  let good := G
  have qp := NeZero.pos q
  have qY := (caps q p qp pp req).2.1
  have Cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have αp : 0<α := lowerConstant_pos
  have H1 : (2000:ℝ)≤H N := (show (2000:ℝ)≤96*(4*10^9) by norm_num).trans late
  have mp : 0<m := (exp_pos _).trans_le (mLower q p pp kind req)
  have room : exp ((1/10^9:ℝ)*H N)≤T := by
    change _≤m*b
    rw [mul_comm m b]
    exact (div_le_iff₀ mp).mp (AuxiliaryLocalCount.floor R N q p o.ask)
  have Tp : 0<T := (exp_pos _).trans_le room
  have bp : 0<b := pos_of_mul_pos_right Tp mp.le
  have kp : 0<k := div_pos (mul_pos αp bp) Cp
  have B0 : 0≤IntegerInputScales.B N := by unfold IntegerInputScales.B; positivity
  have pow1 := rpow_le_one_of_one_le_of_nonpos geo.1 (show -7*IntegerInputScales.B N≤0 by linarith only [B0])
  have energy : avg q M U≤15604*T^2 := (mom n q p deg pp tag pc kind req rough B₂ mon irr bd base o).trans
    (mul_le_mul_of_nonneg_right (by linarith only [pow1]) (sq_nonneg _))
  have env : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 Mprice)
  have atLabel (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      (1:ℝ)/4≤W Q t ∧ W Q t≤3 ∧ 0≤A Q t ∧ k*cnt Q t≤μ Q t ∧ A Q t≤cnt Q t*μ Q t := by
    have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
    have adm := admissibleLabel (kind.imp_right And.left) ht
    have so := tape n q Q t.1 deg qY (kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩))
      (f Q t.1) t.2 adm (fun _=>0) (by simp)
    have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
    have massp : 0<mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2 :=
      (div_pos zero_lt_one (mul_pos (by norm_num) qr)).trans_le so.1
    have wge : (1:ℝ)/4≤W Q t := by
      have z := mul_le_mul_of_nonneg_left so.1 qr.le
      change (q:ℝ)*(1/(4*(q:ℝ)))≤W Q t at z
      convert z using 1
      field_simp [qr.ne']
    have pos := (AuxiliaryNormalizedResidual.nonneg (Q:=Q) (r:=t.1) j0 (f Q t.1) t.2
      (fun x=>(Z Q t.1 t.2 x)^2) (fun _=>sq_nonneg _)).2
    let δ := AuxiliaryLocalCount.density N q Q t.1 o.ask
    have z := sum_le_sum (s:=P Q t.1 t.2) (fun v hv=>onePoint n q p deg pp tag kind req rough
      B₂ mon irr bd base o Q hQ t.1 hr t.2 adm v hv)
    rw [←mul_sum,←AuxiliarySquareExpansion.sum N (f Q t.1) t.2] at z
    change α*(∑v∈P Q t.1 t.2,δ v)≤μ Q t at z
    have dens := sum_le_sum (s:=P Q t.1 t.2) (fun v hv=>sites q p pp kind req o Q hQ t.1 hr t.2 v hv)
    simp only [sum_const,nsmul_eq_mul,←mul_sum] at dens
    change cnt Q t*b≤C*(∑v∈P Q t.1 t.2,δ v) at dens
    have low : k*cnt Q t≤μ Q t := by
      have l : α*b*cnt Q t≤C*μ Q t := calc
        _ = α*(cnt Q t*b) := by ring
        _ ≤ α*(C*(∑v∈P Q t.1 t.2,δ v)) := mul_le_mul_of_nonneg_left dens αp.le
        _ = C*(α*(∑v∈P Q t.1 t.2,δ v)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left z Cp.le
      rw [show k*cnt Q t=(α*b*cnt Q t)/C by dsimp only [k];ring]
      exact (div_le_iff₀ Cp).mpr (l.trans_eq (mul_comm _ _))
    have cap := AuxiliarySquareExpansion.mono (Q:=Q) (r:=t.1) j0 (f Q t.1) t.2 massp.le
      (fun x=>show (Z Q t.1 t.2 x)^2≤cnt Q t*Z Q t.1 t.2 x by
        rw [pow_two]
        have e := hitsRange R N p f o.ask Q t.1 t.2 x
        exact mul_le_mul_of_nonneg_right e.2 e.1)
    rw [finiteScale] at cap
    exact ⟨wge,so.2.1,pos,low,cap⟩
  have wl : (1:ℝ)/8≤w := by
    have link := avgMono (q:=q) (M:=M) (f:=fun _ _=>(1:ℝ)/4*1)
      (g:=W) (fun Q hQ t ht=>by simpa only [mul_one] using (atLabel Q hQ t ht).1)
    rw [avgScale] at link
    have z := mul_le_mul_of_nonneg_left (averageOneLower (kind.imp_right And.left) (qY.trans space.2) env)
      (by norm_num : (0:ℝ)≤1/4)
    exact (show (1:ℝ)/8≤1/4*(1/2) by norm_num).trans (z.trans link)
  have wu : w≤3 := (avgMono (fun Q hQ t ht=>(atLabel Q hQ t ht).2.1)).trans
    (AuxiliaryOriginalMoment.avgConst (by norm_num) env)
  let goodWeight := fun Q t=>if good Q t then W Q t else 0
  let badWeight := fun Q t=>W Q t*bad Q t
  have markSplit : w=avg q M goodWeight+avg q M badWeight := by
    rw [←avgAdd]
    change avg q M W=avg q M _
    congr 1
    funext Q t
    by_cases h : good Q t
    · have bl : bad Q t=0 := if_neg (not_lt.mpr h)
      simp only [goodWeight,badWeight,if_pos h,bl,mul_zero,add_zero]
    · have bl : bad Q t=1 := if_pos (lt_of_not_ge h)
      simp only [goodWeight,badWeight,if_neg h,bl,mul_one,zero_add]
  have cheap : avg q M badWeight≤1/16 := by
    have cap := avgMono (q:=q) (M:=M) (f:=badWeight) (g:=fun Q t=>3*bad Q t)
      (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (atLabel Q hQ t ht).2.1
        (by change 0≤(if cnt Q t<m/2 then (1:ℝ) else 0);split <;> norm_num))
    rw [avgScale] at cap
    refine cap.trans ((mul_le_mul_of_nonneg_left (rational q p pp pc kind req).1 (by norm_num)).trans ?_)
    have h : (768:ℝ)≤exp ((71/100:ℝ)*H N) := by
      linarith only [H1,add_one_le_exp ((71/100:ℝ)*H N)]
    rw [neg_mul,exp_neg]
    have z := inv_anti₀ (show (0:ℝ)<768 by norm_num) h
    nlinarith only [z]
  have goodMass : (1:ℝ)/16≤avg q M goodWeight := by linarith only [markSplit,cheap,wl]
  have goodLow (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q)
      (h : good Q t) : (α/(2*C))*T≤μ Q t := by
    have z := (mul_le_mul_of_nonneg_left h kp.le).trans (atLabel Q hQ t ht).2.2.2.1
    exact (show (α/(2*C))*T=k*(m/2) by dsimp only [k,T];ring).le.trans z
  have mean : (α/(32*C))*T≤avg q M (fun Q t=>W Q t*μ Q t) := by
    have cmp := avgMono (q:=q) (M:=M) (f:=fun Q t=>((α/(2*C))*T)*goodWeight Q t)
      (g:=fun Q t=>W Q t*μ Q t) (fun Q hQ t ht=>by
        have v := atLabel Q hQ t ht
        have w0 := (show (0:ℝ)≤1/4 by norm_num).trans v.1
        by_cases h : good Q t
        · simpa only [goodWeight,if_pos h,mul_comm _ (W Q t)] using
            mul_le_mul_of_nonneg_left (goodLow Q hQ t ht h) w0
        · have μ0 := (mul_nonneg kp.le (Nat.cast_nonneg _)).trans v.2.2.2.1
          simpa only [goodWeight,if_neg h,mul_zero] using mul_nonneg w0 μ0)
    rw [avgScale] at cmp
    exact (show (α/(32*C))*T=((α/(2*C))*T)*(1/16) by ring).le.trans
      ((mul_le_mul_of_nonneg_left goodMass (mul_nonneg (div_nonneg αp.le (by positivity)) Tp.le)).trans cmp)
  refine ⟨wl,normalizeGlobal Tp αp Cp wl wu mean energy,?_⟩
  have sufficient : avg q M (fun Q t=>if good Q t then L Q t else 0)≤15604*(2*C/α)^2 := by
    apply AuxiliaryNormalizedResidual.integrated Tp (div_pos (mul_pos (by norm_num) Cp) αp) μ U good ?_ ?_ energy
    · intro Q hQ t ht
      have v := atLabel Q hQ t ht
      exact mul_nonneg ((show (0:ℝ)≤1/4 by norm_num).trans v.1) v.2.2.1
    · intro Q hQ t ht h
      have a := goodLow Q hQ t ht h
      rw [div_mul_eq_mul_div] at a
      have b := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Cp)).mp a
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ αp).mpr
      exact (mul_comm T α).le.trans (b.trans_eq (mul_comm _ _))
  let loss := exp (-(1/(2*10^9):ℝ)*H N)
  have deficient : avg q M (fun Q t=>if good Q t then 0 else L Q t)≤(C/α)*loss := by
    have cmp := avgMono (q:=q) (M:=M) (f:=fun Q t=>if good Q t then 0 else L Q t)
      (g:=fun Q t=>(3/k)*bad Q t) (fun Q hQ t ht=>by
        have v := atLabel Q hQ t ht
        change (if good Q t then 0 else L Q t)≤(3/k)*bad Q t
        by_cases h : good Q t
        · have bl : bad Q t=0 := if_neg (not_lt.mpr h)
          simp only [if_pos h,bl,mul_zero,le_refl]
        · have bl : bad Q t=1 := if_pos (lt_of_not_ge h)
          rw [if_neg h,bl,mul_one]
          by_cases μ0 : μ Q t=0
          · rw [show L Q t=0 by simp [L,μ0]]
            exact div_nonneg (by norm_num) kp.le
          · have μp : 0<μ Q t := lt_of_le_of_ne
              ((mul_nonneg kp.le (Nat.cast_nonneg _)).trans v.2.2.2.1) (Ne.symm μ0)
            have z : cnt Q t≤μ Q t/k := (le_div_iff₀ kp).mpr
              ((mul_comm (cnt Q t) k).le.trans v.2.2.2.1)
            have cap := v.2.2.2.2.trans (mul_le_mul_of_nonneg_right z μp.le)
            have a : A Q t/(μ Q t)^2≤1/k := by
              apply (div_le_div_iff₀ (sq_pos_of_pos μp) kp).mpr
              exact (mul_le_mul_of_nonneg_right cap kp.le).trans_eq (by field_simp [kp.ne'] <;> ring)
            have x := mul_le_mul_of_nonneg_left a ((show (0:ℝ)≤1/4 by norm_num).trans v.1)
            have y := mul_le_mul_of_nonneg_right v.2.1 (one_div_nonneg.mpr kp.le)
            change W Q t*A Q t/(μ Q t)^2≤_
            rw [mul_div_assoc]
            exact x.trans (y.trans_eq (by ring)))
    rw [avgScale] at cmp
    refine cmp.trans ?_
    have debt := exception q p pp pc kind req
    have constant : 96≤exp ((1/(4*10^9):ℝ)*H N) := by
      have z : (96:ℝ)≤(1/(4*10^9):ℝ)*H N := by norm_num at late ⊢;linarith only [late]
      linarith only [z,add_one_le_exp ((1/(4*10^9):ℝ)*H N)]
    have absorb := AuxiliaryExceptionalDensity.absorb mp constant room
    have pay : 3*avg q M bad≤loss*b := by
      have z := mul_le_mul_of_nonneg_left debt (by norm_num : (0:ℝ)≤3)
      rw [←mul_assoc] at z
      exact z.trans ((mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)*16≤96)
          (div_nonneg (exp_pos _).le mp.le)).trans absorb)
    have z := mul_le_mul_of_nonneg_right pay (one_div_nonneg.mpr kp.le)
    calc
      _ = (3*avg q M bad)*(1/k) := by ring
      _ ≤ loss*b*(1/k) := z
      _ = (C/α)*loss := by dsimp only [k];field_simp [αp.ne',bp.ne',Cp.ne'] <;> ring
  have split : avg q M L=avg q M (fun Q t=>if good Q t then L Q t else 0)+
      avg q M (fun Q t=>if good Q t then 0 else L Q t) := by
    rw [←avgAdd]
    congr 1
    funext Q t
    by_cases h : good Q t <;> simp [h]
  have lossOne : loss≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (zero_le_one.trans ((by norm_num : (1:ℝ)≤2000).trans H1)))
  have bound := add_le_add sufficient (deficient.trans (mul_le_of_le_one_right (div_nonneg Cp.le αp.le) lossOne))
  have c0 : 0≤15604*(2*C/α)^2+C/α := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg Cp.le αp.le)
  refine ⟨?_,deficient⟩
  change avg q M L/w≤_
  rw [split]
  apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le wl)).mpr
  exact bound.trans (by linarith only [mul_le_mul_of_nonneg_left wl c0])


theorem markedTape {N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ)
    (positive : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,admissible q Q r s →
      0<mass (Q:=Q) (r:=r) N (f Q r) s) :
    avg q M (fun Q t=>weight N f Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (F Q t.1 t.2))=
      FifthIncomingPublic.markedMean (AuxiliaryActualRootLaw.sampler N large) M f
        (fun Q r s xs => F Q r s (PhysicalFiniteSampler.decode (n+2) xs)) := by
  let σ := noise N
  let u := AuxiliaryActualRootLaw.sampler N large
  let E := fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  have notOne := (Fact.out : q.Prime).ne_one
  have point (Q r : ℕ) (s : ZMod q) :
      SamplerTransfer.vector u.mean (n+2)
        (fun xs => if FifthIncomingPublic.marked Q r (f Q r) s xs then F Q r s (PhysicalFiniteSampler.decode (n+2) xs) else 0)=
      if admissible q Q r s then DyadicCoefficientDraw.tape σ N.size (n+2)
        (DyadicSearchLaw.completed ((E Q r s).indicator (F Q r s))) else 0 := by
    by_cases hs : admissible q Q r s
    · rw [if_pos hs,←OriginalMainCountAtPrintedStep.nativeMask (E Q r s) (F Q r s)]
      change SamplerTransfer.vector u.mean _ _=SamplerTransfer.vector u.mean _ _
      apply FifthIncomingDebit.vectorLength
      intro xs len
      have eq := FifthIncomingDebit.markSupport (f Q r) s hs len
      change (if FifthIncomingPublic.marked Q r (f Q r) s xs then F Q r s (PhysicalFiniteSampler.decode (n+2) xs) else 0)=
        FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id (E Q r s)) (PhysicalFiniteSampler.read id (F Q r s)) xs
      exact if_congr eq rfl rfl
    · have miss (xs : List (Option ℤ)) : ¬FifthIncomingPublic.marked Q r (f Q r) s xs := fun z => hs z.1
      simp only [miss,hs,if_false,FifthWindowCase.vectorConst]
  rw [AuxiliaryActualRootLaw.avgEq]
  simp only [weight,mass,finite,if_neg notOne]
  rw [OriginalMainLocalCount.sameTape E F (by
    intro Q hQ r hr s hs
    simpa only [mass,if_neg notOne] using positive Q hQ r hr s hs)]
  unfold FifthIncomingPublic.markedMean
  simp_rw [FifthIncoming.vectorSum]
  congr 1
  funext Q r
  exact Finset.sum_congr rfl (fun s _ => (point Q r s).symm)

theorem ownTape {N n M : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (F : ℕ→ℕ→(Fin (n+2)→ℤ)→ℝ) :
    avg 1 M (fun Q t=>weight N f Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (F Q t.1))=
      originalMean M (fun Q r=>DyadicCoefficientDraw.tape (noise N) N.size (n+2)
        (DyadicSearchLaw.completed (F Q r))) := by
  have unfiltered (Q : ℕ) : labels 1 M Q=(offsets M) ×ˢ (univ : Finset (ZMod 1)) := by
    unfold labels
    apply filter_true_of_mem
    intro t _
    have eq : ((t.1:ZMod 1)-(Q:ZMod 1)*t.2)=1 := Subsingleton.elim _ _
    rw [eq]
    exact isUnit_one
  unfold avg originalMean
  simp only [unfiltered,weight,mass,finite,if_pos rfl,if_true,Nat.cast_one,mul_one,sum_product,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,one_mul]


/-- Equal prime tags have empty rational incidence on the admissible
root marks used by the original tape. -/
theorem sameTagEmpty {q y M V Q r : ℕ} [Fact q.Prime] (s : ZMod q)
    (ad : admissible q Q r s) :
    AuxiliaryTaggedPoints.points q q y M V Q r s=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨ab,_,eqn,slope⟩ := mem_filter.mp hv
  have den := (AuxiliaryTaggedEnergy.eraseCoprime (Or.inr (Fact.out : q.Prime)) (mem_product.mp ab).2).2
  have denUnit : IsUnit (v.2:ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr den
  let k := PhysicalRationalHistogram.numerator Q r q v
  have eq' : Q*v.1+q*k=r*v.2 := eqn
  have eqz := congrArg (fun j : ℕ=>(j:ZMod q)) eq'
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at eqz
  have zero : ((r:ZMod q)-(Q:ZMod q)*s)*(v.2:ZMod q)=0 := by
    rw [sub_mul,mul_assoc,←slope,eqz,sub_self]
  exact (mul_ne_zero (sub_ne_zero.mpr ad) (isUnit_iff_ne_zero.mp denUnit)) zero


/-- At fixed calibration the exceptional contribution, even after
renormalizing by the total mark mass, is below the schedule's residual rate. -/
theorem exceptionalRate (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,(8*(C/lowerConstant))*exp (-(1/(2*10^9):ℝ)*H N)≤(D N)^(-8*B N) := by
  filter_upwards [OriginalWeightedExcess.exponentialReserve 8 1 (1/(2*10^9))
    (by norm_num) (by norm_num) (by norm_num),Dtop.eventually_ge_atTop (8*(C/lowerConstant)),geometry]
    with N reserve cap geo
  have Dp := zero_lt_one.trans_le geo.1
  calc
    _ ≤ D N*exp (-(1/(2*10^9):ℝ)*H N) := mul_le_mul_of_nonneg_right cap (exp_pos _).le
    _ ≤ D N*(D N)^(-(8*B N+1)) := mul_le_mul_of_nonneg_left reserve Dp.le
    _ = _ := by
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dp]
      congr 1
      ring

end AuxiliaryPrintedNativeMoments
#print axioms AuxiliaryPrintedNativeMoments.original
#print axioms AuxiliaryPrintedNativeMoments.exceptionalRate
#print axioms AuxiliaryPrintedNativeMoments.sameTagEmpty
#print axioms AuxiliaryPrintedNativeMoments.markedTape
#print axioms AuxiliaryPrintedNativeMoments.ownTape
#print axioms AuxiliaryPrintedNativeMoments.point
#print axioms AuxiliaryPrintedNativeMoments.numerator
#print axioms AuxiliaryPrintedNativeMoments.meanAt
