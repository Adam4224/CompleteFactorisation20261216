module

public import OriginalMainProxyCap
public import Mathlib.Data.Nat.Size
public import PhysicalOuterComparison
public import PhysicalUnitCorrection

@[expose] public section

/-! Astra 6.2. A sharp cap on the actual main proxy except on the native low radial strip. -/
noncomputable section
namespace OriginalMainProxyRadial

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainInternalRational
open FifthIncomingNormalization MainInternalPhysicalEndpoint OriginalMainCalibration OriginalUniformSignedScales OriginalUniformCellGeometry
open PhysicalPointTest SignedPhysicalScore PhysicalGeometricCells FixedContentBand
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

def read {e : ℕ} (N h : ℕ) (o : Request e) (X : ℝ) (m : ℕ) :=
  (test o).read m-OriginalMainRootedResidual.residual N h o X m

def threshold (N : ℕ) (X : ℝ) := 4*X*exp (-(L N)^16)

theorem sizePrice : ∀ᶠ N : ℕ in atTop,(N.size:ℝ)≤exp (3*L N) := by
  filter_upwards [geometry,Ltop.eventually_ge_atTop 16,eventually_ge_atTop (4:ℕ)] with N g large four
  have Np : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have np : 0<N := by omega
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have j := logSize np
  have n : 1≤log (N:ℝ) := by
    have e := log_le_sub_one_of_pos (log_pos Np)
    change lam N≤_ at e
    linarith only [e,g.2.1]
  have b := log_le_log j0 (show (N.size:ℝ)≤3*log (N:ℝ) by linarith only [j,n])
  rw [log_mul (by norm_num) (log_pos Np).ne'] at b
  change log (N.size:ℝ)≤log 3+lam N at b
  have log3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  exact (log_le_iff_le_exp j0).mp (by linarith only [b,large,g.2.2.1,log3])

theorem euler (h y : ℕ) (ρ β : ℝ) (hp : 0<h) (yp : 0<y)
    (small : (h.size:ℝ)/y≤1/2) (rz : 0≤ρ) (bp : 0<β) (b1 : β≤1) :
    SaddleFormula.corrected ρ β h y≤2*ρ := by
  let S := SaddleFormula.smallUnit h y
  let T := h.primeFactors.filter (fun p => y<p)
  have sP (p) (ps : p∈S) : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1
  have tP (p) (pt : p∈T) : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp pt).1
  have dj : Disjoint S T := disjoint_left.mpr fun p a b => not_le_of_gt (mem_filter.mp b).2 (mem_filter.mp a).2
  have all : S∪T=h.primeFactors := by
    ext p
    simp only [S,T,SaddleFormula.smallUnit,mem_union,mem_filter]
    exact ⟨fun z => z.elim And.left And.left,fun z => if pp : p≤y then Or.inl ⟨z,pp⟩ else Or.inr ⟨z,lt_of_not_ge pp⟩⟩
  have sd := PatternFrequency.densityPositive S sP
  have td := PatternFrequency.densityPositive T tP
  have body : SmoothSieveTransfer.signed S β≤ProgressionSieve.density S := by
    have b := Finset.prod_le_one₀ (fun p hp => (SaddleEulerCorrection.factorRange (sP p hp) bp b1).1)
      (fun p hp => (SaddleEulerCorrection.factorRange (sP p hp) bp b1).2)
    rw [←SaddleEulerCorrection.productRatio] at b
    exact (div_le_one sd).mp b
  have tail := (PhysicalUnitCorrection.tailProduct T y yp (β:=1) zero_lt_one tP
    (fun p pt => (mem_filter.mp pt).2.le)).2
  have tden : SmoothSieveTransfer.signed T 1=ProgressionSieve.density T := by
    simp only [SmoothSieveTransfer.signed,ProgressionSieve.density,Real.rpow_neg_one,one_div]
  have card : (T.card:ℝ)≤h.size := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (TotientLoss.primeCount h hp).le
  rw [tden,Real.rpow_neg_one,←div_eq_mul_inv] at tail
  have htail := tail.trans (div_le_div_of_nonneg_right card (Nat.cast_nonneg _))
  have half : 1/2≤ProgressionSieve.density T := by linarith only [htail,small]
  have den : ProgressionSieve.density h.primeFactors=ProgressionSieve.density S*ProgressionSieve.density T := by
    rw [←all,ProgressionSieve.density,prod_union dj]
    rfl
  unfold SaddleFormula.corrected
  rw [PhysicalUnitCorrection.totientDensity hp,den,div_le_iff₀ (mul_pos sd td)]
  have z := mul_le_mul_of_nonneg_left body rz
  have gain := mul_le_mul_of_nonneg_left half (mul_nonneg rz sd.le)
  nlinarith only [z,gain]

theorem expansion {e : ℕ} (o : Request e) (h x : ℕ) :
    ref o x h=∑p∈parents o h,rate o p*dens e x p := by
  cases o with
  | ordinary => simp [ref,parents,rate]
  | band P ω w above op wt =>
    simp only [ref,parents,rate,ScalarContentBounds.reference]
    exact sum_congr rfl fun p _ => by ring

theorem near (rh : RiemannHypothesis) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (e q h b : ℕ) (θ t : ℝ) (o : Mode e (next N e θ) ω ω0),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
    0<h → h≤M N*internalWidth N e → h≤N → (internalWidth N e:ℝ)/2≤b →
    b≤ internalWidth N e → 0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    ∀m : ℕ,threshold N X<(m:ℝ) → read N h o.ask X m≤8*ref o.ask ⌊X⌋₊ h := by
  filter_upwards [outerRange,cutBounds,dividedAnchors rh 256 (by norm_num),saddleScale 20 1 (by norm_num),
    scaleTop.eventually_ge_atTop 2048,timeTop.eventually_ge_atTop 100,
    PhysicalOuterComparison.shift rh 1 (1/4) (by norm_num) (by norm_num),
    ShortDescent.logarithmBudget 640 (by norm_num) 16 (by norm_num : (0:ℝ)<1/3),
    IntegerInputScales.schedule 2,sizePrice,geometry] with N outer cut anchors saddle large Hbig shift small sc ssize geo
  intro e q h b θ t o elo ehi θ0 θ1 ne qp qY hp hV hN bL bU t0 t1 X m mhi
  let e' := next N e θ
  let y : ℕ := 2^e'
  let a := rootScale N
  let Y := logCut N e θ
  let r := exp (-(printedMeshCost N 100 (mainDegree N)))
  let B' := X/(y:ℝ)^(256:ℝ)
  let J := radialCount X r B'
  have ⟨Xp,XL,_⟩ := outer e q h b θ t elo ehi θ0 θ1 ne qp qY hp hV bL bU t0 t1
  have ⟨Ylo,YU,_⟩ := cut e θ θ0 ne ehi
  change (24/25:ℝ)*H N≤Y at Ylo
  have Y1 : 1≤Y := by linarith only [Ylo,Hbig]
  have Yp := zero_lt_one.trans_le Y1
  have r0 : 0<r := exp_pos _
  have r1 : r≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by
    have degree : (1:ℝ)≤mainDegree N := by
      exact_mod_cast (show 1≤mainDegree N from (by decide : 1≤3).trans (ActualFieldDegree.rounding (ActualFieldDegree.target (83/100) N)).2.1)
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
      obtain ⟨xp,px,uL,uH,dL⟩ := anchors e q h b p θ t (x:ℝ) elo ehi θ0 θ1 ne qp qY hp hV bL bU t0 t1 pp pY near far
      have ypow := one_le_rpow y1 (show (0:ℝ)≤256 by norm_num)
      have Z : X/(2*(y:ℝ)^(256:ℝ))≤X := div_le_self Xp.le (by linarith only [ypow])
      obtain ⟨zp,pz,UL,UH,DL⟩ := anchors e q h b p θ t X elo ehi θ0 θ1 ne qp qY hp hV bL bU t0 t1 pp pY Z le_rfl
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
      have uh : u≤3*a := uH.trans (mul_le_mul_of_nonneg_right (by norm_num) a0)
      have Uhi : U≤3*a := UH.trans (mul_le_mul_of_nonneg_right (by norm_num) a0)
      have u0 : 0≤u := by change a≤10*u at uL;linarith only [uL,a0]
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
      have priced := shift e' U J' UL Uhi Ylo YU Jfit
      change |log (PhysicalSmoothProjection.density y (exp (U*Y-J'))/
        PhysicalSmoothProjection.density y (exp (U*Y)))|≤160*|J'|/a+1/4 at priced
      rw [zEq,exp_log (div_pos zR pR)] at priced
      have push : exp (log (z'/p)-J')=(x:ℝ)/p := by
        rw [exp_sub,exp_log (div_pos zR pR)]
        dsimp only [J']
        rw [exp_log (div_pos zR xR)]
        field_simp [zR.ne',xR.ne',pR.ne']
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
      exact (euler h y _ _ hp (by dsimp [y];positivity) hsmall dl.le (by linarith only [s]) s1).trans (by linarith only [dNear])
    have bound : correctedRef o.ask h x≤4*ref o.ask ⌊X⌋₊ h := by
      rw [expansion,mul_sum];unfold correctedRef
      exact sum_le_sum (fun p pj => (mul_le_mul_of_nonneg_left (compare p pj) (weights o.ask h p pj)).trans_eq (by ring))
    change (test o.ask).read m-((test o.ask).read m-PhysicalSignedPhase.proxy _ x _ h _ _
      (correctedRef o.ask h x) _)≤_
    rw [sub_sub_cancel]
    exact (min_le_right _ _).trans (by linarith only [bound])
  · rw [sub_self]
    exact mul_nonneg (by norm_num) (refNonneg _ _ _)

end OriginalMainProxyRadial
#print axioms OriginalMainProxyRadial.near
