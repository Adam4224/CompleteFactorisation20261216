module

public import PhysicalHighCutoffDrift
public import Batteries.Tactic.OpenPrivate
public import MainRoutedOwnCenter
public import MainRoutedEarlyNormalization
import all MainRoutedOwnCenter

@[expose] public section

/-! Astra 6.2. Uniform reference prices for the internal main descent
at its actual field degree, coefficient width, and integer radii. -/
noncomputable section
namespace PhysicalEarlyScalarSpan
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint MainInternalPhysicalScale OriginalMainCalibration
open OriginalUniformSignedScales FifthOwnRationalPopulation
open AuxiliaryOuterReferences (Site)
open scoped Topology BigOperators Classical
open MainOuterReferences (radius)
open MainRoutedSchedule hiding radius
open private lowStep from MainRoutedOwnCenter
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000


theorem cut : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,
    workScale N≤10000*levelY (next N (levelBits N (route j)) (61/50)) := by
  filter_upwards [levelsApprox,mainRanges] with N lev main
  intro j
  have coeff : (1/1000:ℝ)≤MainRoutedSchedule.slope^(route j+1) := by
    fin_cases j <;> norm_num [route,MainRoutedSchedule.slope,Matrix.cons_val_succ]
  have lower := (mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)).trans (lev (route j+1)).1
  have L:=mul_le_mul_of_nonneg_right lower (log_pos (by norm_num : (1:ℝ)<2)).le
  have base : (3/5:ℝ)*workScale N≤(topBits N:ℝ)*log 2 := main.1
  change workScale N≤10000*levelY (levelBits N (route j+1))
  simp only [levelY,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  nlinarith only [L,base, mul_nonneg (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N) (log_pos (by norm_num : (1:ℝ)<2)).le]

theorem sites (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) (θ : ℝ)
      (v w : Site (M N) (internalWidth N e)) (p p' : ℕ),
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
      0<ShortScorePhysicalWidth.sigma N → 0<p → p≤2^e → 0<p' → p'≤2^e → p≤2*p' → p'≤2*p →
      workScale N≤10000*levelY (next N e θ) →
      FixedContentBand.dens (next N e θ) (radius N q w) p'≤
        exp ε*FixedContentBand.dens (next N e θ) (radius N q v) p := by
  filter_upwards [PhysicalHighCutoffDrift.compare rh 8192 ε (by norm_num) ep,dividedAnchors rh 0 (by norm_num),
    cutBounds,MainInternalPhysicalScale.bounds,scaleTop.eventually_ge_atTop 2,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0] with N law anchor cuts bd a1 jp
  intro e q θ v w p p' elo ehi θ0 θhi cut qp qc sig pp pc pp' pc' oct oct' largeCut
  have cc := cuts e θ θ0 cut ehi
  let M' := M N
  let V := internalWidth N e
  let c := 8*(N.size:ℝ)^11*(ShortScorePhysicalWidth.sigma N:ℝ)/(q:ℝ)
  have cr : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr jp) _))
    (Nat.cast_pos.mpr sig)) (Nat.cast_pos.mpr qp)
  have np : 0<mainDegree N := Nat.cast_pos.mp ((mul_pos (by norm_num : (0:ℝ)<8299/10000)
    ((by norm_num : (0:ℝ)<2).trans_le a1)).trans_le bd.degreeLow)
  have du : (mainDegree N:ℝ)≤2048*rootScale N := bd.degreeHigh.trans
    (mul_le_mul_of_nonneg_right (by norm_num) ((by norm_num : (0:ℝ)≤2).trans a1))
  have prod : 0<M'*V := v.pos.trans_le v.high
  have mp : 0<M' := Nat.pos_of_mul_pos_right prod
  have vp : 0<V := Nat.pos_of_mul_pos_left prod
  have ax (u : Site M' V) : PhysicalOuterSpan.axis (mainDegree N) c u.h u.b u.t=
      ShortScorePhysicalWidth.outer N q u.h u.b u.t := by dsimp only [PhysicalOuterSpan.axis,ShortScorePhysicalWidth.outer,c];ring
  have A (u : Site M' V) (k : ℕ) (kp : 0<k) (kc : k≤2^e) := by
    let z := ShortScorePhysicalWidth.outer N q u.h u.b u.t
    have z0 : 0≤z := by
      change 0≤ShortScorePhysicalWidth.outer N q u.h u.b u.t
      rw [←ax u]
      exact mul_nonneg (mul_nonneg (mul_nonneg cr.le (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)
    exact anchor e q u.h u.b k θ u.t z elo ehi θ0 θhi cut qp qc u.pos u.high
      u.left u.right u.t0 u.t1 kp kc (by rw [rpow_zero,mul_one];exact div_le_self z0 (by norm_num)) le_rfl
  have va := A v p pp pc
  have wa := A w p' pp' pc'
  have fr := PhysicalOuterSpan.box ((by norm_num : (1:ℝ)≤2).trans a1) np du cr (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp)
    v.low (by exact_mod_cast v.high) w.low (by exact_mod_cast w.high)
    v.left (Nat.cast_le.mpr v.right) w.left (Nat.cast_le.mpr w.right) v.t0 v.t1 w.t0 w.t1
    pp pp' oct oct' (by rw [ax v];exact va.1) (by rw [ax w];exact wa.1)
  rw [ax v,ax w] at fr
  have hi := va.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num : (289/100:ℝ)≤3)
    ((by norm_num : (0:ℝ)≤2).trans a1))
  exact law _ _ _ _ _ pp va.2.1 pp' wa.2.1 va.2.2.1 hi cc.1 cc.2.1 largeCut fr


private def siteAt {N p Q r : ℕ} {j : Fin 5} (pp : p.Prime)
    (hQ : Q∈fieldPrimes (fieldHeight N)) (hr : r∈offsets (fieldHeight N)) {v : ℕ×ℕ}
    (hv : v∈MainRoutedRaw.rationalPoints N j p Q r) : Site (fieldHeight N) (sourceWidth N j) := by
  with_reducible
    have g:=@MainRoutedOwnNative.geometryAt N p Q r j pp hQ hr v hv
    exact ⟨MainRoutedOwnPoint.step Q r v,v.2,(v.1:ℝ)/v.2,g.2.2.2.2.2.2.2.1,
      @lowStep N p Q r j pp hQ hr v hv,g.2.2.2.2.2.2.2.2.1,
      g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1.trans (by norm_num)⟩

theorem scalarAt (rh : RiemannHypothesis) (k : ℝ) (kp : 1<k) : ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p Q r : ℕ),
    j.val<3 → Tagged N j p → Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    let T := MainRoutedRaw.rationalPoints N j p Q r
    let c := MainRoutedEarlyNormalization.density N j 1
    (T.card:ℝ)*(c/k)≤∑v∈T,MainRoutedOwnNative.density N j Q r v ∧
    (∑v∈T,MainRoutedOwnNative.density N j Q r v)≤(T.card:ℝ)*(k*c) := by
  have kp0:=zero_lt_one.trans kp
  filter_upwards [sites rh (log k) (log_pos kp),cut,MainRoutedMarked.nonzeroRoute,
    FifthOwnSeparated.coefficientPrices] with N transfer high ranges coeff
  intro j p Q r early tag hQ hr T c
  have prime : p.Prime:=tag.1
  let e:=levelBits N (route j)
  let V:=sourceWidth N j
  let m:=fieldHeight N
  obtain ⟨elo,ehi,enext,_⟩:=ranges j early
  have mp : 0<m:=(fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have vp : 0<V:=Nat.pow_pos (by decide)
  let anchor : Site m V:=⟨m*V,V,0,Nat.mul_pos mp vp,by
    push_cast
    exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num),
    le_rfl,div_le_self (Nat.cast_nonneg _) (by norm_num),le_rfl,le_rfl,zero_le_one⟩
  have q1 : 1≤(2:ℕ)^e:=Nat.pow_pos (by decide)
  have point (v : ℕ×ℕ) (hv : v∈MainRoutedRaw.rationalPoints N j p Q r) :
      c/k≤MainRoutedOwnNative.density N j Q r v ∧ MainRoutedOwnNative.density N j Q r v≤k*c:=by
    let u : Site m V:=by with_reducible exact @siteAt N p Q r j prime hQ hr v hv
    have both (a b : Site m V) := transfer e 1 (61/50) a b 1 1 elo ehi (by norm_num) (by norm_num)
      enext Nat.one_pos q1 coeff.2.2.1 Nat.one_pos q1 Nat.one_pos q1 (by decide) (by decide) (high j)
    have a:=both u anchor
    have b:=both anchor u
    rw [exp_log kp0] at a b
    have eq : FixedContentBand.dens (next N e (61/50)) (radius N 1 u) 1=MainRoutedOwnNative.density N j Q r v :=by
      change FixedContentBand.dens (levelBits N (route j+1)) ⌊MainRoutedOwnPoint.radius N Q r v⌋₊ 1=_
      exact MainRoutedOwnPair.ref_eq N j Q r v
    change c≤k*FixedContentBand.dens (next N e (61/50)) (radius N 1 u) 1 at a
    change FixedContentBand.dens (next N e (61/50)) (radius N 1 u) 1≤k*c at b
    rw [eq] at a b
    exact ⟨(div_le_iff₀ kp0).mpr (a.trans_eq (mul_comm _ _)),b⟩
  have dlo (v : ℕ×ℕ) (hv : v∈MainRoutedRaw.rationalPoints N j p Q r) : c/k≤MainRoutedOwnNative.density N j Q r v:=by
    with_reducible exact (point v hv).1
  have dhi (v : ℕ×ℕ) (hv : v∈MainRoutedRaw.rationalPoints N j p Q r) : MainRoutedOwnNative.density N j Q r v≤k*c:=by
    with_reducible exact (point v hv).2
  have low:=sum_le_sum (s:=MainRoutedRaw.rationalPoints N j p Q r) dlo
  have high':=sum_le_sum (s:=MainRoutedRaw.rationalPoints N j p Q r) dhi
  simp only [sum_const,nsmul_eq_mul] at low high'
  with_reducible exact ⟨low,high'⟩

theorem scalar (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p Q r : ℕ),
    j.val<3 → Tagged N j p → Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    let T := MainRoutedRaw.rationalPoints N j p Q r
    let c := MainRoutedEarlyNormalization.density N j 1
    (T.card:ℝ)*(c/(1001/1000))≤∑v∈T,MainRoutedOwnNative.density N j Q r v ∧
    (∑v∈T,MainRoutedOwnNative.density N j Q r v)≤(T.card:ℝ)*((1001/1000)*c) := scalarAt rh (1001/1000) (by norm_num)

end PhysicalEarlyScalarSpan
#print axioms PhysicalEarlyScalarSpan.scalar
#print axioms PhysicalEarlyScalarSpan.cut
#print axioms PhysicalEarlyScalarSpan.sites
