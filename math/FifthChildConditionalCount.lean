module

public import FifthChildFieldCount
public import FifthChildTapePairs
public import FifthChildSlopeGrid

@[expose] public section

/-! Astra 6.2. The finite coefficient count at an admissible, rationally
good first child of the actual fifth-window field. -/
noncomputable section
namespace FifthChildConditionalCount
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open FifthChildFieldCount FifthChildRationalPopulation
open FifthSourcePairCase (fixed)
open scoped Topology BigOperators Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

private def closeConstant : ℝ := 13*(524290:ℝ)^2

/-- At a marked root the ordinary divided value is exactly the integer
cofactor in the original point search. -/
theorem pointCofactor {n q y M V Q r : ℕ} [Fact q.Prime] (qv : V<q)
    {s : ZMod q} (f : FieldIncidences.Form (n+2)) {v : ℕ×ℕ}
    (h : PointData q y M V Q r s v) (a : Fin (n+2)→ℤ)
    (root : a∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :
    (dividedValue q Q r f v a).natAbs=
      FieldIncidences.norm (sampledForm Q r f (VectorCoefficientLaw.listed a)) v/q := by
  let F := sampledForm Q r f (VectorCoefficientLaw.listed a)
  have root' : FieldIncidences.isRoot F q s.val := root
  have divisible := (FieldIncidences.rootAtSlope F v (childDenominatorUnit qv h)).mpr ((childPointSlope qv h).symm ▸ root')
  have divis : (q:ℤ)∣FieldIncidences.evaluation F v := Int.ofNat_dvd_left.mpr divisible
  exact Int.natAbs_ediv_of_dvd divis

theorem countCofactor {n q y M V Q r : ℕ} [Fact q.Prime] (qv : V<q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {s : ZMod q}
    (N : ℕ) (f : FieldIncidences.Form (n+2)) (a : Fin (n+2)→ℤ)
    (root : a∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :
    let P := childBox q y M V Q r s
    let F := sampledForm Q r f (VectorCoefficientLaw.listed a)
    count N n q Q r f P a=(P.filter (fun v => SmoothIntervals.smooth (cutoff N) (FieldIncidences.norm F v/q))).card := by
  intro P F
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  unfold count
  apply sum_congr rfl
  intro v hv
  have data : PointData q y M V Q r s v := @pointData q y M V Q r s hQ hr v hv
  have eq := pointCofactor qv f data a root
  unfold pointCount ScalarPopulations.ordinary
  rw [eq]
  split <;> simp_all

theorem actualWithClose (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀(q : Octave N) (n Q r : ℕ) (c e : ℕ→ℤ),
      n+2=mainDegree N → Q∈fieldPrimes (Height N) → r∈offsets (Height N) →
      (∀p : ℕ,p.Prime → p≤Cutoff N → ¬p∣N) →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀j,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 → ∀s : ZMod q.val,admissible q.val Q r s →
      ¬IsDeficient N q.val Q r s →
      FifthChildSlopeGrid.actualClose N q.val Q r s≤13*(524290:ℝ)^2*(m N q.val)^2/(ShortDescent.angleBins N:ℝ) →
      let P := childBox q.val (Cutoff N) (ShortScorePhysicalWidth.fieldM N) (childV N) Q r s
      let d := reference N q.val Q r P
      let μ := FifthChildRootLaw.conditionalMean N n Q r q.val f s (count N n q.val Q r f P)
      0<d ∧ (7/8)*d≤μ ∧ μ≤(9/8)*d ∧
      (7/16)*m N q.val*exp (-(2048*H N))≤μ ∧
      FifthChildRootLaw.conditionalMean N n Q r q.val f s (fun a => if count N n q.val Q r f P a<μ/2 then 1 else 0)≤
        exp (-(60*ShortDescent.rate N)) := by
  obtain ⟨B,_,rational⟩ := childOriginalLaw rh grh
  have rateTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  filter_upwards [rational,arithmetic,referenceFromRH rh,FifthChildTapePairs.actual rh grh C Cp,
    FifthChildPairAtSearch.center,FifthChildRootLaw.conditional,FifthChildFieldCount.pointControl rh C Cp,
    FifthChildFieldCount.pointDensity rh,FifthChildFieldCount.thinPrices C (4*closeConstant) (by unfold closeConstant;positivity) 30761,
    FifthChildFieldCount.diagonalBudget,FifthChildFieldCount.proxyBudget C Cp,geometry,
    FifthOwnSeparated.coefficientPrices,rateTop.eventually_ge_atTop 2000]
    with N rational sizes supply pairs center law point dens thin diag proxyRoom geo tape rLarge
  intro q n Q r c e degree hQ hr rough anchor digits bits f fAnchor binary monic fDegree s hs good exactCount P d μ
  letI : Fact q.val.Prime := ⟨(octData q).1⟩
  let R := ShortDescent.rate N
  let K := FifthOwnFieldCount.jointCap N 30761
  let L := proxyCap N C
  let J := (ShortDescent.angleBins N:ℝ)
  let b := exp (-(1/4:ℝ))*FifthChildProxy.boxDensity N q.val
  let k := (P.card:ℝ)
  let v := m N q.val
  have Rbig : 2000≤R := rLarge
  have R0 : 0≤R := by linarith only [Rbig]
  have k0 : 0≤k := Nat.cast_nonneg _
  have qP := (octData q).1.pos
  have qTop := (octData q).2.2
  have qV := (sizes q).widthGuard
  have q2 : 2<q.val := ((by decide : 2<32).trans_le (sizes q).widthLarge).trans qV
  have width := qV.le.trans (sizes q).modulusGuard
  have width2 : 2≤Width N := (by decide : 2≤32).trans (sizes q).widthLarge
  have jP : 0<N.size := (by decide : 0<64).trans_le tape.1
  have σP : 0<ShortScorePhysicalWidth.sigma N := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide : 0<2))) (Nat.pow_pos jP)
  have hm : Height N=ShortScorePhysicalWidth.fieldM N := rfl
  have hQ' : Q∈fieldPrimes (ShortScorePhysicalWidth.fieldM N) := hm ▸ hQ
  have hr' : r∈offsets (ShortScorePhysicalWidth.fieldM N) := hm ▸ hr
  have boxEq : childBox q.val (Cutoff N) (Height N) (Width N) Q r s=P :=
    congrArg (fun M : ℕ => childBox q.val (Cutoff N) M (childV N) Q r s) hm
  have S := (law n Q r q.val degree q2 qTop f s hs).1
  rw [FifthChildFieldCount.normalizerEq] at S
  have countLower : v/2≤k := by
    have raw := ((rational q).2.2.2.2.2 Q hQ r hr s hs good).1
    have eq := childBoxCount hQ hr s hs (y:=Cutoff N) (V:=Width N)
    rw [eq,boxEq] at raw
    exact raw
  have vP : 0<v := (exp_pos _).trans_le (supply q).1
  have kP : 0<k := (half_pos vP).trans_le countLower
  have Pnonempty : P.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp kP)
  have dLaw (w : ℕ×ℕ) (hw : w∈P) : 0<b ∧ exp (-(2048*H N))≤density N q.val Q r w ∧
      b≤density N q.val Q r w ∧ density N q.val Q r w≤2*b := by
    with_reducible exact dens q.val (Cutoff N) Q r s qP qTop hQ' hr' width2 w hw
  obtain ⟨w,hw⟩ := Pnonempty
  have bP : 0<b := by
    with_reducible exact (dLaw w hw).1
  have pointMass : k*exp (-(2048*H N))≤d := by
    change (P.card:ℝ)*exp (-(2048*H N))≤∑w∈P,density N q.val Q r w
    rw [←nsmul_eq_mul,←sum_const]
    with_reducible exact sum_le_sum (fun w hw => (dLaw w hw).2.1)
  have dP : 0<d := (mul_pos kP (exp_pos _)).trans_le pointMass
  have pControl (w) (hw : w∈P) := by
    have data : PointData q.val (Cutoff N) (ShortScorePhysicalWidth.fieldM N) (childV N) Q r s w := by
      with_reducible exact (@FifthChildAlgebra.pointData q.val (Cutoff N) (ShortScorePhysicalWidth.fieldM N)
        (childV N) Q r s hQ' hr' w hw)
    have ctr : |(FieldIncidences.evaluation f w:ℝ)/(q.val:ℝ)|≤radius N q.val Q r w/2 := by
      exact center n q.val (Cutoff N) Q r c e s w degree qP hQ' hr' data anchor digits bits
    with_reducible exact point n q.val Q r (Cutoff N) degree q2 qV qTop hQ' hr' f s hs w hw ctr
  have cap (w : ℕ×ℕ) (hw : w∈P) (a : Fin (n+2)→ℤ) :
      0≤pointProxy N n q.val Q r C f w a ∧ pointProxy N n q.val Q r C f w a≤L*density N q.val Q r w := by
    with_reducible exact (pControl w hw).1 a
  have typ (w : ℕ×ℕ) (hw : w∈P) (a : Fin (n+2)→ℤ) (ok : ¬pointBad N n q.val Q r f w a) :
      |pointProxy N n q.val Q r C f w a-density N q.val Q r w|≤density N q.val Q r w/64 := by
    with_reducible exact (pControl w hw).2.1 a ok
  have score (w : ℕ×ℕ) (hw : w∈P) : FifthChildRootLaw.conditionalMean N n Q r q.val f s
      (fun a => if pointBad N n q.val Q r f w a then 1 else 0)≤exp (-(70*R)) := by
    with_reducible exact (pControl w hw).2.2
  have pair (w z : ℕ×ℕ) (hw : w∈P) (hz : z∈P) (ne : w≠z) :
      |FifthChildRootLaw.conditionalMean N n Q r q.val f s
        (fun a => pointCount N n q.val Q r f w a*pointCount N n q.val Q r f z a)|≤
        2*(N.size:ℝ)^30760*density N q.val Q r w*density N q.val Q r z ∧
      (1/J≤|(z.1:ℝ)/z.2-(w.1:ℝ)/w.2| →
        |FifthChildRootLaw.conditionalMean N n Q r q.val f s
          (fun a => pointResidual N n q.val Q r C f w a*pointResidual N n q.val Q r C f z a)|≤
          density N q.val Q r w*density N q.val Q r z*exp (-(76*R))) := by
    have width' : childV N≤3*ShortScorePhysicalWidth.fieldM N/4 := by rw [←hm]; exact width
    with_reducible
      have p := pairs n q.val (Cutoff N) Q r c e degree q2 qV qTop width' hQ' hr' rough anchor digits bits
        fAnchor binary monic fDegree s hs w z hw hz ne
      simpa only [pointCount,pointResidual,FifthChildFieldCount.density,dividedValue,radius,FifthChildPointCase.value,
        FifthChildPairAtSearch.radius] using p
  have close (vw) (h : vw∈closePairs N P) :
      FifthChildRootLaw.conditionalMean N n Q r q.val f s (fun a => pointCount N n q.val Q r f vw.1 a*pointCount N n q.val Q r f vw.2 a)≤
        K*(density N q.val Q r vw.1*density N q.val Q r vw.2) := by
    unfold closePairs at h
    with_reducible obtain ⟨p,ne,_⟩ := mem_filter.mp h
    with_reducible obtain ⟨hv,hw⟩ := mem_product.mp p
    let E := FifthChildRootLaw.conditionalMean N n Q r q.val f s
      (fun a => pointCount N n q.val Q r f vw.1 a*pointCount N n q.val Q r f vw.2 a)
    have bound : E≤2*(N.size:ℝ)^30760*density N q.val Q r vw.1*density N q.val Q r vw.2 := by
      have p := (le_abs_self E)
      with_reducible exact p.trans (pair vw.1 vw.2 hv hw ne).1
    have j2 : (2:ℝ)≤N.size := by exact_mod_cast ((by decide : 2≤64).trans tape.1)
    have K2 : 2*(N.size:ℝ)^30760≤K := by
      change 2*(N.size:ℝ)^30760≤(N.size:ℝ)^30761+1
      calc
        _ ≤ (N.size:ℝ)*(N.size:ℝ)^30760 := mul_le_mul_of_nonneg_right j2 (pow_nonneg (Nat.cast_nonneg _) _)
        _ = (N.size:ℝ)^30761 := (pow_succ' (N.size:ℝ) 30760).symm
        _ ≤ _ := le_add_of_nonneg_right zero_le_one
    exact bound.trans (by
      have d0 : 0≤density N q.val Q r vw.1 := by
        with_reducible exact (exp_pos _).le.trans (dLaw vw.1 hv).2.1
      have d1 : 0≤density N q.val Q r vw.2 := by
        with_reducible exact (exp_pos _).le.trans (dLaw vw.2 hw).2.1
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right K2 (mul_nonneg d0 d1))
  have far (w) (hw : w∈P) (z) (hz : z∈P) (ne : w≠z)
      (gap : 1/J≤|(z.1:ℝ)/z.2-(w.1:ℝ)/w.2|) :
      |FifthChildRootLaw.conditionalMean N n Q r q.val f s
        (fun a => pointResidual N n q.val Q r C f w a*pointResidual N n q.val Q r C f z a)|≤
        exp (-(76*R))*(density N q.val Q r w*density N q.val Q r z) := by
    with_reducible exact ((pair w z hw hz ne).2 gap).trans_eq (mul_comm _ _)
  have rawSquare := squareBound N n q.val Q r C f s P K (exp (-(76*R))) σP jP S cap close far (exp_pos _).le
  have pairPrice : ((closePairs N P).card:ℝ)≤(4*closeConstant)*k^2/J := by
    unfold FifthChildSlopeGrid.actualClose at exactCount
    rw [boxEq] at exactCount
    have same : FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) P=closePairs N P := by
      unfold FifthChildSlopeGrid.pairSet FifthChildSlopeGrid.close closePairs
      exact Finset.filter_congr_decidable _ _ _
    rw [same] at exactCount
    have given : ((closePairs N P).card:ℝ)≤closeConstant*v^2/J := exactCount
    have a : v≤2*k := by linarith only [countLower]
    have p := pow_le_pow_left₀ vP.le a 2
    exact given.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p (by unfold closeConstant;positivity)) thin.1.le).trans_eq (by ring))
  have weights (w : ℕ×ℕ) (hw : w∈P) : b≤density N q.val Q r w ∧ density N q.val Q r w≤2*b := by
    with_reducible exact (dLaw w hw).2.2
  have thinAll := weightedClose N q.val Q r P bP.le (show 0≤4*closeConstant by unfold closeConstant;positivity)
    thin.1 weights pairPrice
  have L0 : 0≤L := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
  have K0 : 0≤K := add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one
  have thinSmall : (K+L^2)*(∑vw∈closePairs N P,density N q.val Q r vw.1*density N q.val Q r vw.2)≤
      d^2*exp (-(65*R)) := by
    have a := mul_le_mul_of_nonneg_left thinAll (add_nonneg K0 (sq_nonneg L))
    change _≤(K+L^2)*((4*(4*closeConstant)/J)*d^2) at a
    rw [←mul_assoc,←mul_div_assoc] at a
    have paid := thin.2
    change (K+L^2)*(4*(4*closeConstant))/J≤exp (-(65*R)) at paid
    exact a.trans ((mul_le_mul_of_nonneg_right paid (sq_nonneg d)).trans_eq (mul_comm _ _))
  have diagSmall : k≤d^2*exp (-(65*R)) := by
    have kBig : exp (FifthOwnRationalPopulation.workScale N/1000000)/2≤k :=
      (div_le_div_of_nonneg_right (supply q).1 (by norm_num)).trans countLower
    have paid := diag
    have p₁ := (div_le_iff₀ (exp_pos _)).mp paid
    have p₂ := mul_le_mul_of_nonneg_right kBig (exp_pos (-(65*R))).le
    have expSq : (exp (-(2048*H N)))^2=exp (-(4096*H N)) := by
      rw [pow_two,←exp_add,←two_mul,mul_neg,←mul_assoc,show (2:ℝ)*2048=4096 by norm_num]
    have expCancel : exp (4096*H N)*exp (-(4096*H N))=1 := by rw [←exp_add,←sub_eq_add_neg,sub_self,exp_zero]
    have diagGuard : 1≤k*(exp (-(2048*H N)))^2*exp (-(65*R)) := by
      rw [expSq]
      have h : exp (4096*H N)≤k*exp (-(65*R)) := by linarith only [p₁,p₂]
      calc
        1 = _ := expCancel.symm
        _ ≤ _ := (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by ring)
    calc
      k = k*1 := (mul_one _).symm
      _ ≤ k*(k*(exp (-(2048*H N)))^2*exp (-(65*R))) := mul_le_mul_of_nonneg_left diagGuard kP.le
      _ = (k*exp (-(2048*H N)))^2*exp (-(65*R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg kP.le (exp_pos _).le) pointMass 2) (exp_pos _).le
  let μerr := FifthChildRootLaw.conditionalMean N n Q r q.val f s (fun a => (residualSum N n q.val Q r C f P a)^2)
  let Berr := (L+1)*FifthChildRootLaw.conditionalMean N n Q r q.val f s (badWeight N n q.val Q r f P)
  have Rbound : μerr≤3*d^2*exp (-(65*R)) := by
    have farSmall := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show -(76*R)≤ -(65*R) by linarith only [R0])) (sq_nonneg d)
    change μerr≤k+(K+L^2)*(∑vw∈closePairs N P,density N q.val Q r vw.1*density N q.val Q r vw.2)+exp (-(76*R))*d^2 at rawSquare
    linarith only [rawSquare,diagSmall,thinSmall,farSmall]
  have Bbound : Berr≤d*exp (-(69*R)) := by
    have p := exceptionMean N n q.val Q r f s P (exp (-(70*R))) S score
    have a := mul_le_mul_of_nonneg_left p (by linarith only [L0] : 0≤L+1)
    change Berr≤(L+1)*(d*exp (-(70*R))) at a
    calc
      _ ≤ (L+1)*(d*exp (-(70*R))) := a
      _ = d*((L+1)*exp (-(70*R))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left proxyRoom dP.le
  have forM : 3*exp (-(65*R))≤1/512 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<512)]
    have h : 1536≤exp (65*R) := by linarith only [add_one_le_exp (65*R),Rbig]
    linarith only [h]
  have forB : exp (-(69*R))≤1/64 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp (69*R),Rbig])
  have mOk : μerr≤d^2/512 := calc
    _ ≤ 3*d^2*exp (-(65*R)) := Rbound
    _ = d^2*(3*exp (-(65*R))) := by ring
    _ ≤ d^2*(1/512) := mul_le_mul_of_nonneg_left forM (sq_nonneg d)
    _ = _ := by ring
  have bOk : Berr≤d/64 := Bbound.trans ((mul_le_mul_of_nonneg_left forB dP.le).trans_eq (by ring))
  obtain ⟨lower,upper,event⟩ := halfMean N n q.val Q r C f s P σP jP (zero_le_one.trans geo.1) S cap typ dP mOk bOk
  refine ⟨dP,lower,upper,?_,?_⟩
  · have least := mul_le_mul_of_nonneg_right countLower (exp_pos (-(2048*H N))).le
    linarith only [least,pointMass,lower]
  · have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Rbound (by norm_num : (0:ℝ)≤16)) (sq_nonneg d)
    have b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Bbound (by norm_num : (0:ℝ)≤8)) dP.le
    have aa : 16*μerr/d^2≤48*exp (-(65*R)) := a.trans_eq (by field_simp [dP.ne'] <;> ring)
    have bb : 8*Berr/d≤8*exp (-(69*R)) := b.trans_eq (by field_simp [dP.ne'] <;> ring)
    have near := exp_le_exp.mpr (show -(69*R)≤ -(65*R) by linarith only [R0])
    have price : 56*exp (-(65*R))≤exp (-(60*R)) := by
      have room : (56:ℝ)≤exp (5*R) := by linarith only [add_one_le_exp (5*R),Rbig]
      apply (mul_le_mul_of_nonneg_right room (exp_pos _).le).trans
      rw [←exp_add,exp_le_exp]
      linarith only [R0]
    exact event.trans (by linarith only [aa,bb,near,price])

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∃ G : ℝ,0≤G ∧ ∀ᶠ N : ℕ in atTop,∀(q : Octave N) (n Q r : ℕ) (c e : ℕ→ℤ),
      n+2=mainDegree N → Q∈fieldPrimes (Height N) → r∈offsets (Height N) →
      (∀p : ℕ,p.Prime → p≤Cutoff N → ¬p∣N) →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀j,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 → ∀s : ZMod q.val,admissible q.val Q r s →
      ¬IsDeficient N q.val Q r s → ¬FifthChildRationalGrid.gridBad G N q.val Q r s →
      let P := childBox q.val (Cutoff N) (ShortScorePhysicalWidth.fieldM N) (childV N) Q r s
      let d := reference N q.val Q r P
      let μ := FifthChildRootLaw.conditionalMean N n Q r q.val f s (count N n q.val Q r f P)
      0<d ∧ (7/8)*d≤μ ∧ μ≤(9/8)*d ∧
      (7/16)*m N q.val*exp (-(2048*H N))≤μ ∧
      FifthChildRootLaw.conditionalMean N n Q r q.val f s (fun a => if count N n q.val Q r f P a<μ/2 then 1 else 0)≤
        exp (-(60*ShortDescent.rate N)) := by
  obtain ⟨G,G0,grid⟩ := FifthChildSlopeGrid.actualSlopeOriginalLaw rh grh
  refine ⟨G,G0,?_⟩
  filter_upwards [grid,actualWithClose rh grh C Cp] with N grid law
  intro q n Q r c e degree hQ hr rough anchor digits bits f fAnchor binary monic fDegree s hs good gridGood
  exact law q n Q r c e degree hQ hr rough anchor digits bits fAnchor binary monic fDegree s hs good
    ((grid q).2.1 Q hQ r hr s hs gridGood)

end FifthChildConditionalCount
