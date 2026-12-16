module

public import MainWeightedGlobalMean

@[expose] public section

/-! Astra 6.2. Upper excess of the actual count on the shared public field,
including all admissible rational fibres of a printed internal main step. -/
noncomputable section
namespace MainOriginalCountExcess

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest OriginalSignedRootTape FifthChildAlgebra
open scoped Classical Topology BigOperators

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def rationalOver (N e q Q r : ℕ) [NeZero q] (s : ZMod q) : ℝ :=
  let V := internalWidth N e
  max (((childBox q (y N) (M N) V Q r s).card:ℝ)-(9/4)*childReference q (y N) (M N) V) 0

/-- The full-box excess keeps the original rational error after subtracting
the principal value and the Dirichlet allowance. -/
theorem rationalSquare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ e q : ℕ,baseBits N≤e → e≤firstBits N →
      (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
      letI : Fact q.Prime := ⟨pr⟩
      let m := childReference q (y N) (M N) (internalWidth N e)
      FifthChildRationalGrid.markedMean q (M N) (fun Q r s => (rationalOver N e q Q r s)^2)≤
        exp (-(24/25:ℝ)*H N)*(m/4)^2 := by
  obtain ⟨C,C0,energy⟩ := childResidual grh
  filter_upwards [MainInternalRationalLaw.allowances rh C0,MainInternalRationalLaw.residual rh,
    MainInternalRationalLaw.guards,MainInternalRational.referenceFloor rh,
    baseTop.eventually_ge_atTop 32,FifthIncomingPooledBudget.parentDenominatorLower rh,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1] with N allowances failures guards floor base lots H1
  intro e q elo ehi pr qlo qhi m
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let Y := y N
  let E := fun Q r s => childExcess C q Y (M N) V Q (r,s)
  obtain ⟨yM,VM,qM,_⟩ := guards e q ehi qhi
  have M32 := lots.1
  have hM : 0<M N := (by decide : 0<32).trans_le M32
  have q4 : 4≤q := (by decide : 4≤32).trans (base.trans qlo)
  have m0 : 0<m := (exp_pos _).trans_le (floor e q elo ehi pr qlo qhi)
  have a := allowances e q elo ehi pr qlo qhi 1 zero_lt_one (by rw [log_one];linarith only [H1])
  simp only [one_pow,mul_one] at a
  have cap (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q) (hs : admissible q Q r s) :
      (rationalOver N e q Q r s)^2≤(E Q r s)^2 := by
    let T := ((childBox q Y (M N) V Q r s).card:ℝ)
    let P := MainInternalRationalMoment.principal q Y (M N) V Q
    let A := childAllowance C q (M N) V Q
    have h : |T-P|-A≤E Q r s := by
      dsimp only [T]
      rw [←childBoxCount hQ hr s hs]
      exact le_max_left _ _
    have u : P≤2*m := MainInternalRationalMoment.principalCap M32 q4 pr hQ
    have z : A≤m/4 := a Q hQ
    have lo : T-(9/4)*m≤E Q r s := by linarith only [h,u,z,le_abs_self (T-P)]
    change (max (T-(9/4)*m) 0)^2≤_
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le lo (le_max_right _ _)) 2
  apply (FifthChildRationalGrid.markedMono q (M N) _ _ cap).trans
  rw [FifthChildRationalGrid.markedMeanSum]
  let S := ∑Q∈fieldPrimes (M N),∑t∈allowedLabels q (M N) Q,(E Q t.1 t.2)^2
  let F := ((3*M N/4:ℕ):ℝ)
  let d := envSize (M N)*(q:ℝ)
  have hF : 0<F := Nat.cast_pos.mpr (show 0<3*M N/4 by omega)
  have hd : 0<d := mul_pos lots.2.2.1 (Nat.cast_pos.mpr pr.pos)
  have ef : F*S≤residualPrice q Y (M N) V := energy q Y (M N) V hM yM VM qM
  have hfail := failures e q elo ehi pr qlo qhi
  have positive : 0<F*d*(m/4)^2 := mul_pos (mul_pos hF hd)
    (sq_pos_of_pos (div_pos m0 (by norm_num)))
  have cut : residualPrice q Y (M N) V/(F*d*(m/4)^2)≤exp (-(24/25:ℝ)*H N) := by
    convert hfail using 1
    dsimp only [failureBound,F,d,Y,V]
    ring
  have priced := (div_le_iff₀ positive).mp cut
  change S/d≤exp (-(24/25:ℝ)*H N)*(m/4)^2
  apply (div_le_iff₀ hd).mpr
  apply (mul_le_mul_iff_right₀ hF).mp
  exact ef.trans (priced.trans_eq (by ring))

/-- Original finite root likelihood bounds the integral of a nonnegative
rational statistic by three times its prospective uniform slope integral. -/
theorem rationalOnMarks {N n q : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (G : ℕ→ℕ→ZMod q→ℝ)
    (g0 : ∀ Q r s,0≤G Q r s)
    (root : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s,
      admissible q Q r s →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) E ∧
      (q:ℝ)*finiteMass N.size (ShortScorePhysicalWidth.sigma N) E≤3) :
    FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) (M N) f
      (fun Q r s _ => G Q r s)≤3*FifthChildRationalGrid.markedMean q (M N) G := by
  let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let T := fun Q r s (_ : Fin (n+2)→ℤ) => G Q r s
  rw [OriginalMainCountAtPrintedStep.publicTape large sp f T,
    ←sameTape E T (fun Q hQ r hr s hs => (root Q hQ r hr s hs).1),
    ←FifthChildRationalGrid.markedScale]
  apply FifthChildRationalGrid.markedMono
  intro Q hQ r hr s hs
  rw [OriginalUniformBandMix.rootMeanConst (E Q r s) (root Q hQ r hr s hs).1]
  exact mul_le_mul_of_nonneg_right (root Q hQ r hr s hs).2 (g0 Q r s)

/-- Upper excess of the true ordinary or weighted count on the public
finite law. The second bound normalizes by the total original marked mass. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀ o : Mode e (next N e θ) ω ω0,∀ A : BaseFamily N n,
    ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let b := envelope N q V o.ask
    let Z := MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask
    let u := FifthIncomingPublic.originalSampler N large sp
    let M₀ := FifthIncomingPublic.markedMean u (M N) (fieldForm A) (fun _ _ (_ : ZMod q) _ => 1)
    let tail := FifthIncomingPublic.markedMean u (M N) (fieldForm A) (fun Q r s xs =>
      (max (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)-(D N)^(17001:ℝ)*(m*b)) 0)^2)
    tail≤5*(D N)^(-7*B N)*(m*b)^2 ∧ tail/M₀≤(D N)^(-6*B N)*(m*b)^2 := by
  filter_upwards [rationalSquare rh grh,OriginalMainCountAtPrintedStep.original rh grh ω ω0,
    MainWeightedGlobalMean.original rh grh ω ω0,scalarPrices,OriginalMainProxyCap.point rh ω ω0,
    OriginalMainPhysicalVolume.integerSize,printedStep,OriginalMainNearTape.transfer,
    baseTop.eventually_ge_atTop 3,
    OriginalWeightedExcess.exponentialReserve 7 34000 (24/25) (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1,Dtop.eventually_ge_atTop 40]
    with N rational signed mean prices proxy intSize step tape base debt B1 D40
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp V m b Z u M₀ tail
  letI : Fact q.Prime := ⟨pr⟩
  let f := fieldForm A
  let P := (D N)^(17000:ℝ)
  let σ := ShortScorePhysicalWidth.sigma N
  let S := fun Q r s => childBox q (y N) (M N) V Q r s
  let T := fun Q r s (x : Fin (n+2)→ℤ) => ∑v∈S Q r s,
    residual N (FifthSourceUnit.step Q r v).natAbs o.ask (FifthChildPairAtSearch.radius N q Q r v)
      (FifthChildPointCase.value q Q r (f Q r) v x)
  let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let G := fun Q r s => rationalOver N e q Q r s
  have D1 : 1≤D N := (by norm_num : (1:ℝ)≤40).trans D40
  have D0 : 0<D N := zero_lt_one.trans_le D1
  have q2 : 2<q := (by decide : 2<3).trans_le (base.trans qlo)
  have b0 : 0≤b := (exp_pos _).le.trans (floorEnvelope N q V o.ask)
  have P0 : 0≤P := rpow_nonneg D0.le _
  have signedData := signed n e q deg elo ehi pr qlo qhi rough o A large sp
  have mb0 : 0≤m*b := (exp_pos _).le.trans signedData.2.1
  have steps := step e elo ehi
  have root (Q : ℕ) (_ : Q∈fieldPrimes (M N)) (r : ℕ) (_ : r∈offsets (M N))
      (s : ZMod q) (hs : admissible q Q r s) :
      0<finiteMass N.size σ (E Q r s) ∧ (q:ℝ)*finiteMass N.size σ (E Q r s)≤3 := by
    have qY : q≤childY N := qhi.trans (Nat.pow_le_pow_right (by decide) ehi)
    have ht := tape n q Q r deg q2 qY (f Q r) s hs (fun _ => 0) (by simp)
    exact ⟨(div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le ht.1,ht.2.1⟩
  have markedG := rationalOnMarks large sp f (fun Q r s => (G Q r s)^2) (fun _ _ _ => sq_nonneg _) root
  have rationalBound := rational e q elo ehi pr qlo qhi
  have GS : FifthIncomingPublic.markedMean u (M N) f (fun Q r s _ => (G Q r s)^2)≤
      3*(exp (-(24/25:ℝ)*H N)*(m/4)^2) :=
    markedG.trans (mul_le_mul_of_nonneg_left rationalBound (by norm_num))
  have point (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q) (v : ℕ×ℕ) (hv : v∈S Q r s) (x : Fin (n+2)→ℤ) :
      let h := (FifthSourceUnit.step Q r v).natAbs
      let z := FifthChildPointCase.value q Q r (f Q r) v x
      (test o.ask).read z-residual N h o.ask (FifthChildPairAtSearch.radius N q Q r v) z≤P*b := by
    intro h z
    have pv := FifthChildAlgebra.pointData s hQ hr hv
    have hp : 0<h := Int.natAbs_pos.mpr (stepPositive pv).ne'
    have hV : h≤M N*V := stepBound pv
    have kV : 1≤2*V^2 := by
      have vp : 0<V := (Nat.zero_le _).trans_lt (pv.below.trans_le (denominatorLe pv.denominator))
      have z := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 vp.ne')
      omega
    have hN := (intSize e h 1 θ elo ehi steps.1 steps.2.1 steps.2.2.1 hp hV (by decide) kV).1
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip pv
    have p := proxy e q h v.2 θ ((v.1:ℝ)/v.2) o elo ehi steps.1 steps.2.1 steps.2.2.1
      pr.pos qhi hp hV hN bL (denominatorLe pv.denominator) t0 (t1.trans (by norm_num)) z
    have nonneg : 0≤density N q Q r o.ask v := refNonneg _ _ _
    exact p.2.2.trans ((mul_le_mul_of_nonneg_right (prices.2.2 h hN) nonneg).trans
      (mul_le_mul_of_nonneg_left (boundEnvelope N q V o.ask Q r s hQ hr v hv) P0))
  have pointwise (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q) (x : Fin (n+2)→ℤ) :
      (max (Z Q r s x-(D N)^(17001:ℝ)*(m*b)) 0)^2≤2*(T Q r s x)^2+2*(P*b)^2*(G Q r s)^2 := by
    have sum := sum_le_sum (s:=S Q r s) (fun v hv => point Q hQ r hr s v hv x)
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at sum
    change Z Q r s x-T Q r s x≤((S Q r s).card:ℝ)*(P*b) at sum
    have card : ((S Q r s).card:ℝ)≤(9/4)*m+G Q r s := by
      have z : ((S Q r s).card:ℝ)-(9/4)*m≤G Q r s := le_max_left _ _
      linarith only [z]
    have P1 : P*D N=(D N)^(17001:ℝ) := by
      simpa only [rpow_one,show (17000:ℝ)+1=17001 by norm_num] using
        (rpow_add D0 17000 1).symm
    have ceiling : ((9/4)*m)*(P*b)≤(D N)^(17001:ℝ)*(m*b) := by
      rw [←P1]
      have dp : (9/4:ℝ)≤D N := (by norm_num : (9/4:ℝ)≤40).trans D40
      calc
        _ = (9/4)*(P*(m*b)) := by ring
        _ ≤ D N*(P*(m*b)) := mul_le_mul_of_nonneg_right dp (mul_nonneg P0 mb0)
        _ = _ := by ring
    have raw := sum.trans (mul_le_mul_of_nonneg_right card (mul_nonneg P0 b0))
    rw [add_mul] at raw
    have excess : Z Q r s x-(D N)^(17001:ℝ)*(m*b)≤|T Q r s x|+(P*b)*G Q r s := by
      nlinarith only [raw,ceiling,le_abs_self (T Q r s x)]
    have G0 : 0≤G Q r s := le_max_right _ _
    have nonneg := add_nonneg (abs_nonneg (T Q r s x)) (mul_nonneg (mul_nonneg P0 b0) G0)
    have bound := pow_le_pow_left₀ (le_max_right _ _) (max_le excess nonneg) 2
    have square : (|T Q r s x|)^2=(T Q r s x)^2 := sq_abs _
    nlinarith only [bound,square,sq_nonneg (|T Q r s x|-(P*b)*G Q r s)]
  have eb := FifthIncomingPublic.orderedOnMarks u (M N) f _ _ (fun Q hQ r hr s xs _ =>
    pointwise Q hQ r hr s (PhysicalFiniteSampler.decode (n+2) xs))
  rw [FifthIncomingPublic.addOnMarks,FifthIncomingPublic.scaleOnMarks,FifthIncomingPublic.scaleOnMarks] at eb
  have signedBound := mul_le_mul_of_nonneg_left signedData.2.2 (by norm_num : (0:ℝ)≤2)
  have ratBound := mul_le_mul_of_nonneg_left GS (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg (P*b)))
  have P2 : P^2=(D N)^(34000:ℝ) := by
    dsimp only [P]
    rw [pow_two,←rpow_add D0]
    congr 1
    norm_num
  have tiny : P^2*exp (-(24/25:ℝ)*H N)≤(D N)^(-7*B N) := by
    rw [P2]
    apply (mul_le_mul_of_nonneg_left debt (rpow_nonneg D0.le _)).trans_eq
    rw [←rpow_add D0]
    congr 1
    ring
  have priceCalc :
      2*(2*(D N)^(-7*B N)*(m*b)^2)+2*(P*b)^2*(3*(exp (-(24/25:ℝ)*H N)*(m/4)^2)) ≤
        5*(D N)^(-7*B N)*(m*b)^2 := by
    have t := mul_le_mul_of_nonneg_right tiny (sq_nonneg (m*b))
    have n := mul_nonneg (rpow_nonneg D0.le (-7*B N)) (sq_nonneg (m*b))
    nlinarith only [t,n]
  have bt : tail≤5*(D N)^(-7*B N)*(m*b)^2 := eb.trans ((add_le_add signedBound ratBound).trans priceCalc)
  refine ⟨bt,?_⟩
  have mass : (1/8:ℝ)≤M₀ := (mean n e q deg elo ehi pr qlo qhi rough o A large sp).1
  have mp : 0<M₀ := (by norm_num : (0:ℝ)<1/8).trans_le mass
  have ds : 40≤(D N)^(B N) := D40.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le D1 B1)
  have prod := mul_le_mul_of_nonneg_right ds (rpow_nonneg D0.le (-7*B N))
  rw [←rpow_add D0,show B N+ -7*B N=-6*B N by ring] at prod
  apply (div_le_iff₀ mp).mpr
  have charge := mul_le_mul_of_nonneg_right prod (sq_nonneg (m*b))
  have priced := mul_le_mul_of_nonneg_left mass
    (mul_nonneg (rpow_nonneg D0.le (-6*B N)) (sq_nonneg (m*b)))
  nlinarith only [bt,charge,priced]

end MainOriginalCountExcess

#print axioms MainOriginalCountExcess.rationalSquare
#print axioms MainOriginalCountExcess.original
