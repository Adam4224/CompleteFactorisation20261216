module

public import LateInternalConditional
public import LateInternalPopulation

@[expose] public section

/-! Astra 6.2. Integration of the signed pair estimate over the original root distribution, including the close pairs and every exceptional rational population. -/
noncomputable section
namespace LateInternalResidual
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open LateInternalGeometry LateInternalProfile
open OriginalMainCalibration (Mode)
open FifthOwnRationalPopulation (mesh meshRanges timeTop fieldHeight)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainDenominator
open FifthIncomingPublic (BaseFamily)
open OriginalSignedRootTape (finiteMean finiteMass)
open LateInternalConditional (residualValue)
open MainRoutedEarlyResidual (closePrice)
open MainInternalRationalMoment (boxCount)
open FifthChildRationalGrid (markedMean markedMono markedAdd markedScale markedConst)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,(∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let M := fieldHeight N
      let V := width k N (e₀ N)
      let m := childReference q.val (y N) M V
      let b := LateInternalReferenceBudget.ceiling k N (e₀ N) q.val o.ask
      let f := A.form
      FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) M f
        (fun Q r (t : ZMod q.val) xs =>
          (∑v∈childBox q.val (y N) M V Q r t,
            residualValue (q:=q.val) (Q:=Q) (r:=r) k N (e₀ N) o.ask (f Q r) v (PhysicalFiniteSampler.decode (n+2) xs))^2)≤
        (54+3*closePrice)*(D N)^(-7*B N)*(m*b)^2 := by
  filter_upwards [LateInternalConditional.actual late rh grh e₀ fit ω ω0,LateInternalPopulation.rationalPrices late rh grh,
    LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,MainFibreResidualSquare.payments,fit,
    FifthIncomingPooledBudget.parentDenominatorLower rh,meshRanges,timeTop.eventually_ge_atTop 0,geometry] with
      N localSquare pairs scales pay eligibleAt lots meshes H0 geom
  intro n deg q qY o rough B₂ irr mon fd A large M V m b f
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let S := fun Q r t => childBox q.val (y N) M V Q r t
  let E := fun Q r (t : ZMod q.val) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let R := fun Q r (t : ZMod q.val) (x : Fin (n+2)→ℤ) =>
    (∑v∈S Q r t,residualValue (q:=q.val) (Q:=Q) (r:=r) k N (e₀ N) o.ask (f Q r) v x)^2
  let W := fun Q r t => (q.val:ℝ)*finiteMass N.size (sigma k N) (E Q r t)
  let P₀ := MainFibreResidualSquare.powerPrice N
  let η := MainFibreResidualSquare.residualPrice N
  let J := (mesh N:ℝ)
  let count := fun Q r t => (boxCount q.val (y N) M V Q r t:ℝ)
  let close := fun Q r t => ((FifthChildSlopeGrid.pairSet (mesh N) (S Q r t)).card:ℝ)
  have localAt (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (t : ZMod q.val)
      (ht : admissible q.val Q r t) :=
    localSquare n deg q qY o rough irr mon fd A Q hQ r hr t ht
  have contact (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (t : ZMod q.val)
      (ht : admissible q.val Q r t) :
      0<finiteMass N.size (sigma k N) (E Q r t) :=
    (localAt Q hQ r hr t ht).1
  change FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) M f
    (fun Q r t xs => R Q r t (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [NativeLateMainRootTape.publicTape large f R,←OriginalMainLocalCount.sameTape E R contact]
  have sampled := incomingData q
  have refs := scales q.val o sampled.1 sampled.2.1.le qY
  have tL : exp ((2/1000:ℝ)*H N)≤m*b :=
    (exp_le_exp.mpr (by linarith only [H0])).trans refs.2.2.1
  have t0 : 0<m*b := (exp_pos _).trans_le tL
  have b0 : 0≤b := mul_nonneg (mul_nonneg (by norm_num) LateInternalReferenceBudget.Kp.le) refs.1.le
  have P1 : 1≤P₀ := one_le_rpow geom.1 (by norm_num)
  have Pz : 0≤P₀ := zero_le_one.trans P1
  have ez : 0≤η := rpow_nonneg (zero_le_one.trans geom.1) _
  have entry := markedMono q.val M
    (fun Q r t => W Q r t*finiteMean N.size (sigma k N) (E Q r t) (R Q r t))
    (fun Q r t => 3+3*(P₀*b)*count Q r t+3*(P₀*b^2)*close Q r t+
      3*(η*b^2)*(count Q r t)^2) (fun Q hQ r hr t ht => by
      have l := localAt Q hQ r hr t ht
      have a : 0≤W Q r t := mul_nonneg (Nat.cast_nonneg _) l.1.le
      have p0 : 0≤1+P₀*b*count Q r t+P₀*b^2*close Q r t+η*b^2*(count Q r t)^2 := by
        have x : 0≤P₀*b*count Q r t :=
          mul_nonneg (mul_nonneg Pz b0) (Nat.cast_nonneg (S Q r t).card)
        have y : 0≤P₀*b^2*close Q r t := mul_nonneg (mul_nonneg Pz (sq_nonneg b))
          (Nat.cast_nonneg (FifthChildSlopeGrid.pairSet (mesh N) (S Q r t)).card)
        have z := mul_nonneg (mul_nonneg ez (sq_nonneg b)) (sq_nonneg (count Q r t))
        linarith only [x,y,z]
      have pay := mul_le_mul l.2.2 l.2.1 a p0
      change W Q r t*finiteMean N.size (sigma k N) (E Q r t) (R Q r t)≤
        3+3*(P₀*b)*count Q r t+3*(P₀*b^2)*close Q r t+3*(η*b^2)*(count Q r t)^2
      rw [mul_comm (W Q r t)]
      exact pay.trans_eq (show (1+P₀*b*count Q r t+P₀*b^2*close Q r t+η*b^2*(count Q r t)^2)*3 = _ by ring))
  rw [markedAdd,markedAdd,markedAdd,markedScale,markedScale,markedScale] at entry
  obtain ⟨one,two,thin⟩ := pairs (e₀ N) q.val eligibleAt.1 eligibleAt.2 sampled.1 sampled.2.1.le qY
  have angled : markedMean q.val M close≤closePrice*m^2/J := by
    rw [show J=(ShortDescent.angleBins N:ℝ) from congrArg (fun j : ℕ => (j:ℝ)) (FifthChildRationalGrid.meshEq N)]
    exact thin
  have c := markedConst q.val M lots.2.2.1 (by norm_num : (0:ℝ)≤3)
  have one' := mul_le_mul_of_nonneg_left one (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg Pz b0))
  have two' := mul_le_mul_of_nonneg_left two (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg ez (sq_nonneg b)))
  have angled' := mul_le_mul_of_nonneg_left angled
    (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg Pz (sq_nonneg b)))
  have diag : P₀*(m*b)≤η*(m*b)^2 := by
    have a : 1≤exp (-(2/1000:ℝ)*H N)*(m*b) := by
      rw [show -(2/1000:ℝ)*H N=-((2/1000:ℝ)*H N) by ring,exp_neg]
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ (exp_pos _)).mpr (by simpa only [one_mul] using tL)
    have z := mul_le_mul_of_nonneg_left a Pz
    have h := mul_le_mul_of_nonneg_right pay.1 t0.le
    have b := mul_le_mul_of_nonneg_right (by linarith only [z,h] : P₀≤η*(m*b)) t0.le
    simpa only [pow_two,mul_assoc] using b
  have tz : 1≤m*b := (one_le_exp (by linarith only [H0])).trans tL
  have etaT : 1≤η*(m*b)^2 :=
    (one_le_mul_of_one_le_of_one_le P1 tz).trans diag
  have J1 : 1≤J := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshes.1)
  have J0 : 0<J := zero_lt_one.trans_le J1
  have sqJ1 : 1≤sqrt J := by simpa using sqrt_le_sqrt J1
  have sqJ : sqrt J≤J := by
    nlinarith only [sq_sqrt J0.le,mul_nonneg (sqrt_nonneg J) (sub_nonneg.mpr sqJ1)]
  have near : P₀/J≤η := by
    have eq : J=(ShortDescent.angleBins N:ℝ) := congrArg (fun j : ℕ => (j:ℝ)) (FifthChildRationalGrid.meshEq N)
    rw [←eq] at pay
    exact
    (div_le_div_of_nonneg_left Pz (zero_lt_one.trans_le sqJ1) sqJ).trans pay.2
  have Wclose : 3*(P₀*b^2)*(closePrice*m^2/J)≤3*closePrice*(η*(m*b)^2) := by
    have z := mul_le_mul_of_nonneg_right near (sq_nonneg (m*b))
    have eq : 3*(P₀*b^2)*(closePrice*m^2/J)=3*closePrice*((P₀/J)*(m*b)^2) := by ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left z (by unfold closePrice;norm_num)
  have bounded := entry.trans (add_le_add (add_le_add (add_le_add c one') angled') two')
  have collapse : 3+3*(P₀*b)*(6*m)+3*(P₀*b^2)*(closePrice*m^2/J)+3*(η*b^2)*(11*m^2)≤
      (54+3*closePrice)*η*(m*b)^2 := by
    rw [show 3*(P₀*b)*(6*m)=18*(P₀*(m*b)) by ring,
      show 3*(η*b^2)*(11*m^2)=33*(η*(m*b)^2) by ring]
    linarith only [diag,etaT,Wclose]
  exact bounded.trans collapse

end LateInternalResidual
#print axioms LateInternalResidual.original
