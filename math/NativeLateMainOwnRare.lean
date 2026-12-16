module

public import NativeLateMainFixedTag
public import NativeLateMainUnmarkedGuard
public import NativeLateMainJointLaw

@[expose] public section

/-! Astra 6.2. A fixed late source tag has a rare genuinely deficient
physical population before and after setup on the unmarked law. -/
noncomputable section
namespace NativeLateMainOwnRare
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Tagged)
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (reference scaleTop timeTop)
open NativeLateMainSchedule (sourceWidth sigma)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainRootTape (sigmaPos)
open FifthIncomingPublic (BaseFamily)
open PhysicalAcceptedMoments (accept)
open MainPrivateGenusLimit (Rough)
open OriginalFieldLaw FiniteExpectation
open scoped Classical Topology
set_option maxHeartbeats 7600000
set_option maxRecDepth 18000
set_option linter.hashCommand false

def rationalReference (k N : ℕ) (i : Fin 5) (p : ℕ) : ℝ :=
  reference (y N) (M N) (sourceWidth k N i) p

def deficient (k N : ℕ) (i : Fin 5) (p Q r : ℕ) : Prop :=
  ((rationalPoints k N i p Q r).card:ℝ)<rationalReference k N i p/2

def rare (k N : ℕ) (i : Fin 5) (p Q r : ℕ) : Prop :=
  ¬IsUnit (Q:ZMod N) ∨ deficient k N i p Q r

theorem prospective {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (p : ℕ),Tagged N i p →
      0<rationalReference k N i p ∧
      originalMean (M N) (fun Q r=>if deficient k N i p Q r then (1:ℝ) else 0)≤
        4*exp (-FifthOwnRationalPopulation.workScale N/12000) := by
  filter_upwards [NativeLateMainFixedTag.original late rh (1/2) (by norm_num)] with N count
  intro i p tag
  obtain ⟨m0,base,_,price⟩ := count i p tag
  refine ⟨m0,?_⟩
  apply (originalMono (M N) _ _ (fun Q hQ r _=>?_)).trans
    (price.trans_eq (by ring))
  let m := rationalReference k N i p
  have mp : 0<m := m0
  have low : 1≤PhysicalSourceRationalCentre.scale (M N) Q := (base Q hQ).1
  by_cases shortage : deficient k N i p Q r
  · have small : ((rationalPoints k N i p Q r).card:ℝ)<m/2 := shortage
    have n : ((rationalPoints k N i p Q r).card:ℝ)/m<1/2 :=
      (div_lt_iff₀ mp).mpr (small.trans_eq (by ring))
    have x : (1/2:ℝ)< |((rationalPoints k N i p Q r).card:ℝ)/m-PhysicalSourceRationalCentre.scale (M N) Q| := by
      linarith only [neg_le_abs (((rationalPoints k N i p Q r).card:ℝ)/m-PhysicalSourceRationalCentre.scale (M N) Q),n,low]
    change (if deficient k N i p Q r then (1:ℝ) else 0)≤
      (if (1/2:ℝ)< |((rationalPoints k N i p Q r).card:ℝ)/m-PhysicalSourceRationalCentre.scale (M N) Q| then 1 else 0)
    simp only [if_pos shortage,if_pos x,le_refl]
  · rw [if_neg shortage]
    split <;> norm_num

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (K : ℝ) (Kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(i : Fin 5) (p : ℕ),Tagged N i p →
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
        (large : 64≤N.size) (env : 0<envSize (M N)),
    let J := NativeLateMainJointLaw.law k N (M N) (n+2) large env
    let A := NativeLateMainJointLaw.accepted (N:=N) base.form
    let B := fun z : PhysicalRootedLaw.Tape=>rare k N i p z.1.1 z.1.2
    1/2≤J.prob A ∧ J.prob B≤exp (-(K*H N)) ∧
      (conditioned J A).prob B≤2*exp (-(K*H N)) := by
  filter_upwards [prospective late rh,NativeLateMainUnmarkedGuard.original late rh 1 zero_lt_one,
    PhysicalRationalNonunit.original rh (K+2) (by linarith only [Kp]),
    scaleTop.eventually_ge_atTop (12000*(K+2)),
    timeTop.eventually_ge_atTop 100] with N count guard close scales big
  intro nz odd rough i p tag n deg F base large env J A B
  let C := OriginalFiniteCoefficientLaw.vectors (sigma k N) N.size (sigmaPos k large)
    ((by decide : 0<64).trans_le large) (n+2)
  have hEq : J.prob A=originalMean (M N) (fun Q r=>C.prob (accept (N:=N) Q r (base.form Q r))) :=
    PhysicalUnmarkedLaw.integrate C (M N) env (fun Q r xs=>if accept (N:=N) Q r (base.form Q r) xs then 1 else 0)
  have loss := guard odd rough deg base (sigmaPos k large) ((by decide : 0<64).trans_le large)
  have short : 3*exp (-(1*H N))≤1/2 := by
    have e : 6≤exp (H N) := by linarith only [add_one_le_exp (H N),big]
    rw [one_mul,exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [e])
  have keep : 1/2≤J.prob A := by
    rw [hEq]
    change 1-originalMean (M N) (fun Q r=>C.prob (accept (N:=N) Q r (base.form Q r)))≤_ at loss
    linarith only [loss,short]
  let X := fun Q r=>if rare k N i p Q r then (1:ℝ) else 0
  let Y := fun (Q : ℕ) (_r : ℕ)=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1
  let Z := fun Q r=>if deficient k N i p Q r then (1:ℝ) else 0
  have fEq : J.prob B=originalMean (M N) X := by
    change (joint (PhysicalUnmarkedLaw.rational (M N) env) (fun _=>C)).mean (fun z=>X z.1.1 z.1.2)=_
    rw [jointMean]
    simp only [Law.mean_const]
    exact PhysicalUnmarkedLaw.rationalMean (M N) env X
  have f := originalMono (M N) X (fun Q r=>Y Q r+Z Q r) (fun Q _ r _=>by
    by_cases u : IsUnit (Q:ZMod N) <;> by_cases z : deficient k N i p Q r <;> simp [X,Y,Z,rare,u,z])
  rw [FifthOwnRationalPopulation.meanAdd] at f
  have Y0 : originalMean (M N) Y≤exp (-((K+2)*H N)) := by
    refine (originalMono (M N) Y _ ?_).trans close
    intro Q _ r _
    by_cases u : IsUnit (Q:ZMod N) <;> simp [Y,u]
  have w : 12000*(K+2)*H N≤FifthOwnRationalPopulation.workScale N :=
    mul_le_mul_of_nonneg_right scales (by linarith only [big])
  have e := exp_le_exp.mpr (show -FifthOwnRationalPopulation.workScale N/12000≤-((K+2)*H N) by linarith only [w])
  have z := (count i p tag).2.trans (mul_le_mul_of_nonneg_left e (by norm_num))
  have five : 5*exp (-((K+2)*H N))≤exp (-(K*H N)) := by
    calc
      _ = exp (log 5-((K+2)*H N)) := by rw [sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ)<5)]
      _ ≤ _ := exp_le_exp.mpr (by linarith only [big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)])
  have cap : J.prob B≤exp (-(K*H N)) := by
    rw [fEq]
    linarith only [f,Y0,z,five]
  have kept := (AcceptedCountTransfer.restrict_test J A B).trans cap
  have n0 : 0≤(conditioned J A).prob B :=
    (conditioned J A).mean_nonneg (fun _ _=>by split <;> norm_num)
  exact ⟨keep,cap,by linarith only [kept,mul_le_mul_of_nonneg_right keep n0]⟩

end NativeLateMainOwnRare
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnRare.prospective
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnRare.original
