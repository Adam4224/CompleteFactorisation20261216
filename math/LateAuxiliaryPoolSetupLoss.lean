module

public import LateAuxiliaryPoolSupply
public import OriginalPhysicalSetupPool
import all MainPrivateEntropyCost
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. The setup before probes may abort on a soft failure.
Its earlier verified gcd branches are absorbing successes. -/
noncomputable section
namespace LateAuxiliaryPoolSetupLoss
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open LateAuxiliarySchedule LateAuxiliaryDensity
open LateAuxiliaryPrimeMoments (Setup)
open LateAuxiliaryPhysicalLaw (raw mark setup)
open OriginalAuxiliaryPool (FieldDraw one pool pool_mono)
open FiniteExpectation OriginalFieldLaw
open AuxiliaryCleanTape (tapeMean)
open MainInternalChildLoop (Outcome)
open PrivateVirtualUniform (indicator)
open OriginalPhysicalSetupPool (auxRun physical)
open MainPrivateGenusLimit (Rough)
open scoped Classical Topology
open private auxFailed poolAny from OriginalPhysicalSetupPool
open private normalizedSize from MainPrivateEntropyCost
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem factorPrice : ∀ᶠ N : ℕ in atTop,
    (N.size:ℝ)*(16*exp (-H N))≤exp (-H N/2) := by
  have e := normalizedSize.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  filter_upwards [e,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 64,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N q h s
  have hp : 0<H N := by linarith only [h]
  have zp : (0:ℝ)<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le s)
  have qlog : log (N.size:ℝ)≤H N/4 := by linarith only [(div_lt_iff₀ hp).mp q]
  have constant : log (16:ℝ)≤H N/4 := by
    have lt := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    linarith only [lt,h]
  have paid : log (N.size:ℝ)+log 16-H N≤ -H N/2 := by linarith only [qlog,constant]
  have price := exp_le_exp.mpr paid
  rw [sub_eq_add_neg,exp_add,exp_add,exp_log zp,exp_log (by norm_num : (0:ℝ)<16)] at price
  simpa only [mul_assoc] using price

private theorem oneSlot (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(B₂ : Polynomial (ZMod 2)),∀(base : BaseFamily N n (fieldHeight j N) B₂)
      (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    one (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2)
      (fun z=>indicator ((physical (N:=N) base.form z).failedFlag=true))≤16*exp (-H N) := by
  filter_upwards [LateAuxiliaryPhysicalPrimeMoments.setupRate rh late 1 zero_lt_one] with N accept
  intro nz n deg pos odd rough B₂ base large env
  let f:=base.form
  let M:=fieldHeight j N
  let u:=AuxiliaryActualRootLaw.sampler N large
  let A:=fun Q r xs=>PhysicalAcceptedMoments.accept (N:=N) Q r (f Q r) xs
  have req : requests j (first j) N 1 1 := by
    exact ⟨by unfold parentAt AuxiliaryPrintedScales.alphabet; exact Nat.pow_pos (by decide),
      by rw [←LateAuxiliaryWindow.alphabetEq]; exact Nat.pow_pos (by decide)⟩
  let S : Setup j N:=⟨pos,odd,rough,n,deg,B₂,base,first j,firstInTable j,1,Or.inl rfl,1,zero_lt_one,req,env⟩
  let T:=S.data
  let X:=fun z : PhysicalRootedLaw.Tape×ZMod T.q=>setup T z.1
  let m:=PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
  have mEq : m=1 := Eq.trans (LateAuxiliaryPhysicalLaw.unmarkedCount T rfl (fun _=>1)) ((raw T).mean_const 1)
  have mp : 0<m := mEq.symm ▸ zero_lt_one
  let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
  have rate : 1-J.prob X≤16*exp (-H N) := by
    simpa only [one_mul] using (accept S).2.2 mp |>.2
  have decomp : J.prob X=tapeMean u M (n+2) (fun Q r xs=>if A Q r xs then 1 else 0) := by
    have eq : J.prob X=PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if X z then 1 else 0)/m :=
      PhysicalRootedLaw.mean (raw T) (mark T) mp _
    rw [eq,mEq,div_one]
    exact LateAuxiliaryPhysicalCountFit.ownNumerator T rfl (fun Q r xs=>if A Q r xs then 1 else 0)
  have left : tapeMean u M (n+2) (fun Q r xs=>if A Q r xs then (0:ℝ) else 1)≤16*exp (-H N) := by
    have eq (Q r : ℕ) (xs : List (Option ℤ)) :
        (if A Q r xs then (0:ℝ) else 1)+(if A Q r xs then (1:ℝ) else 0)=1 := by split <;> simp
    have t := AuxiliaryCleanTape.add u M (n+2) (fun Q r xs=>if A Q r xs then 0 else 1)
      (fun Q r xs=>if A Q r xs then 1 else 0)
    simp_rw [eq] at t
    rw [AuxiliaryCleanTape.constantOnField,FifthOwnRationalPopulation.meanConst M env,←decomp] at t
    linarith only [rate,t]
  apply le_trans (AuxiliaryCleanTape.mono u M (n+2) (fun Q _ r _ xs _=>?_)) left
  by_cases save : A Q r xs
  · have stop : (physical (N:=N) base.form (Q,r,xs)).failedFlag≠true := by
      change PhysicalFieldSetup.run (N:=N) Q r (base.form Q r) xs=
        .row (MainParentChildIncidences.tapeForm Q r (base.form Q r) xs) at save
      simp only [physical,save,Outcome.failedFlag]
      decide
    simp only [save,indicator,if_true,if_neg stop,le_refl]
  · simp only [if_neg save,indicator]
    split <;> norm_num

theorem original (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(B₂ : Polynomial (ZMod 2)),∀(base : BaseFamily N n (fieldHeight j N) B₂)
      (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2) N.size
      (fun xs=>indicator ((auxRun (physical (N:=N) base.form) xs).failedFlag=true))≤exp (-H N/2) := by
  filter_upwards [oneSlot rh late,factorPrice] with N onePrice price
  intro nz n deg pos odd rough B₂ base large env
  let step:=physical (N:=N) base.form
  let u:=AuxiliaryActualRootLaw.sampler N large
  refine (pool_mono u (fieldHeight j N) (n+2) N.size
    (g:=fun xs=>indicator (∃z∈xs,(step z).failedFlag=true)) ?_).trans ?_
  · intro xs
    change indicator ((auxRun step xs).failedFlag=true) ≤ _
    by_cases bad : (auxRun step xs).failedFlag=true
    · simp only [indicator,bad,if_true,if_pos (auxFailed step xs bad),le_refl]
    · rw [indicator,if_neg bad]
      exact PrivateVirtualUniform.indicator_nonneg _
  exact (poolAny u (fieldHeight j N) (n+2) env (fun z=>(step z).failedFlag=true) (16*exp (-H N))
    (by positivity) (onePrice n deg pos odd rough B₂ base large env) N.size).trans price

end LateAuxiliaryPoolSetupLoss
set_option linter.hashCommand false in
#print axioms LateAuxiliaryPoolSetupLoss.original
