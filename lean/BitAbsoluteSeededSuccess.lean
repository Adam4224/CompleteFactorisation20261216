module

public import Batteries.Tactic.OpenPrivate
public import BitAbsoluteProbeSupply
public import BitJoinedAttempt
import all BitJoinedAttempt
import all BitSeededSuccess

@[expose] public section

/-! Astra 6.2. The weaker absolute source supplies the same stopped rate,
finite-word public attempt, and initialized joined reference. -/
noncomputable section
namespace BitAbsoluteSeededSuccess

open Filter Finset Real FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open LateOpenedFieldColumns (Seed)
open LateOpenedProbePayoff (Data netFloor)
open MainPrivateGenusLimit (Rough squareMapCard)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open NativeMixedLedger (FieldSlot)
open FairStoppedSuffix.Reader (uniform)
open KalaiOuterAcceptance (scale)
open BoundedClassVector (precisionBits)
open private enoughScale readyEventually from BitSeededSuccess
open private quarter_debit from BitJoinedAttempt
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxRecDepth 32500
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 200000

theorem setupContribution {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : ProbeTowerAbsolutePool.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃widths,netFloor (u*v)*(7/8)≤LateOriginalFactorRate.mass S T large jp env pool widths := by
  filter_upwards [LateOriginalSetupFloor.actual late rh grh,
    LateOpenedEpochRate.actual late rh grh lpp cp models,
    BitAbsoluteProbeSupply.onPhysicalFields late probePos source,
    PhysicalPrintedProbeWidths.widths] with N core epoch probes widths
  intro odd rough u v hu hv nz eq
  subst N
  intro cop n m dn dm S T large jp env pool
  let N := u*v
  have pos : 0<N := KalaiCompositeRow.positive
  let geo := @widths N.size
  refine ⟨geo,?_⟩
  have s0 : 0≤netFloor N := by
    unfold netFloor LateOpenedProbeMask.netFloor
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have bound := core pos odd rough n m dn dm S T large jp env pool
    (LateOriginalFactorRate.pay S T large jp env pool geo) (netFloor N) s0
    (LateOriginalFactorRate.nonnegative S T large jp env pool geo) (by
      intro z main aux use
      unfold LateOriginalFactorRate.pay
      rw [dif_pos main.1]
      let D := LateOriginalFactorRate.opened S T large jp env pool geo z aux main.1
      apply LateOpenedProbePayoff.usableFloor D use (probes n m dn dm D)
      intro forms ret out good cover
      exact epoch odd rough u v rfl cop n m dn dm (D.toTuple forms ret out good) cover main.2)
  exact bound

theorem packet {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : ProbeTowerAbsolutePool.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃widths,(13671/65536:ℝ)/(squareMapCard (u*v):ℝ)≤
      LateStoppedFactorRate.probability S T large jp env pool widths (fun p=>decide p.Prime) := by
  filter_upwards [setupContribution late rh grh lpp cp models probePos source,
    LateSharpPacketRate.live late rh] with N factor survive
  intro odd rough u v hu hv nz eq
  subst N
  intro cop n m dn dm S T large jp env pool
  obtain ⟨w,native⟩ := factor odd rough u v rfl cop n m dn dm S T large jp env pool
  refine ⟨w,?_⟩
  let N := u*v
  have kp : 0<(squareMapCard N:ℝ) := Nat.cast_pos.mpr
    (MainPrivateGenusLimit.squareMapCard_positive (KalaiCompositeRow.positive (u:=u) (v:=v)))
  have fn : 0≤netFloor N := by
    unfold netFloor LateOpenedProbeMask.netFloor
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) kp.le)
  have nonneg : 0≤netFloor N*(7/8) := mul_nonneg fn (by norm_num)
  have enough : (13671/65536:ℝ)/(squareMapCard N:ℝ)=(31/32)*(netFloor N*(7/8)) := by
    unfold netFloor LateOpenedProbeMask.netFloor
    field_simp [kp.ne'] <;> ring
  exact (enough.le.trans (mul_le_mul survive native nonneg ((by norm_num : (0:ℝ)≤31/32).trans survive))).trans
    (LateStoppedFactorRate.attached S T large jp env pool w (fun p=>decide p.Prime) (fun _=>decide_eq_true_iff))

theorem «public» {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : ProbeTowerAbsolutePool.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → Rough N → ¬N.Prime →
    (¬∃ b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    ∀C d : ℕ,∃B : ℕ,∀L : ℕ,B≤L → (41013/524288:ℝ)/(squareMapCard N:ℝ)≤
      uniform L (fun bits=>BitSeededSuccess.scoreRun (BitPublicAttempt.run k N rh grh C d bits)) := by
  have late' : 12≤k := by omega
  filter_upwards [LateInputSeeds.live late rh,readyEventually late,packet late rh grh lpp cp models probePos source,
    BoundedClassDraw.original rh grh,LiteralAuxiliaryReachGuard.height late',
    LateMainSourceFloorRecursion.sourceFit late,eventually_ge_atTop (7:ℕ)] with N split publicReady paid draw arg src room
  intro gt cop odd rough composite power C d
  obtain ⟨⟨u,v,prod,hu,hv,nz,cc,_,_,_,_,_,_,_,_,large,env,pool⟩⟩ := split gt cop odd composite power
  subst N
  letI := hu
  letI := hv
  letI := nz
  let ready := publicReady odd large
  obtain ⟨widths,stopped⟩ := paid odd rough u v rfl cc _ _
    (BitPublicAttempt.mainDegree_exact _) (BitPublicAttempt.auxiliaryDegree_exact _ _)
    ready.mainSeed ready.auxiliarySeed large ready.positiveBits env pool
  have testEq : NativeLiteralPrimeTest.test = fun p=>decide p.Prime := by
    funext p
    exact Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh p).trans decide_eq_true_iff.symm)
  rw [←testEq] at stopped
  let K := scale (u*v)
  let R := LatePrivateCutoffs.raw k (u*v)+1
  obtain ⟨q,classFit,atoms⟩ := draw odd (enoughScale room) (precisionBits K R) R
    (BoundedClassVector.precisionBits_ok K R).1 (by dsimp only [R]; omega)
    (BoundedClassVector.precisionBits_ok K R).2
  have fit (D : Data k (u*v) (BitPublicAttempt.mainIndex (u*v)) (BitPublicAttempt.auxiliaryIndex k (u*v))) :
      LateInternalFloorMachine.Fit k (u*v) D.z.val.1.1 D.z.val.1.2 := by
    have mem := Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
    exact (src _ mem.1 _ mem.2).1
  have hasFields : 0<(((fieldPrimes (M (u*v))) ×ˢ (offsets (M (u*v)))).card : ℝ) := by
    simpa only [Finset.card_product,Nat.cast_mul,envSize] using env
  obtain ⟨p,pmem⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hasFields)
  have support := Finset.mem_product.mp pmem
  letI : Nonempty (KalaiClassLaw.Reduced (u*v)) := KalaiClassLaw.nonempty_reduced (by omega)
  obtain ⟨B,law⟩ := BitSeededSuccess.lower NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
    ready.mainSeed ready.auxiliarySeed large ready.positiveBits env pool widths rh grh C d q classFit atoms arg odd cc
    fit (src _ support.1 _ support.2).2
  refine ⟨B,fun L hb=>?_⟩
  have scaled := mul_le_mul_of_nonneg_left stopped (by norm_num : (0:ℝ)≤3/8)
  have coeff : (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)=
      (3/8:ℝ)*((13671/65536:ℝ)/(squareMapCard (u*v):ℝ)) := by rw [←mul_div_assoc]; norm_num
  have comparison := coeff.le.trans (scaled.trans (law L hb))
  apply comparison.trans_eq
  exact congrArg (uniform L) (funext (fun bits=>congrArg BitSeededSuccess.scoreRun
    (BitPublicAttempt.run_eq_seeded ready env pool rh grh C d bits).symm))

/-- One initialized joined reference with the absolute endpoint source.
The finite padding threshold is the same type of threshold as in the signed
version and has no prescribed watchdog bound. -/
theorem reference {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fibres : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : ProbeTowerAbsolutePool.Sources cProbe) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false →
    ∃B : ℕ,∀L : ℕ,B≤L →
      (if BitInput.admissible N then (41013/524288:ℝ)/(squareMapCard N:ℝ) else 3/4) ≤
        uniform L (fun w=>BitSeededSuccess.scoreRun (BitJoinedAttempt.run k N rh grh C d w)) := by
  classical
  filter_upwards [«public» late rh grh fibres cp models probePos source,
    BitEpochCostPreliminary.native_miss_of_dispatcher rh grh
      (ProbeTowerCoarseRecognition.sharpDispatcher rh (CantorPointCountFibres.publishedFibres fibres)),
    eventually_gt_atTop (1:ℕ)] with N rough prelim nontrivial
  intro composite
  have pos : 0<N := by omega
  by_cases good : BitInput.admissible N
  · simp only [if_pos good]
    have np : ¬N.Prime := fun hp=>by
      have yes := (NativeLiteralPrimeTest.correct rh grh N).mpr hp
      simp [composite] at yes
    have kp : (1:ℝ)≤(squareMapCard N:ℝ) := by
      exact_mod_cast MainPrivateGenusLimit.squareMapCard_positive pos
    apply BitJoinedAttempt.preserves_rough rh grh pos ((div_le_iff₀ (by linarith only [kp])).mpr (by linarith only [kp]))
    exact rough nontrivial good.1 good.2.1 good.2.2.1 np good.2.2.2 C d
  · simp only [if_neg good]
    refine ⟨PrintedSmallFactorPreliminary.wordBits N,fun L room=>?_⟩
    have loss := (prelim pos composite good).trans (quarter_debit N.size (Nat.size_pos.mpr pos))
    exact (show (3/4:ℝ)≤1-_ by linarith only [loss]).trans (BitJoinedAttempt.preserves_preliminary rh grh pos L room)

end BitAbsoluteSeededSuccess
set_option linter.hashCommand false in
#print axioms BitAbsoluteSeededSuccess.setupContribution
set_option linter.hashCommand false in
#print axioms BitAbsoluteSeededSuccess.packet
set_option linter.hashCommand false in
#print axioms BitAbsoluteSeededSuccess.«public»
set_option linter.hashCommand false in
#print axioms BitAbsoluteSeededSuccess.reference
