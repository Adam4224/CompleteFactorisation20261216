module

public import BitSeededFactor
public import BitSourcedSuffix
public import BitEpochSuccessContinuation
public import LateTimedPacketMargin
public import RoughDeterministicSeeds
public import NativeLiteralPrimeTest
public import LiteralAuxiliaryReachGuard
public import BitPublicAttempt

@[expose] public section

/-! Astra 6.2. Compare the actual factor-valued run on a single fair word
with the older stopped probability. Early verified setup factors are
preserved, and probe separation is used only in the inequality. -/
noncomputable section
namespace BitSeededSuccess
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open AdaptiveClassDraw (score)
open BitEpochSuccessContinuation (classDraw model observe)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open KalaiClassLaw (Reduced)
open KalaiOuterAcceptance (scale)
open BoundedClassVector (precisionBits)
open ClassSamplerPrecision (eps)
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 8500

def scoreRun {N : ℕ} (result : BitSeededFactor.Phase N) : ℝ :=
  match BitSeededFactor.success result with
  | none => 0
  | some (hit,_) => score hit

section Transfer
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] [Nonempty (Reduced (u*v))]
variable (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
variable (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
variable (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v)))
variable (pool : 0<envSize (fieldHeight k (u*v)))
variable (widths : ∀i : NativeMixedLedger.FieldSlot (u*v).size,
    NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v))

theorem lower (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)
    (q : Reader (Option (Reduced (u*v)))) (classFit : fits q (classDraw rh grh k (u*v)))
    (atoms : ∀x : Reduced (u*v),
      (1-((19:ℝ)+4*scale (u*v))*eps (precisionBits (scale (u*v)) (LatePrivateCutoffs.raw k (u*v)+1)))/
        (Fintype.card (Reduced (u*v)):ℝ)≤q.mean (FairCursorProduct.hit x))
    (arg : 16≤fieldHeight k (u*v)) (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (fit : ∀D : LateOpenedProbePayoff.Data k (u*v) n m,
      LateInternalFloorMachine.Fit k (u*v) D.z.val.1.1 D.z.val.1.2)
    (boxes : ∀j : Fin 5,16≤M (u*v)*NativeLateMainSchedule.sourceWidth k (u*v) j) :
    ∃B : ℕ, ∀L : ℕ, B≤L →
      (3/8:ℝ)*LateStoppedFactorRate.probability S T large jp env pool widths test ≤
        uniform L (fun bits=>scoreRun (BitSeededFactor.run test correct S T large jp env pool widths rh grh C d bits)) := by
  let following (D : LateOpenedProbePayoff.Data k (u*v) n m) (out : D.Probes) :=
    model D out rh grh C d q
  let after (D : LateOpenedProbePayoff.Data k (u*v) n m) (out : D.Probes) :=
    observe D out rh grh C d
  let r := RoughSourcedSetupProbability.reader test correct S T large jp env pool widths following
  have price : (3/8:ℝ)*LateStoppedFactorRate.probability S T large jp env pool widths test ≤ r.mean score :=
    RoughSourcedSetupProbability.lower test correct S T large jp env pool widths following (3/8)
      (by norm_num) (fun D forms ret out sep=>
        BitEpochSuccessContinuation.good_lower D out rh grh C d q atoms forms ret sep arg odd cop (fit D) boxes)
  obtain ⟨B,same⟩ := BitSourcedSuffix.padded test correct S T large jp env pool widths following after
    (fun D out=>BitEpochSuccessContinuation.sameTape D out rh grh C d q classFit)
  refine ⟨max B r.depth,fun L enough=>price.trans_eq ?_⟩
  have fair := uniform_suffix r L 0 ((le_max_right _ _).trans enough) (fun a _=>score a)
  simp only [Nat.add_zero,uniform] at fair
  have agrees (bits : List Bool) (length : bits.length=L) :
      r.read bits = BitSeededFactor.success (BitSeededFactor.run test correct S T large jp env pool widths rh grh C d bits) := by
    exact (same bits (length ▸ ((le_max_left _ _).trans enough))).trans
      (BitSeededFactor.projected test correct S T large jp env pool widths rh grh C d bits).symm
  apply fair.symm.trans
  apply le_antisymm <;> apply uniform_mono <;> intro bits length <;> rw [agrees bits length,scoreRun]
  all_goals
    generalize BitSeededFactor.success
      (BitSeededFactor.run test correct S T large jp env pool widths rh grh C d bits) = result
    rcases result with _|⟨hit,tail⟩ <;> exact le_rfl

end Transfer

open Filter FifthIncoming FifthWindowCase
open LateAuxiliarySchedule (fieldDegree)
open MainPrivateGenusLimit (Rough squareMapCard)
open scoped Topology

private theorem enoughScale {N : ℕ} (large : 7≤N) : 3≤scale N := by
  have cap : 5≤KalaiClassLaw.cap N := Nat.le_sqrt.mpr (by omega)
  by_contra! small
  have upper : 2^scale N≤(2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
  have bad := cap.trans ((KalaiOuterAcceptance.scale_covers N).trans upper)
  omega

private theorem rate {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c)
    (models : FastEllipticTargetOnly.TargetTriples c) (probePos : 0<cProbe)
    (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃ widths : ∀j : NativeMixedLedger.FieldSlot (u*v).size,
        NativeMixedPrepared.Family.width (N:=u*v) j≤LateUniformProbeFamily.width (u*v),
      ∀C d : ℕ,∃B : ℕ,∀L : ℕ,B≤L → (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)≤
        uniform L (fun bits=>scoreRun
          (BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
            S T large jp env pool widths rh grh C d bits)) := by
  have late' : 12≤k := by omega
  filter_upwards [LateTimedPacketMargin.packet late rh grh lpp cp models probePos source,
    BoundedClassDraw.original rh grh,LiteralAuxiliaryReachGuard.height late',
    LateMainSourceFloorRecursion.sourceFit late,eventually_ge_atTop (7:ℕ)] with N packet draw arg src room
  intro odd rough u v _hu _hv _nz eq
  subst N
  intro cop n m dn dm S T large jp env pool
  obtain ⟨widths,stopped⟩ := packet odd rough u v rfl cop n m dn dm S T large jp env pool
  have testEq : NativeLiteralPrimeTest.test = fun p=>decide p.Prime := by
    funext p
    exact Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh p).trans decide_eq_true_iff.symm)
  rw [←testEq] at stopped
  let K:=scale (u*v)
  let R:=LatePrivateCutoffs.raw k (u*v)+1
  obtain ⟨q,classFit,atoms⟩ := draw odd (enoughScale room) (precisionBits K R) R
    (BoundedClassVector.precisionBits_ok K R).1 (by dsimp only [R]; omega)
    (BoundedClassVector.precisionBits_ok K R).2
  have fit (D : LateOpenedProbePayoff.Data k (u*v) n m) :
      LateInternalFloorMachine.Fit k (u*v) D.z.val.1.1 D.z.val.1.2 := by
    have mem := Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
    exact (src _ mem.1 _ mem.2).1
  have hasFields : 0<(((fieldPrimes (M (u*v))) ×ˢ (offsets (M (u*v)))).card : ℝ) := by
    simpa only [Finset.card_product,Nat.cast_mul,envSize] using env
  obtain ⟨p,pmem⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hasFields)
  have support := Finset.mem_product.mp pmem
  letI : Nonempty (Reduced (u*v)) := KalaiClassLaw.nonempty_reduced (by omega)
  refine ⟨widths,fun C d=>?_⟩
  obtain ⟨B,law⟩ := lower NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
    S T large jp env pool widths rh grh C d q classFit atoms arg odd cop fit (src _ support.1 _ support.2).2
  refine ⟨B,fun L hb=>?_⟩
  have scaled := mul_le_mul_of_nonneg_left stopped (by norm_num : (0:ℝ)≤3/8)
  have coeff : (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)=
      (3/8:ℝ)*((13671/65536:ℝ)/(squareMapCard (u*v):ℝ)) := by rw [←mul_div_assoc]; norm_num
  exact coeff.le.trans (scaled.trans (law L hb))

private theorem readyEventually {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,Odd N → 64≤N.size → BitPublicAttempt.Ready k N := by
  have late' : 12≤k := by omega
  have auxTop := AuxiliaryFieldGeometry.heightTop (LateAuxiliarySchedule.du k)
    (LateAuxiliaryDensity.scalePos late' (LateAuxiliarySchedule.first k)).2.1
  filter_upwards [FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 4,
    auxTop.eventually_ge_atTop 4,PhysicalPrintedProbeWidths.widths] with N mainHeight auxHeight ws
  intro odd large
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  exact ⟨Nat.odd_iff.mp odd,large,mainHeight,auxHeight,
    ws (none : NativeMixedLedger.FieldSlot N.size),ws (some ⟨0,jp⟩ : NativeMixedLedger.FieldSlot N.size)⟩

/-- The padding threshold is a finite-word probability statement. A separate
work bound is needed to place it within a prescribed watchdog. -/
theorem canonical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c)
    (models : FastEllipticTargetOnly.TargetTriples c) (probePos : 0<cProbe)
    (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → Rough N → ¬N.Prime →
    (¬∃ b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    ∃ i : LateInputSeeds.Instance k N,
      PhysicalBinarySeedFast.searchFast (i.n+2)=some i.main.binary ∧
      PhysicalBinarySeedFast.searchFast (i.m+2)=some i.aux.binary ∧
      (∀ Q r,i.main.base.form Q r=RoughDeterministicSeeds.form N i.n Q r i.main.binary) ∧
      (∀ Q r,i.aux.base.form Q r=RoughDeterministicSeeds.form N i.m Q r i.aux.binary) ∧
      ∃ widths : ∀j : NativeMixedLedger.FieldSlot (i.u*i.v).size,
          NativeMixedPrepared.Family.width (N:=i.u*i.v) j≤LateUniformProbeFamily.width (i.u*i.v),
        ∀C d : ℕ,∃B : ℕ,∀L : ℕ,B≤L →
          (41013/524288:ℝ)/(squareMapCard N:ℝ)≤uniform L (fun bits=>scoreRun
            (letI := i.nz
             BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
               i.main i.aux i.large (by have h:=i.large; omega) i.env i.pool widths rh grh C d bits)) := by
  filter_upwards [LateInputSeeds.live late rh,readyEventually late,rate late rh grh lpp cp models probePos source]
    with N split publicReady paid
  intro gt cop odd rough composite power
  obtain ⟨⟨u,v,prod,hu,hv,nz,cc,_,_,_,_,_,_,_,_,large,env,pool⟩⟩ := split gt cop odd composite power
  subst N
  letI := hu
  letI := hv
  letI := nz
  let ready := publicReady odd large
  let i : LateInputSeeds.Instance k (u*v) :=
    ⟨u,v,rfl,hu,hv,nz,cc,BitPublicAttempt.mainIndex (u*v),BitPublicAttempt.auxiliaryIndex k (u*v),
      BitPublicAttempt.mainDegree_exact _,BitPublicAttempt.auxiliaryDegree_exact _ _,
      ready.mainSeed,ready.auxiliarySeed,
      by rw [BitPublicAttempt.Ready.mainSeed_eq]; exact (BitSeedSelection.found _).1,
      by rw [BitPublicAttempt.Ready.auxiliarySeed_eq]; exact (BitSeedSelection.found _).1,
      large,env,pool⟩
  have hS : PhysicalBinarySeedFast.searchFast (i.n+2)=some i.main.binary := by
    change PhysicalBinarySeedFast.searchFast (BitPublicAttempt.mainIndex (u*v)+2)=some ready.mainSeed.binary
    rw [BitPublicAttempt.Ready.mainSeed_eq]; exact BitSeedSelection.searchFast_seed _ _ _ _ _
  have hT : PhysicalBinarySeedFast.searchFast (i.m+2)=some i.aux.binary := by
    change PhysicalBinarySeedFast.searchFast (BitPublicAttempt.auxiliaryIndex k (u*v)+2)=some ready.auxiliarySeed.binary
    rw [BitPublicAttempt.Ready.auxiliarySeed_eq]; exact BitSeedSelection.searchFast_seed _ _ _ _ _
  have hMain (Q r : ℕ) : i.main.base.form Q r=RoughDeterministicSeeds.form (u*v) i.n Q r i.main.binary := by
    change ready.mainSeed.base.form Q r=RoughDeterministicSeeds.form (u*v) (BitPublicAttempt.mainIndex (u*v)) Q r ready.mainSeed.binary
    rw [BitPublicAttempt.Ready.mainSeed_eq]; rfl
  have hAux (Q r : ℕ) : i.aux.base.form Q r=RoughDeterministicSeeds.form (u*v) i.m Q r i.aux.binary := by
    change ready.auxiliarySeed.base.form Q r=
      RoughDeterministicSeeds.form (u*v) (BitPublicAttempt.auxiliaryIndex k (u*v)) Q r ready.auxiliarySeed.binary
    rw [BitPublicAttempt.Ready.auxiliarySeed_eq]; rfl
  obtain ⟨widths,bound⟩ := paid odd rough u v rfl cc _ _ i.dn i.dm i.main i.aux large ready.positiveBits env pool
  refine ⟨i,hS,hT,hMain,hAux,widths,fun C d=>?_⟩
  exact bound C d

/-- Success for the single public seeded cursor. The input word is padded
to the finite probability threshold, whose bit-work is priced separately. -/
theorem «public» {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c)
    (models : FastEllipticTargetOnly.TargetTriples c) (probePos : 0<cProbe)
    (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → Rough N → ¬N.Prime →
    (¬∃ b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    ∀C d : ℕ,∃B : ℕ,∀L : ℕ,B≤L → (41013/524288:ℝ)/(squareMapCard N:ℝ)≤
      uniform L (fun bits=>scoreRun (BitPublicAttempt.run k N rh grh C d bits)) := by
  filter_upwards [LateInputSeeds.live late rh,readyEventually late,rate late rh grh lpp cp models probePos source]
    with N split publicReady paid
  intro gt cop odd rough composite power C d
  obtain ⟨⟨u,v,prod,hu,hv,nz,cc,_,_,_,_,_,_,_,_,large,env,pool⟩⟩ := split gt cop odd composite power
  subst N
  letI := hu
  letI := hv
  letI := nz
  let ready := publicReady odd large
  obtain ⟨w,bound⟩ := paid odd rough u v rfl cc _ _
    (BitPublicAttempt.mainDegree_exact _) (BitPublicAttempt.auxiliaryDegree_exact _ _)
    ready.mainSeed ready.auxiliarySeed large ready.positiveBits env pool
  obtain ⟨B,law⟩ := bound C d
  refine ⟨B,fun L h=> (law L h).trans_eq ?_⟩
  exact congrArg (uniform L) (funext (fun bits=>congrArg scoreRun
    (BitPublicAttempt.run_eq_seeded ready env pool rh grh C d bits).symm))

end BitSeededSuccess
set_option linter.hashCommand false in
#print axioms BitSeededSuccess.lower
set_option linter.hashCommand false in
#print axioms BitSeededSuccess.canonical
set_option linter.hashCommand false in
#print axioms BitSeededSuccess.«public»
