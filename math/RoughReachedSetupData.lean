module

public import RoughInitializedSetupPacket
public import LateOpenedProbeInputs
public import LiteralPhysicalFieldData
public import NativeProbePrintedBudget
public import PrintedDovetailRound
import all PhysicalRationalBits

@[expose] public section

/-! A returned main packet and an ordered array of returned auxiliary
packets determine the same proposals and metadata used by the original
typed setup law. The types carry support proofs without using their
proof values to build any numeric fields. -/
noncomputable section
namespace RoughReachedSetupData
open FifthIncoming Finset NativeInitializedField NativeMixedLedger
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open LateOpenedFieldColumns (Seed)
open RoughInitializedSetupPacket (Accepted)
open OriginalPhysicalSetupPool (physical auxRun)
open MainInternalChildLoop (Outcome)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FiniteExpectation OriginalFieldLaw PhysicalRationalBits
open private first_hit from PhysicalRationalBits
open PhysicalFieldSetup (stopFailure)
open scoped Classical Polynomial
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 5500

def tape {n : ℕ} (a : Accepted n) : NativeLateMainJointLaw.Tape :=
  ⟨(a.Q,a.r),a.coefficients⟩

def raw {n : ℕ} (a : Accepted n) : OriginalAuxiliaryPool.FieldDraw :=
  (a.Q,a.r,a.coefficients)

private theorem read_zero {A : Type*} (r : Reader A) (pay : A→ℝ) (nonneg : ∀x,0≤pay x)
    (zero : r.mean pay=0) {a : A} {bits tail : List Bool} (seen : r.read bits=some (a,tail)) :
    pay a=0 := by
  have h (t : Reader A) : 0≤t.mean pay := by
    rw [←mean_const t 0]
    exact PrintedDovetailRound.mean_mono t nonneg
  induction r generalizing bits with
  | done x =>
    have eq : x=a := congrArg Prod.fst (Option.some.inj seen)
    exact eq ▸ zero
  | draw left right il ir =>
    have both : (left.mean pay+right.mean pay)/2=0 := zero
    have l : left.mean pay=0 := by linarith only [both,h left,h right]
    have r : right.mean pay=0 := by linarith only [both,h left,h right]
    cases bits with
    | nil => cases seen
    | cons bit bits =>
      cases bit
      · exact il l seen
      · exact ir r seen

private theorem offset_supported (M o : ℕ) (t : MainInternalChildLoop.Tape (OffsetBits M) o)
    {r : ℕ} (seen : offset M o t=some r) : r∈offsets M := by
  obtain ⟨a,found⟩ := first_hit (offsetWord M) o t r seen
  exact PhysicalRationalAffine.affine_sound (M/2) (3*M/4) _ found

theorem evaluated_supported {N M p o : ℕ} [NeZero N] (test : ℕ→Bool)
    (correct : ∀q,test q=true ↔ q.Prime) (t : DrawBits M p o) {q r : ℕ}
    (seen : RoughRationalPacketPrefix.evaluated (N:=N) test t=.row (q,r)) :
    q∈fieldPrimes M ∧ r∈offsets M := by
  unfold RoughRationalPacketPrefix.evaluated at seen
  cases found : prime test M p t.1 with
  | none => simp [found] at seen
  | some Q =>
    cases guard : GuardedPublicDependency.guardUnit (Q:ZMod N) with
    | error e =>
      cases e <;> simp [found,guard,stopFailure] at seen
    | ok _ =>
      cases place : offset M o t.2 with
      | none => simp [found,guard,place] at seen
      | some R =>
        have eq : (Q,R)=(q,r) := by simpa only [found,guard,place,Outcome.row.injEq] using seen
        have qp : Q∈fieldPrimes M := prime_support test correct M p t.1 Q found
        have rp : R∈offsets M := offset_supported M o t.2 place
        have qeq : Q=q := congrArg Prod.fst eq
        have req : R=r := congrArg Prod.snd eq
        exact ⟨qeq ▸ qp,req ▸ rp⟩

abbrev packetLaw (n M b σ : ℕ) (env : 0<envSize M) (positive : 0<σ) (bp : 0<b) :=
  joint (PhysicalUnmarkedLaw.rational M env)
    (fun _=>OriginalFiniteCoefficientLaw.vectors σ b positive bp (n+2))

theorem actual_supported {N n M b σ : ℕ} [NeZero N] (test : ℕ→Bool)
    (correct : ∀q,test q=true ↔ q.Prime) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
    (env : 0<envSize M) (positive : 0<σ) (bp : 0<b) {bits tail : List Bool} {a : Accepted n}
    (ret : RoughInitializedSetupPacket.run (N:=N) (M:=M) (b:=b) (σ:=σ) test base bits=
      some (.row a,tail)) : tape a∈(packetLaw n M b σ env positive bp).support := by
  let U := OriginalFiniteCoefficientLaw.vectors σ b positive bp (n+2)
  let pay : Outcome N (Accepted n)→ℝ := fun out=>match out with
    | .row a => if tape a∈(packetLaw n M b σ env positive bp).support then 0 else 1
    | _ => 0
  have nn (out : Outcome N (Accepted n)) : 0≤pay out := by
    cases out with
    | failed => exact le_rfl
    | factor _ _ => exact le_rfl
    | row _ => simp only [pay]; split <;> norm_num
  let r := RoughInitializedSetupPacket.reader (N:=N) (M:=M) (b:=b) (σ:=σ) test base
  have zero : r.mean pay=0 := by
    rw [show r.mean pay=_ from RoughInitializedSetupPacket.mean_eq test base positive pay]
    have each (t : DrawBits M (b^3) (b^2)) : DyadicCoefficientDraw.tape σ b (n+2)
        (fun xs=>pay (RoughInitializedSetupPacket.finish base
          (RoughRationalPacketPrefix.evaluated test t) xs))=0 := by
      rw [←OriginalFiniteCoefficientLaw.original σ b positive bp]
      change U.mean _=0
      rw [←U.mean_const 0]
      apply U.congr
      intro xs live
      cases h : RoughRationalPacketPrefix.evaluated (N:=N) test t with
      | failed => rfl
      | factor _ _ => rfl
      | row qAndR =>
        obtain ⟨q,r⟩ := qAndR
        have qr := evaluated_supported test correct t h
        have inside : (⟨(q,r),xs⟩ : NativeLateMainJointLaw.Tape)∈
            (packetLaw n M b σ env positive bp).support :=
          mem_sigma.mpr ⟨mem_product.mpr qr,live⟩
        unfold RoughInitializedSetupPacket.finish
        dsimp only
        cases executed : PhysicalFieldSetup.run (N:=N) q r (base q r) xs with
        | failed => simp only [executed,pay]
        | factor _ _ => simp only [executed,pay]
        | row _ =>
          simp only [executed,pay,tape]
          exact if_pos inside
    simp_rw [each]
    simp only [OriginalRationalFieldExecution.uniform,sum_const_zero,zero_div]
  have seen : r.read bits=some (.row a,tail) := (RoughInitializedSetupPacket.read_eq test base bits).trans ret
  have ok := read_zero r pay nn zero seen
  by_contra outside
  simp only [pay,if_neg outside,one_ne_zero] at ok

theorem actual_checked {N n M b σ : ℕ} [NeZero N] (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) {bits tail : List Bool} {a : Accepted n}
    (ret : RoughInitializedSetupPacket.run (N:=N) (M:=M) (b:=b) (σ:=σ) test base bits=
      some (.row a,tail)) :
    PhysicalFieldSetup.run (N:=N) a.Q a.r (base a.Q a.r) a.coefficients=.row a.field := by
  unfold RoughInitializedSetupPacket.run at ret
  cases h : RoughRationalPacketPrefix.run N M (b^3) (b^2) test bits with
  | none => simp [h] at ret
  | some head =>
    obtain ⟨result,rest⟩ := head
    cases result with
    | failed => simp [h] at ret
    | factor _ _ => simp [h] at ret
    | row qr =>
      obtain ⟨q,r⟩ := qr
      cases cs : RoughDyadicCoefficientCursor.run σ b (n+2) rest with
      | none => simp [h,cs] at ret
      | some returned =>
        obtain ⟨xs,last⟩ := returned
        have seen : some (RoughInitializedSetupPacket.finish (N:=N) base (.row (q,r)) xs,last)=some (.row a,tail) :=
          by simpa only [h,Option.bind_some,cs,Option.map] using ret
        have record : RoughInitializedSetupPacket.finish (N:=N) base (.row (q,r)) xs=.row a :=
          congrArg Prod.fst (Option.some.inj seen)
        change (show Outcome N (Accepted n) from match PhysicalFieldSetup.run (N:=N) q r (base q r) xs with
          | .failed=>.failed | .factor d pf=>.factor d pf | .row f=>.row ⟨q,r,xs,f⟩)=.row a at record
        cases checked : PhysicalFieldSetup.run (N:=N) q r (base q r) xs with
        | failed => simp [checked] at record
        | factor _ _ => simp [checked] at record
        | row f =>
          have eq : (⟨q,r,xs,f⟩ : Accepted n)=a := by simpa only [checked,Outcome.row.injEq] using record
          subst a
          exact checked

theorem main_supported {k N n : ℕ} [NeZero N] (test : ℕ→Bool)
    (correct : ∀q,test q=true ↔ q.Prime) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
    (large : 64≤N.size) (env : 0<envSize (M N)) {bits tail : List Bool} {a : Accepted n}
    (ret : RoughInitializedSetupPacket.run (N:=N) (M:=M N) (b:=N.size)
      (σ:=NativeLateMainSchedule.sigma k N) test base bits=some (.row a,tail)) :
    tape a∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support :=
  actual_supported test correct base env (NativeLateMainRootTape.sigmaPos k large) (by omega) ret

theorem auxiliary_supported {k N n : ℕ} [NeZero N] (test : ℕ→Bool)
    (correct : ∀q,test q=true ↔ q.Prime) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
    (jp : 0<N.size) (env : 0<envSize (fieldHeight k N)) {bits tail : List Bool} {a : Accepted n}
    (ret : RoughInitializedSetupPacket.run (N:=N) (M:=fieldHeight k N) (b:=N.size)
      (σ:=AuxiliaryPrintedScales.noise N) test base bits=some (.row a,tail)) :
    Nonempty {z : LateOpenedFamilyBudget.AuxDraw k N n jp env // z.val=tape a} := by
  have positive : 0<AuxiliaryPrintedScales.noise N := by unfold AuxiliaryPrintedScales.noise; exact Nat.pow_pos (by decide)
  exact ⟨⟨⟨tape a,actual_supported test correct base env positive jp ret⟩,rfl⟩⟩

theorem aux_ofFn {N n : ℕ} (step : OriginalAuxiliaryPool.FieldDraw→Outcome N (FieldIncidences.Form (n+2))) :
    ∀ (s : ℕ) (a : Fin s→OriginalAuxiliaryPool.FieldDraw) (f : Fin s→FieldIncidences.Form (n+2)),
    (∀i,step (a i)=.row (f i)) → auxRun step (List.ofFn a)=.row (List.ofFn f) := by
  intro s
  induction s with
  | zero => intros; rfl
  | succ s ih =>
    intro a f ok
    rw [List.ofFn_succ,List.ofFn_succ,auxRun,ok 0]
    rw [ih (fun j=>a j.succ) (fun j=>f j.succ) (fun j=>ok j.succ)]

section Reached
variable {k N n m : ℕ} [NeZero N] (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (head : Accepted n) (aux : Fin N.size→Accepted m)
    (hs : tape head∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support)
    (as : ∀i,Nonempty {a : LateOpenedFamilyBudget.AuxDraw k N m jp pool // a.val=tape (aux i)})
    (headOK : PhysicalFieldSetup.run (N:=N) head.Q head.r (S.base.form head.Q head.r) head.coefficients=.row head.field)
    (widths : ∀i : FieldSlot N.size,NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)

include headOK in
theorem head_accepted : NativeLateMainJointLaw.accepted (N:=N) S.base.form (tape head) := by
  have eq := (PhysicalFieldSetup.returned _ _ _ _ _ headOK).coefficients
  unfold NativeLateMainJointLaw.accepted PhysicalAcceptedMoments.accept tape
  exact headOK.trans (congrArg Outcome.row eq)

def data : LateOpenedProbePayoff.Data k N n m where
  main := S
  auxSeed := T
  large := large
  positiveBits := jp
  env := env
  auxEnv := pool
  z := ⟨tape head,hs⟩
  aux i := ⟨tape (aux i), by obtain ⟨a,h⟩ := as i; exact h ▸ a.property⟩
  mainOK := head_accepted S head headOK
  priorWidths := widths

local notation "D" => data S T large jp env pool head aux hs as headOK widths

theorem actual_tape (i : FieldSlot N.size) :
    (((D).P i).Q,((D).P i).r,((D).P i).tape)=
      match i with | none=>raw head | some j=>raw (aux j) := by
  cases i <;> rfl

theorem actual_forms
    (auxOK : ∀i,PhysicalFieldSetup.run (N:=N) (aux i).Q (aux i).r
      (T.base.form (aux i).Q (aux i).r) (aux i).coefficients=.row (aux i).field) :
    ((D).P none).form=head.field ∧ (∀i,((D).P (some i)).form=(aux i).field) := by
  refine ⟨?_,fun i=>?_⟩
  · exact (PhysicalFieldSetup.returned _ _ _ _ _ headOK).coefficients.symm
  · exact (PhysicalFieldSetup.returned _ _ _ _ _ (auxOK i)).coefficients.symm

theorem actual_auxiliary
    (auxOK : ∀i,PhysicalFieldSetup.run (N:=N) (aux i).Q (aux i).r
      (T.base.form (aux i).Q (aux i).r) (aux i).coefficients=.row (aux i).field) :
    (D).auxResult=.row (List.ofFn (fun i=>(aux i).field)) := by
  change auxRun (physical (N:=N) T.base.form) (List.ofFn (fun i=>raw (aux i)))=
    .row (List.ofFn (fun i=>(aux i).field))
  exact aux_ofFn _ _ _ _ auxOK

end Reached

open NativeProbeOrderDiscriminant NativeProbePrintedBudget

structure ProbeNumbers where
  bad : ℤ
  discriminant : ℕ
  height : ℕ
  precision : ℕ
  count : ℕ
  cap : ℕ

def numbers {N n : ℕ} (P : Proposal N n) (w : ℕ) : ProbeNumbers :=
  let bad := NativeSylvester.bad n P.f 1
  let order := LiteralPublicOrder.modulus (LiteralPhysicalFieldData.low P)
  let G := (discriminantInteger order).natAbs
  let V := NativeProbeHeight.printedNormHeight P w
  let prec := precisionInteger N.size (n+2) bad.natAbs G V
  let count := printedCount N.size (n+2) (HInteger (n+2) bad.natAbs G)
  ⟨bad,G,V,prec,count,proposalCap N.size (n+2) prec count⟩

theorem numbers_exact {N n : ℕ} (P : Proposal N n) (w : ℕ) :
    (numbers P w).bad=NativeProbeParameters.bad P ∧
    (numbers P w).discriminant=NativeProbeParameters.G P ∧
    (numbers P w).height=NativeProbeParameters.V P w ∧
    (numbers P w).precision=NativeProbeParameters.precision P w ∧
    (numbers P w).count=NativeProbeIdealField.count P ∧
    (numbers P w).cap=NativeProbeIdealField.cap P w := by
  have degree : n+2-1=n+1 := by omega
  have hH : HInteger (n+2) (NativeProbeParameters.D P) (NativeProbeParameters.G P)=NativeProbeParameters.H P := by
    unfold HInteger NativeProbeParameters.H
    rw [←exact_ceiling P,degree]
  have prec := exact_integer_precision P w
  have hg := G_integer P
  refine ⟨rfl,?_,rfl,?_,?_,?_⟩
  · simp only [numbers,LiteralPhysicalFieldData.modulus_eq,hg]
  · simp only [numbers,LiteralPhysicalFieldData.modulus_eq,prec,NativeProbeParameters.D,
      NativeProbeParameters.bad,NativeProbeParameters.V]
  · simp only [numbers,LiteralPhysicalFieldData.modulus_eq,←hg]
    change printedCount _ _ (HInteger _ (NativeProbeParameters.D P) (NativeProbeParameters.G P))=_
    rw [hH]
  · simp only [numbers,LiteralPhysicalFieldData.modulus_eq,←hg]
    change proposalCap _ _ (precisionInteger _ _ (NativeProbeParameters.D P) (NativeProbeParameters.G P)
        (NativeProbeParameters.V P w))
      (printedCount _ _ (HInteger _ (NativeProbeParameters.D P) (NativeProbeParameters.G P)))=_
    rw [hH,hg,←prec]

end RoughReachedSetupData

set_option linter.hashCommand false in
#print axioms RoughReachedSetupData.actual_tape
set_option linter.hashCommand false in
#print axioms RoughReachedSetupData.actual_auxiliary
set_option linter.hashCommand false in
#print axioms RoughReachedSetupData.numbers_exact
set_option linter.hashCommand false in
#print axioms RoughReachedSetupData.actual_supported
set_option linter.hashCommand false in
#print axioms RoughReachedSetupData.actual_checked
set_option linter.hashCommand false in
#print axioms RoughReachedSetupData.main_supported
set_option linter.hashCommand false in
#print axioms RoughReachedSetupData.auxiliary_supported
