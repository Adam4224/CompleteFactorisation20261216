module

public import BitYBackendFinish
public import BitYBackendPayload

@[expose] public section

/-! The actual successful sparse prefix and terminal reconstruction
on the remaining suffix. The final branch may itself fail or reveal
a factor at any of its guards. -/
namespace BitYBackend
open Filter Real IntegerInputScales
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot Family)
open NativeObservedArchive (PivotRows)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm pivot needed)
open BitPublicSparseReserve (pack markWidthWith)
open BitAuxiliaryNumberSchedule (mount)
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (base fieldDegree)
open FifthWindowCase (mainDegree)
open BitSparseResidentLayout (addressWidth reachedFrame)
open BitPublicPaidTerminal (numericalRows)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

theorem estimate {k : ℕ} (late : 15≤k) {η : ℝ} (hp : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      (a : FieldSlot N.size→ProbeNumbers)
      (known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
      (form : SourceForm D) (log : Returned (Raw (k:=k) (N:=N)))
      (pos : 0<N) (bits middle tail : List Bool) (G : Family N N.size) (ps : PivotRows N.size)
      (marks : List (ℕ×ZMod 2)) (shared : ℕ) (obs : List (ℕ×ℕ))
      (kept : List (ℕ×PrivateWordProduct.Records)) (scalars : List (ℕ×PrivateChronological.Row N)),
    BitPrivatePaidPublic.capture D a rh grh pos bits =
      (some (shared,.returned obs kept .rows scalars),middle) →
    readSlotsWith k N kept=some log →
    BitXUncut.readPublic D out rh grh a known form log middle = some (.row (G,ps,marks),tail) →
    ∃ ws suffix,
      (pivot D rh grh 0 (mount k N) a form (needed (k:=k) (N:=N) (mount k N) log) middle).2 =
        some (.row ws,suffix) ∧ ps=pack D ws ∧ G=BitPublicResidentField.family D out a known ∧
      let rows := numericalRows k N log
      let q := BitFlagMountedCall.build 0 G rows ps
      let j := markWidthWith k N n m a
      let A := addressWidth (reachedFrame q.1.2 j)
      ((q.2+(A+1)*(BitSparsePaidMounted.solve q.1.2 j suffix).work+
        (BitPublicFinalClock.finish 0 ⟨rows,ps⟩ G shared scalars marks).2:ℕ):ℝ)
        ≤ exp ((2*base k+η)*H N) := by
  filter_upwards [BitYSparse.estimate late (half_pos hp),(Final.charged late).bound _ (half_pos hp),
    BitYSparse.constant_rate (half_pos hp) (by norm_num : (0:ℝ)<2)] with N sparse backend two
  intro inst n m dn dm D out rh grh a known form log pos bits middle tail G ps marks shared obs kept scalars
    hit read reply
  simp only [BitXUncut.readPublic,SmallFactorStreamedTrials.thenRead,BitAuxiliaryPaidDrive.cursor] at reply
  split at reply
  · contradiction
  · rename_i answer suffix run
    cases answer with
    | failed | factor => cases reply
    | row ws =>
      obtain ⟨rfl,rfl,len⟩ := archive_length _ _ _ _ _ _ _ _ reply
      have seen : BitYSparse.Entered D rh grh a form log ws suffix :=
        ⟨pos,bits,shared,obs,kept,scalars,middle,hit,read,run⟩
      let x : Call k N := ⟨n,m,dn,dm,D,out,rh,grh,a,known,form,log,ws,suffix,seen,marks⟩
      let fuel := BitPrivateInitializedSlot.raw k N
      let draw := KalaiBinaryClassCursor.accepted rh grh N (BitPrivateCachedOutput.drawLimits N fuel)
      let cap := BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N n m a)
      let screen : BitPrivateDirectDriver.Screen N := fun _=>BitPrivatePaidScreen.mount D a rh grh pos
      have pre := run_prefix draw screen cap fuel bits (shared,.returned obs kept .rows scalars)
        (congrArg Prod.fst hit)
      simp only [Prefix,zero_add] at pre
      let z : Final k N := ⟨x,shared,scalars,pre.1,pre.2,len⟩
      refine ⟨ws,suffix,run,rfl,rfl,?_⟩
      dsimp only
      rw [Nat.cast_add]
      apply (add_le_add (sparse n m dn dm D out rh grh a known form log ws suffix seen) (backend z)).trans
      rw [←two_mul]
      apply (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans_eq
      rw [←exp_add]; congr 1; ring

end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.estimate
