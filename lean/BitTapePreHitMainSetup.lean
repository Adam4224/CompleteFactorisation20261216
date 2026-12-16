module

public import BitTapePreHitMainLoaded
import all BitXUncut

@[expose] public section

/-! A successful main attempt either stops on a setup factor, or
follows the physical numerical cursor into a successful probe table,
private capture and one of the remaining endpoints. -/
noncomputable section
namespace BitTape.PreHit.Main
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot Family)
open NativeObservedArchive (PivotRows)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm pivot needed)
open BitPublicSparseReserve (pack markWidthWith)
open BitAuxiliaryNumberSchedule (mount)
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open FifthWindowCase (mainDegree)
open BitYSparse (Entered PivotData)
open BitYBackend (Call Final)
open ReachedVerifiedFactorOutput (Factor)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
variable {k N n m : ℕ}

open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open RoughFieldProbeComposition (Records)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex mainDegree_exact auxiliaryDegree_exact)
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
open MainInternalChildLoop (Outcome)
open NativeLiteralPrimeTest (test correct)
open private atDegrees_eq from BitXUncut
open BitXUncut (atDegrees)
open BitNumericalSetupCursor (route)

variable {d : Factor N} {w tail : List Bool}

theorem route_win (x : Option (Outcome N (Records n m)×List Bool))
    (next : ∀ p t,x=some (.row p,t)→BitSeededFactor.Phase N)
    (hit : route none some x next=some (some d,tail)) :
    x=some (.factor d.val d.property,tail) ∨
      ∃ p t, ∃ e : x=some (.row p,t),next p t e=some (some d,tail) := by
  cases x with
  | none => cases hit
  | some a =>
    obtain ⟨h,t⟩ := a
    cases h with
    | failed => cases hit
    | factor b hb => cases hit;exact .inl rfl
    | row p => exact .inr ⟨p,t,rfl,hit⟩

variable [NeZero N] (r : Ready k N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
def setup (w : List Bool) :=
  BitNumericalSetupCursor.run (k:=k) test (mainSeed r) (auxiliarySeed r) w

def load {p : Records (mainIndex N) (auxiliaryIndex k N)} {t : List Bool}
    (seen : setup r w=some (.row p,t)) : Loaded k N (mainIndex N) (auxiliaryIndex k N) :=
  let pos := Nat.size_pos.mp r.positiveBits
  let S := mainSeed r
  let T := auxiliarySeed r
  let actual := (BitNumericalSetupCursor.run_eq test S T pos w).symm.trans seen
  let has := BitXSetup.reachedSupports r S T test (correct rh grh) actual
  let cert := RoughSourcedProbeCursor.certify test (correct rh grh) S T
    r.2.1 r.positiveBits has.1 has.2 actual
  ⟨S,T,mainDegree_exact _,auxiliaryDegree_exact _ _,rh,grh,pos,r.2.1,r.positiveBits,
    has.1,has.2,r.widths,p,cert,t⟩

def Win (w : List Bool) (d : Factor N) (tail : List Bool) :=
  setup r w=some (.factor d.val d.property,tail) ∨
    ∃ p t, ∃ seen : setup r w=some (.row p,t),(load r rh grh seen).Win d tail

theorem after (pos : 0<N) (hit : BitXUncut.afterReached r rh grh pos w=some (some d,tail)) :
    Win r rh grh w d tail := by
  rw [BitXUncut.afterReached,atDegrees_eq] at hit
  have h : route none some (setup r w) (fun _ _ seen=>(load r rh grh seen).run)=some (some d,tail) :=
    hit
  rcases route_win _ _ h with e | ⟨p,t,e,ok⟩
  · exact .inl e
  · exact .inr ⟨p,t,e,(load r rh grh e).run_win ok⟩

theorem rough (pos : 0<N) (big : 16≤M N) (env : 0<envSize (M N))
    (pool : 0<envSize (fieldHeight k N))
    (hit : BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool 0 0 w=some (some d,tail)) :
    ∃ r : Ready k N,Win r rh grh w d tail := by
  rw [←BitXUncut.rough_eq k N rh grh pos big env pool,BitXUncut.rough] at hit
  split at hit
  · rename_i g
    exact ⟨BitPublicAttempt.guard_iff.mp g,after _ rh grh pos hit⟩
  · cases hit

end BitTape.PreHit.Main
#print axioms BitTape.PreHit.Main.rough
