module

public import BitTapePreHitMainFinal

@[expose] public section

/-! After probing there are exactly three direct factor routes or
the reconstruction route with its complete backend instance. -/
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

open ReachedPublicCursor (Private Public)
open SmallFactorStreamedTrials (ret transform thenRead)
open BitXUncut (finish readPublic)
namespace Stage

variable [NeZero N] (s : Stage k N) {d : Factor N} {tail : List Bool}

def Guard (d : Factor N) (tail : List Bool) :=
  ∃ start seen,s.capture=(some (start,.factor d.val seen),tail)

def Screen (d : Factor N) (tail : List Bool) :=
  ∃ start obs kept xs,s.capture=(some (start,.returned obs kept (.factor d) xs),tail)

def Win (d : Factor N) (tail : List Bool) :=
  s.Guard d tail ∨ s.Screen d tail ∨ ∃ p : s.Panel,
    p.piv=some (.factor d.val d.property,tail) ∨ p.Backend d tail

variable {s} (p : s.Panel)
def Panel.output : Public N N.size → Option (Factor N)
  | .failed => none
  | .factor d h => some ⟨d,h⟩
  | .row (F,ps,marks) =>
    (BitPublicFinalClock.finish 0 ⟨p.rows,ps⟩ F p.start p.scalars marks).1

theorem Panel.solved {ws : PivotData s.D} {suffix : List Bool} {r : Public N N.size}
    (arrive : p.piv=some (.row ws,suffix))
    (reply : BitXUncut.archive s.family p.rows (pack s.D ws) s.mark suffix=some (r,tail))
    (ok : p.output r=some d) : p.Backend d tail := by
  cases r with
  | failed => contradiction
  | factor v h =>
    unfold BitXUncut.archive at reply
    obtain ⟨⟨_|m,u⟩,_,e⟩ := Option.map_eq_some_iff.mp reply <;> cases e
  | row row =>
    obtain ⟨F,ps,marks⟩ := row
    exact p.backend arrive reply ok

theorem Panel.pivot_win {r : Public N N.size}
    (reply : readPublic s.D s.out s.rh s.grh s.a s.known s.form p.log p.middle=some (r,tail))
    (ok : p.output r=some d) :
    p.piv=some (.factor d.val d.property,tail) ∨ p.Backend d tail := by
  simp only [readPublic,thenRead,BitAuxiliaryPaidDrive.cursor] at reply
  split at reply
  · cases reply
  · rename_i q u trace
    have arrive : p.piv=some (q,u) := trace
    cases q with
    | failed => cases reply;cases ok
    | factor v h =>
      cases reply
      cases ok
      exact .inl arrive
    | row ws =>
      exact .inr (p.solved arrive reply ok)

theorem Panel.win (done :
    transform (readPublic s.D s.out s.rh s.grh s.a s.known s.form p.log) p.output p.middle =
      some (some d,tail)) : s.Win d tail := by
  unfold transform thenRead at done
  split at done
  · contradiction
  · rename_i r u reply
    have e : (p.output r,u)=(some d,tail) := Option.some.inj done
    simp only [Prod.mk.injEq] at e
    obtain ⟨y,rfl⟩ := e
    exact .inr (.inr ⟨p,p.pivot_win reply y⟩)

variable (s)
theorem finish_win {start : ℕ} {privateReply : Private N} {middle : List Bool}
    (trace : s.capture=(some (start,privateReply),middle))
    (done : finish s.D s.out s.rh s.grh s.a s.known s.form start privateReply middle=some (some d,tail)) :
    s.Win d tail := by
  cases privateReply with
  | exhausted => cases done
  | factor a seen =>
    change some (LiteralChronologicalBackend.verify a,middle)=some (some d,tail) at done
    unfold LiteralChronologicalBackend.verify at done
    split at done
    · cases done
      exact .inl ⟨start,seen,trace⟩
    · cases done
  | returned obs kept r xs =>
    cases r with
    | exhaustion | invalidNorm => cases done
    | factor e =>
      cases done
      exact .inr (.inl ⟨start,obs,kept,xs,trace⟩)
    | rows =>
      rw [finish] at done
      cases l : readSlotsWith k N kept with
      | none => rw [l] at done;cases done
      | some log =>
        rw [l] at done
        let p : s.Panel := ⟨start,obs,kept,xs,middle,log,trace,l⟩
        exact p.win done

def run :=
  BitPrivateCapture.forward (fun x =>
    BitPrivateDirectDriver.use
      (finish s.D s.out s.rh s.grh s.a s.known s.form x.1 x.2) FairCursorLaw.pureValue)
    s.capture

theorem run_win (done : s.run=(some d,tail)) : s.Win d tail := by
  unfold run BitPrivateCapture.forward at done
  cases trace : s.capture with
  | mk opt middle =>
    rw [trace] at done
    cases opt with
    | none => cases done
    | some z =>
      obtain ⟨start,reply⟩ := z
      change BitPrivateDirectDriver.use
        (finish s.D s.out s.rh s.grh s.a s.known s.form start reply) FairCursorLaw.pureValue middle=_ at done
      unfold BitPrivateDirectDriver.use at done
      split at done
      · cases done
      · rename_i value t endOfRun
        cases done
        exact s.finish_win trace endOfRun

end Stage
end BitTape.PreHit.Main
#print axioms BitTape.PreHit.Main.Stage.run_win
