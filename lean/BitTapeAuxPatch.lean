module

public import BitTapeAuxTrialCore
public import BitTapeFrameHeader

@[expose] public section

/-! Move the auxiliary prime restoration into the finite parent record.
The two event counters and the position on the random tape are invariant. -/
noncomputable section
namespace BitTape.Trial.Auxiliary
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Point (Params Task)
open BitYSource
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report)
open TreeIO (state width)
open LateInternalGatePrices (genus)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 70000
variable {N M d : ℕ} {r : Request N} {l : Bool} {ctx : T}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool}

open BitPrivatePointInput (acceptTest rawTest)
open BitPrivateChildrenInput (childList)
open BitTape.Private.Log (atomTree)
open Point (proper parent)
open BitYFlagAccept (measured limit)
open BitYSparse (FactorRoom)
open BitYPrivate (listTree)
open BitYPublic.Floor.Rank (encode)
variable {s : Task N} {rat alg : Report}

open Point (reportFactor native_bound scale_pos)
open ScreenReport (All)
open BitYSource.Frame (expense)
variable {P : Draw.Block Pair.Port}

open BitYPublic.Floor.Rank (decoded rep chosen)
open BitYPublic.Transaction (raw rawCharge)
open BitYSource.Rank (Job)
open BitYSource.Rank.Request (maxJob)
variable {i : ℕ} {entry : T}

open BitYPublic.Transaction (along)
open BitYProbeCount (fstFast)
open AuxiliaryExecutedFrame (Mode)
open BitPrivateBudgetedRank (Strip)
open LateAuxiliaryFloorRank (residue)
open BitPrivateRankInput (rankThen)
open FifthRecursiveSourceTransaction (Result)
open BitAuxiliaryTrialCursor (trialNumbers)

open AuxiliaryExecutedFrame (restore restoreFlag)
open BitYSource.Frame (run again)
open BitPrivateFrameInput (charge)
variable {m : Mode}

noncomputable def insert (m : Mode) (x : Atom) : Atom :=
  match m with
  | .source p=>{x with rational:=(p,1)::x.rational}
  | .internal q _=>{x with algebraic:=(q,1)::x.algebraic}

noncomputable def fixup (m : Mode) : Plan → Plan
  | .early a=>.early a
  | .run x qs=>.run (insert m x) qs

noncomputable def raised (m : Mode) (z : Result N Unit) := {z with outcome:=restore m z.outcome}

theorem charge_same (m : Mode) (z : Result N Unit) : charge (raised m z)=charge z := rfl

theorem patched (m : Mode) (r : Request N) (v : Plan) (bits : List Bool) :
    finish false r (fixup m v) bits=transform (finish false r v) (raised m) bits := by
  cases v with
  | early a => rfl
  | run x qs =>
    have eq : (insert m x).point=x.point := by cases m <;> rfl
    simp only [finish,fixup,transform,thenRead,eq]
    rcases Kids.walk r.params.child x.point r.params.room qs bits with _|⟨o,t⟩
    · cases m <;> rfl
    · cases o <;> cases m <;> rfl

theorem restore_run (m : Mode) (trial : Input (Result N Unit)) (a b c : ℕ) :
    run (transform trial (raised m)) a b c=transform (run trial a b c) (restore m) := by
  induction a generalizing b c with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b =>
      cases c with
      | zero => rfl
      | succ c =>
        funext u
        rw [again]
        unfold transform thenRead
        rw [again]
        rcases trial u with _|⟨z,t⟩
        · rfl
        · simp only [ret,BitYSource.Frame.next,charge_same,
            show (raised m z).outcome.failedFlag=z.outcome.failedFlag from restoreFlag m z.outcome]
          split
          · exact congrFun (ih _ _) t
          · rfl

theorem public_run (m : Mode) (trial : Input (Result N Unit)) (a b c : ℕ) :
    run (transform trial (raised m)) a b c=
      transform (transform (BitAuxiliarySourceCursor.drive trial a b c) (fun z=>(z.1,restore m z.2))) Prod.snd := by
  rw [restore_run,← BitTape.Frame.public_agrees]
  funext u
  unfold transform thenRead
  rcases BitAuxiliarySourceCursor.drive trial a b c u with _|⟨⟨calls,o⟩,t⟩ <;> rfl

end BitTape.Trial.Auxiliary
#print axioms BitTape.Trial.Auxiliary.public_run
#print axioms BitTape.Trial.Auxiliary.patched
