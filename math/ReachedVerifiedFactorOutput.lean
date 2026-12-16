module

public import ReachedPrivatePlan

@[expose] public section

/-! Astra 6.2. Retain the verified numerical factor returned by the
reached private plan. Its success projection keeps the same fair
cursor, including the early exits. -/
noncomputable section
namespace ReachedVerifiedFactorOutput
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological
open PrivateChronologicalLinear MainPrivateScreenScan MainPrivateStoppedDriver
open PrivateWordProduct NativeMixedLedger LiteralCompletedBackend
open MainPrivateStoppedDriver (keep)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

abbrev Factor := LiteralPublicFactorJoin.Factor
variable {N raw k : ℕ} [NeZero N]

def finish (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k))
    (shared : ℕ) (what : ReachedPublicCursor.Private N) : Reader (Option (Factor N)) :=
  match what with
  | .factor d _ => .done (LiteralChronologicalBackend.verify (N:=N) d)
  | .exhausted _ => .done none
  | .returned _ kept result scalars =>
    match result with
    | .factor d => .done (some d)
    | .exhaustion _ | .invalidNorm => .done none
    | .rows =>
      match LiteralReachedArchive.readSlots kept with
      | none => .done none
      | some rows => (afterRows rows).bind fun z=>.done (match z with
        | .factor d proof => some ⟨d,proof⟩
        | .failed => none
        | .row (F,pivots,bits) => continuePayload ⟨rows,pivots⟩ F shared scalars bits)

def test {X : Type} (q : Option X) : Reader Bool := .done q.isSome

private theorem bind_project {α β : Type} (r : Reader α) (value : α→Option β) :
    (r.bind (fun x=>.done (value x))).bind test=r.bind (fun x=>.done (value x).isSome) := by
  induction r with
  | done => rfl
  | draw l u hl hu => simp only [Reader.bind,hl,hu]

/-- The two readers are equal after applying the success projection
at each stop. This also covers exhausted finite bit inputs. -/
theorem finish_project (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N k))
    (shared : ℕ) (what : ReachedPublicCursor.Private N) :
    (finish afterRows shared what).bind test=ReachedPrivatePlan.finish afterRows shared what := by
  cases what with
  | factor | exhausted => rfl
  | returned obs kept result scalars =>
    cases result with
    | factor | exhaustion | invalidNorm => rfl
    | rows =>
      cases found : LiteralReachedArchive.readSlots (raw:=raw) kept with
      | none => simp only [finish,ReachedPrivatePlan.finish,found,Reader.bind,test,Option.isSome_none]
      | some rows =>
        simp only [finish,ReachedPrivatePlan.finish,found,bind_project]
        congr 1
        funext z
        cases z <;> rfl

/-- The output and the Boolean model use the same finite prefix, even
when the supplied suffix is too short to complete the public reader. -/
theorem finish_read (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N k))
    (shared : ℕ) (what : ReachedPublicCursor.Private N) (bits : List Bool) :
    (ReachedPrivatePlan.finish afterRows shared what).read bits =
      ((finish afterRows shared what).read bits).map (fun e=>(e.1.isSome,e.2)) := by
  rw [←finish_project,Reader.execute_bind]
  cases (finish afterRows shared what).read bits with
  | none=>rfl
  | some hit=>cases hit; rfl


theorem finish_exact (afterRows : NativePhysicalPrepared.Returned raw→ReachedPublicCursor.Public N k)
    (shared : ℕ) (what : ReachedPublicCursor.Private N) :
    finish (fun rows=>.done (afterRows rows)) shared what =
      .done (ReachedPublicCursor.finish shared what (fun rows s=>(afterRows rows,s)) ()).1 := by
  cases what with
  | factor | exhausted => rfl
  | returned obs kept result scalars =>
    cases result with
    | factor | exhaustion | invalidNorm => rfl
    | rows =>
      cases found : LiteralReachedArchive.readSlots (raw:=raw) kept with
      | none => simp only [finish,ReachedPublicCursor.finish,found]
      | some rows => cases h : afterRows rows <;> simp only [finish,ReachedPublicCursor.finish,found,h,Reader.bind]

/-- The same indexed request tree with a value at each leaf. The
index continues to bound only private class requests. -/
inductive OutputPlan (α β : Type) : ℕ→Type
  | stop {n} (result : β) : OutputPlan α β n
  | flip {n} (left right : OutputPlan α β n) : OutputPlan α β n
  | ask {n} (next : α→OutputPlan α β n) : OutputPlan α β (n+1)

namespace OutputPlan

def erase {α β : Type} (observe : β→Bool) : {n : ℕ}→OutputPlan α β n→AdaptiveClassDraw.Plan α n
  | _,.stop a=>.stop (observe a)
  | _,.flip l r=>.flip (erase observe l) (erase observe r)
  | _,.ask next=>.ask (fun a=>erase observe (next a))

def run {α β : Type} (failure : β) (draw : Cursor (Option α)) : {n : ℕ}→OutputPlan α β n→Cursor β
  | _,.stop a=>pureValue a
  | _,.flip l r=>fun bits=>match bits with
    | []=>(failure,[])
    | false::tail=>run failure draw l tail
    | true::tail=>run failure draw r tail
  | _,.ask next=>chain draw (fun x=>x.elim (pureValue failure) (fun a=>run failure draw (next a)))

theorem run_erase {α β : Type} {n : ℕ} (tree : OutputPlan α β n) (observe : β→Bool)
    (failure : β) (code : observe failure=false) (draw : Cursor (Option α)) (bits : List Bool) :
    (observe (run failure draw tree bits).1,(run failure draw tree bits).2)=
      AdaptiveClassTape.execute draw (erase observe tree) bits := by
  induction tree generalizing bits with
  | stop a=>rfl
  | flip l r hl hr=>
    cases bits with
    | nil=>simp only [run,erase,AdaptiveClassTape.execute,code]
    | cons b rest=>
      cases b with
      | false=>exact hl rest
      | true=>exact hr rest
  | ask next ih=>
    rcases trace : draw bits with ⟨read,tail⟩
    simp only [run,erase,AdaptiveClassTape.execute,chain,trace]
    cases read with
    | none=>simp only [Option.elim,pureValue,code]
    | some a=>exact ih a tail

end OutputPlan

def publicRead {α β γ : Type} {n : ℕ} :
    Reader β → (β→OutputPlan α γ n) → OutputPlan α γ n
  | .done b,next=>next b
  | .draw l r,next=>.flip (publicRead l next) (publicRead r next)

theorem erase_public {α β γ : Type} {n : ℕ} (observe : γ→Bool) (r : Reader β)
    (next : β→OutputPlan α γ n) :
    (publicRead r next).erase observe=ReachedPrivatePlan.publicRead r (fun b=>(next b).erase observe) := by
  induction r with
  | done => rfl
  | draw l r hl hr => simp only [publicRead,OutputPlan.erase,ReachedPrivatePlan.publicRead,hl,hr]

private theorem public_bind {α β γ : Type} {n : ℕ} (r : Reader β) (k : β→Reader γ)
    (f : γ→AdaptiveClassDraw.Plan α n) :
    ReachedPrivatePlan.publicRead (r.bind k) f =
      ReachedPrivatePlan.publicRead r (fun x=>ReachedPrivatePlan.publicRead (k x) f) := by
  induction r with
  | done => rfl
  | draw l u hl hu => simp only [Reader.bind,ReachedPrivatePlan.publicRead,hl,hu]

def terminal {α X : Type} (n : ℕ) (r : Reader (Option X)) : OutputPlan α (Option X) n :=
  publicRead r OutputPlan.stop

theorem erase_terminal {α X : Type} (n : ℕ) (r : Reader (Option X)) :
    (terminal (α:=α) n r).erase Option.isSome=ReachedPrivatePlan.terminal n (r.bind test) := by
  rw [terminal,erase_public,ReachedPrivatePlan.terminal,public_bind]
  rfl

def body (readSlot : ReachedPrivatePlan.Screen N) (caps : Caps) (I : PairCode) :
    (n : ℕ) → ℕ → Counts → (ReachedPublicCursor.Private N → Reader (Option (Factor N))) →
      OutputPlan (Reduced N) (Option (Factor N)) n
  | 0,_,used,deliver => terminal 0 (if caps.rows≤used.rows
      then deliver (.returned [] [] .rows []) else deliver (.returned [] [] (.exhaustion .raw) []))
  | n+1,b,used,deliver =>
    if caps.rows≤used.rows then terminal (n+1) (deliver (.returned [] [] .rows [])) else
    .ask fun t =>
      match step N I (.ofAccepted t) with
      | .factor d => terminal n (deliver (.factor d [b]))
      | .accepted row =>
        publicRead (readSlot b used row.endpoint.a) fun reply =>
          let more := fun out => deliver (prepend b (fun _=>keep reply) row out)
          match reply with
          | .discarded c | .retained c _ => body readSlot caps I n (b+1) c more
          | .halted r => terminal n (more (.returned [] [] r []))

theorem erase_body (readSlot : ReachedPrivatePlan.Screen N) (caps : Caps) (I : PairCode)
    (n b : ℕ) (used : Counts) (deliver : ReachedPublicCursor.Private N→Reader (Option (Factor N)))
    (reference : ReachedPublicCursor.Private N→Reader Bool)
    (same : ∀ x,(deliver x).bind test=reference x) :
    (body readSlot caps I n b used deliver).erase Option.isSome=
      ReachedPrivatePlan.body readSlot caps I n b used reference := by
  induction n generalizing b used deliver reference with
  | zero =>
    by_cases full : caps.rows≤used.rows <;>
      simp only [body,ReachedPrivatePlan.body,full,if_true,if_false,erase_terminal,same]
  | succ n ih =>
    by_cases full : caps.rows≤used.rows
    · simp only [body,ReachedPrivatePlan.body,if_pos full,erase_terminal,same]
    · simp only [body,ReachedPrivatePlan.body,if_neg full,OutputPlan.erase]
      apply congrArg AdaptiveClassDraw.Plan.ask
      funext t
      cases _got : step N I (.ofAccepted t) with
      | factor d=>rw [erase_terminal,same]
      | accepted row=>
        rw [erase_public]
        apply congrArg (ReachedPrivatePlan.publicRead (readSlot b used row.endpoint.a))
        funext reply
        cases reply with
        | discarded c=>exact ih (b+1) c _ _ (fun out=>same _)
        | retained c data=>exact ih (b+1) c _ _ (fun out=>same _)
        | halted reason=>rw [erase_terminal,same]

def plan (readSlot : ReachedPrivatePlan.Screen N) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N k)) :
    OutputPlan (Reduced N) (Option (Factor N)) (raw+1) :=
  .ask fun t=>
    let I:=PairCode.ofAccepted t
    match guard N I.a with
    | some d=>terminal raw (finish afterRows I.a (.factor d []))
    | none=>body readSlot caps I raw 0 zeroCounts (finish afterRows I.a)

theorem erase_plan (readSlot : ReachedPrivatePlan.Screen N) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N k)) :
    (plan readSlot caps afterRows).erase Option.isSome=ReachedPrivatePlan.plan readSlot caps afterRows := by
  simp only [plan,ReachedPrivatePlan.plan,OutputPlan.erase]
  apply congrArg AdaptiveClassDraw.Plan.ask
  funext t
  cases _found : guard N (PairCode.ofAccepted t).a with
  | some d=>rw [erase_terminal,finish_project]
  | none=>
    exact erase_body readSlot caps (PairCode.ofAccepted t) raw 0 zeroCounts _ _
      (finish_project afterRows (PairCode.ofAccepted t).a)

def execute (draw : Cursor (Option (Reduced N))) (readSlot : ReachedPrivatePlan.Screen N)
    (caps : Caps) (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N k)) :
    Cursor (Option (Factor N)) :=
  OutputPlan.run none draw (plan readSlot caps afterRows)

/-- For every completed or exhausted input cursor, the factor reader
projects to the same success bit and returns the very same suffix. -/
theorem execute_project (draw : Cursor (Option (Reduced N))) (readSlot : ReachedPrivatePlan.Screen N)
    (caps : Caps) (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N k))
    (bits : List Bool) :
    let observed := execute draw readSlot caps afterRows bits
    (observed.1.isSome,observed.2)=
      AdaptiveClassTape.execute draw (ReachedPrivatePlan.plan readSlot caps afterRows) bits := by
  have traces := OutputPlan.run_erase (plan readSlot caps afterRows) Option.isSome none rfl draw bits
  rw [erase_plan] at traces
  exact traces

end ReachedVerifiedFactorOutput
set_option linter.hashCommand false in
#print axioms ReachedVerifiedFactorOutput.finish_project
set_option linter.hashCommand false in
#print axioms ReachedVerifiedFactorOutput.finish_read
set_option linter.hashCommand false in
#print axioms ReachedVerifiedFactorOutput.finish_exact
set_option linter.hashCommand false in
#print axioms ReachedVerifiedFactorOutput.execute_project
