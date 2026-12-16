module

public import ReachedPrivatePlan
public import ReachedProductMeanDraft

@[expose] public section

/-! Astra 6.2. Replaying the mixed private/public plan on fixed accepted
classes and fixed numerical slot replies gives the original literal
chronological run on the identical class prefix. -/
noncomputable section
namespace ReachedPrivatePlanAgreement
open ReachedPrivatePlan AdaptiveClassDraw FairStoppedSuffix FairStoppedSuffix.Reader
open PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver PrivateWordProduct
open KalaiClassLaw KalaiCompositeRow LiteralReachedArchive
open MainPrivateStoppedDriver (keep)
open scoped Classical BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def fixed {α : Type} : {n : ℕ} → Plan α n → (Fin n→α) → Reader Bool
  | _, .stop v, _ => .done v
  | _, .flip l r, t => .draw (fixed l t) (fixed r t)
  | _, .ask f, t => fixed (f (t 0)) (fun i=>t i.succ)

private theorem at_terminal {α : Type} (n : ℕ) (r : Reader Bool) (t : Fin n→α) :
    fixed (terminal n r) t=r := by
  induction r <;> simp_all [terminal,publicRead,fixed]

private theorem at_public {α β : Type} {n : ℕ} (r : Reader β) (k : β→Plan α n) (t : Fin n→α) :
    fixed (publicRead r k) t=r.bind (fun x=>fixed (k x) t) := by
  induction r <;> simp_all [publicRead,fixed,Reader.bind]

theorem body_same {N : ℕ} [NeZero N] (screen : PrivateSinglePass.Reply N Records)
    (caps : Caps) (I : PairCode) (n b : ℕ) (used : Counts)
    (endAt : ReachedPublicCursor.Private N→Reader Bool) (t : Fin n→Reduced N) (tail : List PairCode) :
    fixed (body (fun i c a=>.done (screen i c a)) caps I n b used endAt) t =
      endAt (PrivateSinglePass.body PrivateCompletedTape.read screen caps I n b used
        (List.ofFn (fun i=>PairCode.ofAccepted (t i))++tail)).1 := by
  induction n generalizing b used endAt with
  | zero =>
    by_cases done_ : caps.rows≤used.rows <;>
      simp only [ReachedPrivatePlan.body,PrivateSinglePass.body,done_,if_true,if_false,at_terminal]
  | succ n ih =>
    by_cases done_ : caps.rows≤used.rows
    · simp only [ReachedPrivatePlan.body,PrivateSinglePass.body,done_,if_true,at_terminal]
    · simp only [ReachedPrivatePlan.body,PrivateSinglePass.body,done_,if_false,fixed,List.ofFn_succ,List.cons_append,
        PrivateCompletedTape.read]
      cases _h : step N I (.ofAccepted (t 0)) with
      | factor d => exact at_terminal _ _ _
      | accepted row =>
        simp only [at_public,Reader.bind]
        cases _reply : screen b used row.endpoint.a with
        | discarded c => exact ih (b+1) c _ (fun i=>t i.succ)
        | retained c ws => exact ih (b+1) c _ (fun i=>t i.succ)
        | halted reason => exact at_terminal _ _ _

theorem finish_same {N raw k : ℕ} [NeZero N] (what : ReachedPublicCursor.Private N)
    (afterRows : NativePhysicalPrepared.Returned raw→ReachedPublicCursor.Public N k) (shared : ℕ) :
    finish (fun rows=>.done (afterRows rows)) shared what =
      .done (LiteralFusedFinish.finish shared what afterRows).isSome := by
  cases what with
  | factor | exhausted => rfl
  | returned obs kept result scalars =>
    cases result with
    | factor | exhaustion | invalidNorm => rfl
    | rows =>
      cases h : LiteralReachedArchive.readSlots (raw:=raw) kept with
      | none => simp only [finish,LiteralFusedFinish.finish,h,Option.isSome_none]
      | some rows =>
        cases r : afterRows rows <;> simp [finish,LiteralFusedFinish.finish,h,r,Reader.bind]

theorem same {N raw k : ℕ} [NeZero N]
    (screen : PrivateSinglePass.Reply N Records) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw→ReachedPublicCursor.Public N k)
    (t : Fin (raw+1)→Reduced N) (tail : List PairCode) :
    fixed (plan (fun i c a=>.done (screen i c a)) caps (fun rows=>.done (afterRows rows))) t =
      .done (LiteralFusedFinish.run PrivateCompletedTape.read screen caps
        (List.ofFn (fun i=>PairCode.ofAccepted (t i))++tail) afterRows).1.isSome := by
  simp only [plan,fixed,LiteralFusedFinish.run,LiteralFusedFinish.capture,List.ofFn_succ,
    List.cons_append,PrivateCompletedTape.read]
  cases _h : guard N (PairCode.ofAccepted (t 0)).a with
  | some d => rw [at_terminal,finish_same]
  | none => rw [body_same,finish_same]

end ReachedPrivatePlanAgreement
set_option linter.hashCommand false in
#print axioms ReachedPrivatePlanAgreement.same
