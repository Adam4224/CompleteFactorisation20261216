module

public import Batteries.Tactic.OpenPrivate
public import BitScreenTraffic
public import ReachedVerifiedFactorOutput
public import ReachedNativePrivateArchive

@[expose] public section

/-! Astra 6.2. The five screen quotas belong to the whole private
epoch. A final incomplete slot is charged before the cursor stops. -/
noncomputable section
namespace BitPrivateScreenEpoch
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological
open PrivateChronologicalLinear MainPrivateScreenScan MainPrivateStoppedDriver
open PrivateWordProduct ReachedVerifiedFactorOutput
open MainPrivateStoppedDriver (keep)
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {N : ℕ} [NeZero N]
abbrev Measure (N : ℕ) :=
  ℕ → Counts → ℕ → List Bool → BitScreenTraffic.Receipt (SlotReply N Records)

def reserve (caps : Caps) (used : Counts) (p : Fin 5 → ℕ) : ℕ :=
  ∑i : Fin 5,(caps.visits i-used.visits i)*p i

def Fits (caps : Caps) (used : Counts) := ∀i,used.visits i≤caps.visits i

structure Sound (caps : Caps) (p : Fin 5 → ℕ) (measure : Measure N) : Prop where
  paid : ∀ b c a w, Fits caps c → 
    (measure b c a w).bits≤∑i : Fin 5,(measure b c a w).uses i*p i
  within : ∀ b c a w, Fits caps c → 
    ∀i,c.visits i+(measure b c a w).uses i≤caps.visits i
  commit : ∀ b c a w v, ((measure b c a w).result.bind
    (fun z=>BitScreenTraffic.slotVisits z.1))=some v → 
    ∀i,v i=c.visits i+(measure b c a w).uses i

theorem one {caps : Caps} {p : Fin 5 → ℕ} {measure : Measure N}
    (h : Sound caps p measure) (b : ℕ) (c : Counts) (a : ℕ) (w : List Bool)
    (fit : Fits caps c) :
    (measure b c a w).bits≤reserve caps c p := by
  refine (h.paid b c a w fit).trans (Finset.sum_le_sum ?_)
  intro i _
  have hi := h.within b c a w fit i
  exact Nat.mul_le_mul_right _ (by omega)

theorem continueSlot {caps : Caps} {p : Fin 5 → ℕ} {measure : Measure N}
    (h : Sound caps p measure) (b : ℕ) (c : Counts) (a : ℕ) (w : List Bool)
    (fit : Fits caps c) (next : Counts)
    (seen : ((measure b c a w).result.bind (fun z=>BitScreenTraffic.slotVisits z.1))=some next.visits) :
    Fits caps next ∧ (measure b c a w).bits+reserve caps next p≤reserve caps c p := by
  have updated := h.commit b c a w _ seen
  have within := h.within b c a w fit
  refine ⟨fun i=>(updated i).trans_le (within i),?_⟩
  refine (Nat.add_le_add_right (h.paid b c a w fit) _).trans_eq ?_
  unfold reserve
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Nat.add_mul]
  exact congrArg (·*p i) (by have hi := within i; have ui := updated i; omega)

structure Charge (N : ℕ) where
  result : Option (SlotReply N Records × List Bool)
  work : ℕ

abbrev Meter (N : ℕ) := ℕ → Counts → ℕ → List Bool → Charge N

def screenMeter (measure : Measure N) : Meter N := fun b c a w=>
  let s := measure b c a w
  ⟨s.result,s.bits⟩

def nextCounts : SlotReply N Records → Option Counts
  | .discarded c | .retained c _ => some c
  | .halted _ => none

/-- Local accounting can use any remaining allowance and state invariant. -/
structure Conserves (meter : Meter N) (valid : Counts → Prop) (remaining : Counts → ℕ) : Prop where
  stop : ∀ b c a w, valid c → (meter b c a w).work≤remaining c
  advance : ∀ b c a w reply tail next, valid c → (meter b c a w).result=some (reply,tail) →
    nextCounts reply=some next → valid next ∧ (meter b c a w).work+remaining next≤remaining c

theorem screen_conserves {caps : Caps} {p : Fin 5 → ℕ} {measure : Measure N}
    (h : Sound caps p measure) :
    Conserves (screenMeter measure) (Fits caps) (fun c=>reserve caps c p) where
  stop := one h
  advance b c a w reply tail next fit result step := by
    apply continueSlot h b c a w fit next
    change (measure b c a w).result=some (reply,tail) at result
    rw [result]
    cases reply with
    | discarded c => exact congrArg (fun x=>some x.visits) (Option.some.inj step)
    | retained c row => exact congrArg (fun x=>some x.visits) (Option.some.inj step)
    | halted reason => cases step

abbrev Deliver (N : ℕ) [NeZero N] := ReachedPublicCursor.Private N → Reader (Option (Factor N))
abbrev Result (N : ℕ) := (Option (Factor N) × List Bool) × ℕ

abbrev Finalizer (A : Type) (N : ℕ) := ℕ → A → Cursor (Option (Factor N))

def referenceEnd (draw : Cursor (Option (Reduced N))) : Finalizer (Reader (Option (Factor N))) N :=
  fun n r=>OutputPlan.run none draw (terminal n r)

def finalValue {A : Type} (endPhase : Finalizer A N) (n : ℕ) (action : A)
    (w : List Bool) : Result N := (endPhase n action w,0)

def addBill (q : ℕ) (r : Result N) : Result N := (r.1,q+r.2)

def run {A : Type} (endPhase : Finalizer A N) (draw : Cursor (Option (Reduced N))) (measure : Meter N) (caps : Caps) (I : PairCode) :
    ℕ → ℕ → Counts → (ReachedPublicCursor.Private N → A) → List Bool → Result N
  | 0,_,used,deliver,w => finalValue endPhase 0 (if caps.rows≤used.rows then
      deliver (.returned [] [] .rows []) else deliver (.returned [] [] (.exhaustion .raw) [])) w
  | n+1,b,used,deliver,w =>
    if caps.rows≤used.rows then finalValue endPhase (n+1) (deliver (.returned [] [] .rows [])) w else
    match draw w with
    | (none,rest) => ((none,rest),0)
    | (some t,rest) =>
      match step N I (.ofAccepted t) with
      | .factor d => finalValue endPhase n (deliver (.factor d [b])) rest
      | .accepted row =>
        let slot := measure b used row.endpoint.a rest
        addBill slot.work (match slot.result with
        | none => ((none,[]),0)
        | some (reply,tail) =>
          let more := fun out=>deliver (prepend b (fun _=>keep reply) row out)
          match reply with
          | .discarded c | .retained c _ => run endPhase draw measure caps I n (b+1) c more tail
          | .halted r => finalValue endPhase n (more (.returned [] [] r [])) tail)

/-- Replace the terminal continuation by a direct cursor on the
reached word. Both the public result and the charged path are preserved. -/
theorem replace_end {A B : Type} (left : Finalizer A N) (right : Finalizer B N)
    (draw : Cursor (Option (Reduced N))) (meter : Meter N) (caps : Caps) (I : PairCode)
    (n b : ℕ) (used : Counts) (l : ReachedPublicCursor.Private N → A)
    (r : ReachedPublicCursor.Private N → B) (w : List Bool)
    (same : ∀ h o bits,left h (l o) bits=right h (r o) bits) :
    run left draw meter caps I n b used l w=run right draw meter caps I n b used r w := by
  induction n generalizing b used l r w with
  | zero =>
    simp only [run]
    split <;> exact congrArg (fun v=>(v,0)) (same _ _ _)
  | succ n ih =>
    simp only [run]
    split
    · exact congrArg (fun v=>(v,0)) (same _ _ _)
    · rcases got : draw w with ⟨read,rest⟩
      cases read with
      | none => rfl
      | some t =>
        simp only
        cases step N I (.ofAccepted t) with
        | factor d => exact congrArg (fun v=>(v,0)) (same _ _ _)
        | accepted row =>
          simp only
          apply congrArg (addBill _)
          cases (meter b used row.endpoint.a rest).result with
          | none => rfl
          | some pair =>
            obtain ⟨reply,tail⟩ := pair
            cases reply with
            | discarded c => exact ih _ _ _ _ _ (fun h o bits=>same h _ bits)
            | retained c v => exact ih _ _ _ _ _ (fun h o bits=>same h _ bits)
            | halted why => exact congrArg (fun v=>(v,0)) (same _ _ _)

private theorem read_public {α β γ : Type} {n : ℕ} (failure : γ) (draw : Cursor (Option α))
    (r : Reader β) (k : β → OutputPlan α γ n) (w : List Bool) :
    OutputPlan.run failure draw (publicRead r k) w=
      (match r.read w with | none=>(failure,[]) | some (v,t)=>OutputPlan.run failure draw (k v) t) := by
  induction r generalizing w with
  | done x => rfl
  | draw l r hl hr =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> first | exact hl w | exact hr w

theorem run_exact (draw : Cursor (Option (Reduced N))) (measure : Meter N)
    (screen : ReachedPrivatePlan.Screen N) (exactRead : ∀ b c a w,(measure b c a w).result=(screen b c a).read w)
    (caps : Caps) (I : PairCode) (n b : ℕ) (used : Counts) (deliver : Deliver N) (w : List Bool) :
    (run (referenceEnd draw) draw measure caps I n b used deliver w).1=
      OutputPlan.run none draw (body screen caps I n b used deliver) w := by
  induction n generalizing b used deliver w with
  | zero => rfl
  | succ n ih =>
    by_cases doneRows : caps.rows≤used.rows
    · simp only [run,ReachedVerifiedFactorOutput.body,if_pos doneRows,finalValue,referenceEnd]
    · rcases got : draw w with ⟨read,rest⟩
      simp only [run,ReachedVerifiedFactorOutput.body,if_neg doneRows,OutputPlan.run,chain,got]
      cases read with
      | none => rfl
      | some t =>
        simp only [Option.elim]
        cases step N I (.ofAccepted t) with
        | factor d => rfl
        | accepted row =>
          simp only [addBill]
          rw [read_public,←exactRead]
          cases (measure b used row.endpoint.a rest).result with
          | none => rfl
          | some pair =>
            obtain ⟨reply,tail⟩ := pair
            cases reply <;> first | rfl | apply ih

theorem run_paid {A : Type} (endPhase : Finalizer A N) (draw : Cursor (Option (Reduced N))) {measure : Meter N} {caps : Caps}
    {valid : Counts → Prop} {remaining : Counts → ℕ} (h : Conserves measure valid remaining) (I : PairCode) (n b : ℕ) (used : Counts)
    (deliver : ReachedPublicCursor.Private N → A) (w : List Bool) (fit : valid used) :
    (run endPhase draw measure caps I n b used deliver w).2≤remaining used := by
  induction n generalizing b used deliver w with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [run]
    split
    · exact Nat.zero_le _
    · rcases got : draw w with ⟨read,rest⟩
      cases read with
      | none => exact Nat.zero_le _
      | some t =>
        simp only
        cases step N I (.ofAccepted t) with
        | factor d => exact Nat.zero_le _
        | accepted row =>
          simp only [addBill]
          have localBill := h.stop b used row.endpoint.a rest fit
          cases replyEq : (measure b used row.endpoint.a rest).result with
          | none => exact (Nat.add_zero _).le.trans localBill
          | some pair =>
            obtain ⟨reply,tail⟩ := pair
            cases reply with
            | halted r => exact (Nat.add_zero _).le.trans localBill
            | discarded c =>
              obtain ⟨fc,net⟩ := h.advance b used row.endpoint.a rest _ tail c fit replyEq rfl
              exact (Nat.add_le_add_left (ih (b+1) c _ tail fc) _).trans net
            | retained c record =>
              obtain ⟨fc,net⟩ := h.advance b used row.endpoint.a rest _ tail c fit replyEq rfl
              exact (Nat.add_le_add_left (ih (b+1) c _ tail fc) _).trans net

def direct {raw : ℕ} (draw : Cursor (Option (Reduced N))) (measure : Meter N) (caps : Caps)
    (finishRun : ℕ → ReachedPublicCursor.Private N → Cursor (Option (Factor N))) (w : List Bool) : Result N :=
  match draw w with
  | (none,rest) => ((none,rest),0)
  | (some t,rest) =>
    let I := PairCode.ofAccepted t
    match guard N I.a with
    | some d => (finishRun I.a (.factor d []) rest,0)
    | none => run (fun _ k=>k) draw measure caps I raw 0 zeroCounts (finishRun I.a) rest

def epoch {raw pub : ℕ} (draw : Cursor (Option (Reduced N))) (measure : Meter N) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub))
    (w : List Bool) : Result N :=
  match draw w with
  | (none,rest) => ((none,rest),0)
  | (some t,rest) =>
    let I := PairCode.ofAccepted t
    match guard N I.a with
    | some d => finalValue (referenceEnd draw) raw (finish afterRows I.a (.factor d [])) rest
    | none => run (referenceEnd draw) draw measure caps I raw 0 zeroCounts (finish afterRows I.a) rest

theorem direct_eq {raw pub : ℕ} (draw : Cursor (Option (Reduced N))) (measure : Meter N) (caps : Caps)
    (finishRun : ℕ → ReachedPublicCursor.Private N → Cursor (Option (Factor N)))
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub))
    (w : List Bool) (same : ∀ s o bits,finishRun s o bits=
      ((finish afterRows s o).read bits).getD (none,[])) :
    direct (raw:=raw) draw measure caps finishRun w=epoch draw measure caps afterRows w := by
  have end_eq (h s : ℕ) (o : ReachedPublicCursor.Private N) (bits : List Bool) :
      finishRun s o bits=referenceEnd draw h (finish afterRows s o) bits := by
    rw [same s o bits,referenceEnd,terminal,read_public]
    cases (finish afterRows s o).read bits with
    | none => rfl
    | some x => cases x; rfl
  rcases got : draw w with ⟨read,rest⟩
  simp only [direct,epoch,got]
  cases read with
  | none => rfl
  | some t =>
    simp only
    cases guard N (PairCode.ofAccepted t).a with
    | some d => exact congrArg (fun v=>(v,0)) (end_eq raw _ _ _)
    | none => exact replace_end _ _ _ _ _ _ _ _ _ _ _ _ (fun h o bits=>end_eq h _ o bits)

theorem epoch_budget {raw pub : ℕ} (draw : Cursor (Option (Reduced N))) {measure : Meter N}
    (screen : ReachedPrivatePlan.Screen N) (exactRead : ∀ b c a w,(measure b c a w).result=(screen b c a).read w)
    (caps : Caps) {valid : Counts → Prop} {remaining : Counts → ℕ}
    (h : Conserves measure valid remaining) (start : valid zeroCounts)
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub))
    (w : List Bool) :
    (epoch draw measure caps afterRows w).1=ReachedVerifiedFactorOutput.execute draw screen caps afterRows w ∧
    (epoch draw measure caps afterRows w).2≤remaining zeroCounts := by
  rcases got : draw w with ⟨read,rest⟩
  simp only [epoch,ReachedVerifiedFactorOutput.execute,plan,OutputPlan.run,chain,got]
  cases read with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some t =>
    simp only [Option.elim]
    cases guard N (PairCode.ofAccepted t).a with
    | some d => exact ⟨rfl,Nat.zero_le _⟩
    | none =>
      exact ⟨run_exact draw measure screen exactRead _ _ _ _ _ _ _,
        run_paid (referenceEnd draw) draw h (PairCode.ofAccepted t) raw 0 zeroCounts (finish afterRows _) rest start⟩

def native {k n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) (caps : Caps) :
    Measure N := fun _ used a w=>BitScreenTraffic.actual (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps used a w

theorem native_sound {k n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) (caps : Caps) :
    Sound caps (BitScreenTraffic.price k N) (native (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps) where
  paid _ c a w h := (BitScreenTraffic.actual_bounds (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps c a w h).1
  within _ c a w h := (BitScreenTraffic.actual_bounds (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps c a w h).2
  commit _ c a w v seen := BitScreenTraffic.actual_commits (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps c a w v seen

theorem native_epoch {k n Q r raw pub : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) (caps : Caps)
    (draw : Cursor (Option (Reduced N)))
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub))
    (w : List Bool) :
    let result := epoch draw (screenMeter (native (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d caps)) caps afterRows w
    result.1=ReachedVerifiedFactorOutput.execute draw (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps) caps afterRows w ∧
    result.2≤∑i : Fin 5,caps.visits i*BitScreenTraffic.price k N i :=
  by
    simpa only [reserve,zeroCounts,Nat.sub_zero] using
      epoch_budget (measure:=screenMeter (native (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d caps))
        draw (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps)
        (fun _ c a word=>BitScreenTraffic.actual_exact (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps c a word)
        caps (screen_conserves (native_sound rh grh f xs bad C d caps)) (fun _=>Nat.zero_le _) afterRows w

open Filter IntegerInputScales

theorem cap_price {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop, ∀ columns : ℕ,
    ((∑i : Fin 5,(LatePrivateCutoffs.caps k N columns).visits i*BitScreenTraffic.price k N i : ℕ):ℝ)
      ≤Real.exp ((PrintedScheduleCoefficient.pivot k-1/2000)*H N) := by
  filter_upwards [BitScreenPrice.aggregate late 24 (by norm_num) 9,eventually_gt_atTop (0:ℕ)] with N total pos
  intro columns
  let visits := (LatePrivateCutoffs.caps k N columns).visits
  push_cast
  calc
    _ ≤ ∑i : Fin 5,(visits i:ℝ)*(24*((N.size:ℝ)+1)^9*BitScreenPrice.stages k N i) :=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (BitScreenTraffic.price_stage pos i) (Nat.cast_nonneg _))
    _ = 24*((N.size:ℝ)+1)^9*(∑i : Fin 5,(visits i:ℝ)*BitScreenPrice.stages k N i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := total columns visits (fun _=>le_rfl)

theorem actual_price {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ n Q r raw pub columns : ℕ,
    ∀ f : FieldIncidences.Form (n+2), ∀ (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ),
    ∀ draw : Cursor (Option (Reduced N)),
    ∀ afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub), ∀ w : List Bool,
    let caps := LatePrivateCutoffs.caps k N columns
    let result := epoch draw (screenMeter (native (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d caps)) caps afterRows w
    result.1=ReachedVerifiedFactorOutput.execute draw (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps) caps afterRows w ∧
    (result.2:ℝ)≤Real.exp ((PrintedScheduleCoefficient.pivot k-1/2000)*H N) := by
  filter_upwards [cap_price late] with N budget
  intro inst n Q r raw pub columns f xs bad C d draw afterRows w
  let caps := LatePrivateCutoffs.caps k N columns
  have metered := native_epoch (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d caps draw afterRows w
  exact ⟨metered.1,(Nat.cast_le.mpr metered.2).trans (budget columns)⟩

end BitPrivateScreenEpoch
