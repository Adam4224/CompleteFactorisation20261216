module

public import ReachedPrivatePlanMean
import all ReachedPrivatePlanAgreement

@[expose] public section

/-! Astra 6.2. Integrate each fresh private class and its public slot at
the depth actually reached. A logical pair array is used only in the
proof and does not require precomputing the public slot's outcomes. -/
noncomputable section
namespace ReachedClassSlotPairs
open FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw ReachedProductMeanDraft
open ReachedPrivatePlan ReachedPrivatePlanAgreement
open PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver KalaiClassLaw KalaiCompositeRow PrivateWordProduct
open MainPrivateStoppedDriver (keep)
open scoped Classical BigOperators
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

abbrev Local (N : ℕ) (C : Type) := ℕ → Counts → ℕ → C → SlotReply N Records
variable {N : ℕ} {C : Type}

def paired (localSlot : Local N C) (caps : Caps) (I : PairCode) :
    (n : ℕ) → ℕ → Counts → (ReachedPublicCursor.Private N → Reader Bool) →
      Plan (Reduced N × C) n
  | 0,_,c,endAt => terminal 0 (if caps.rows≤c.rows
      then endAt (.returned [] [] .rows []) else endAt (.returned [] [] (.exhaustion .raw) []))
  | n+1,b,used,endAt =>
    if caps.rows≤used.rows then terminal (n+1) (endAt (.returned [] [] .rows [])) else
    .ask fun z =>
      match step N I (.ofAccepted z.1) with
      | .factor d => terminal n (endAt (.factor d [b]))
      | .accepted row =>
        let answer := localSlot b used row.endpoint.a z.2
        let more := fun out => endAt (prepend b (fun _=>keep answer) row out)
        match answer with
        | .discarded c | .retained c _ => paired localSlot caps I n (b+1) c more
        | .halted r => terminal n (more (.returned [] [] r []))

private theorem terminal_mean {A : Type} [Fintype A] (n : ℕ) (r : Reader Bool) :
    ideal (terminal (α:=A) n r) = r.mean score := public_mean _ _

section Average
variable [Fintype C] [Nonempty C] (readSlot : Screen N) (slot : Local N C)
variable (law : ∀ b used a (w : SlotReply N Records → ℝ), (readSlot b used a).mean w =
  avg (fun z : C=>w (slot b used a z)))

include law in
theorem body_mean (caps : Caps) (I : PairCode) (n b : ℕ) (used : Counts)
    (endAt : ReachedPublicCursor.Private N → Reader Bool) :
    ideal (ReachedPrivatePlan.body readSlot caps I n b used endAt) =
      ideal (paired slot caps I n b used endAt) := by
  induction n generalizing b used endAt with
  | zero => simp only [ReachedPrivatePlan.body,paired,terminal_mean]
  | succ n ih =>
    by_cases done_ : caps.rows≤used.rows
    · simp only [ReachedPrivatePlan.body,paired,if_pos done_,terminal_mean]
    · simp only [ReachedPrivatePlan.body,paired,if_neg done_]
      change avg _ = avg _
      rw [avg_prod (fun x z => ideal (match step N I (.ofAccepted x) with
        | .factor d => terminal (α:=Reduced N×C) n (endAt (.factor d [b]))
        | .accepted row =>
          let ans := slot b used row.endpoint.a z
          let more := fun out => endAt (prepend b (fun _=>keep ans) row out)
          match ans with
          | .discarded c | .retained c _ => paired slot caps I n (b+1) c more
          | .halted r => terminal n (more (.returned [] [] r []))))]
      apply congrArg avg
      funext x
      cases hx : step N I (.ofAccepted x) with
      | factor d =>
        simp only [hx,terminal_mean,avg_const]
      | accepted row =>
        simp only [hx,public_mean,law]
        apply congrArg avg
        funext z
        cases hz : slot b used row.endpoint.a z with
        | discarded | retained => simp only [hz]; apply ih
        | halted r => simp only [hz,terminal_mean]

end Average

def together {raw k : ℕ} [NeZero N] (slot : Local N C) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k)) :
    Plan (Reduced N × C) (raw+1) :=
  .ask fun z =>
    let I:=PairCode.ofAccepted z.1
    match guard N I.a with
    | some d => terminal raw (finish afterRows I.a (.factor d []))
    | none => paired slot caps I raw 0 zeroCounts (finish afterRows I.a)

theorem together_mean {raw k : ℕ} [NeZero N] [Fintype C] [Nonempty C]
    (readSlot : Screen N) (slot : Local N C)
    (law : ∀ b c a (w : SlotReply N Records → ℝ), (readSlot b c a).mean w =
      avg (fun z : C=>w (slot b c a z))) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k)) :
    ideal (plan readSlot caps afterRows) = ideal (together slot caps afterRows) := by
  unfold plan together
  change avg _ = avg _
  let runOne (x : Reduced N) :=
    let I:=PairCode.ofAccepted x
    ideal (match guard N I.a with
    | some d => terminal (α:=Reduced N × C) raw (finish afterRows I.a (.factor d []))
    | none => paired slot caps I raw 0 zeroCounts (finish afterRows I.a))
  change _ = avg (fun z : Reduced N × C => runOne z.1)
  rw [avg_fst runOne]
  apply congrArg avg
  funext x
  dsimp only [runOne]
  cases h : guard N (PairCode.ofAccepted x).a with
  | some d => simp only [h,terminal_mean]
  | none => simpa only [h] using
      body_mean readSlot slot law caps (PairCode.ofAccepted x) raw 0 zeroCounts _

open private at_terminal from ReachedPrivatePlanAgreement

theorem replay (localSlot : Local N C) (book : ℕ→C) (caps : Caps) (I : PairCode)
    (n b : ℕ) (used : Counts) (endAt : ReachedPublicCursor.Private N→Reader Bool)
    (t : Fin n→Reduced N × C) (tail : List PairCode)
    (address : ∀j : Fin n, book (b+j.val)=(t j).2) :
    fixed (paired localSlot caps I n b used endAt) t =
      endAt (PrivateSinglePass.body PrivateCompletedTape.read (fun i c a=>localSlot i c a (book i))
        caps I n b used ((List.ofFn fun i=>PairCode.ofAccepted (t i).1)++tail)).1 := by
  induction n generalizing b used endAt with
  | zero =>
    by_cases done_ : caps.rows≤used.rows <;>
      simp only [paired,PrivateSinglePass.body,done_,if_true,if_false,at_terminal]
  | succ n ih =>
    by_cases done_ : caps.rows≤used.rows
    · simp only [paired,PrivateSinglePass.body,done_,if_true,at_terminal]
    · have head : book b=(t 0).2 := by simpa using address 0
      have next (i : Fin n) : book (b+1+i.val)=(t i.succ).2 := by
        simpa only [Fin.val_succ,show b+1+i.val=b+(i.val+1) by omega] using address i.succ
      simp only [paired,PrivateSinglePass.body,done_,if_false,fixed,List.ofFn_succ,
        List.cons_append,PrivateCompletedTape.read]
      cases _hx : step N I (.ofAccepted (t 0).1) with
      | factor d => exact at_terminal _ _ _
      | accepted row =>
        rw [head]
        cases _hz : localSlot b used row.endpoint.a (t 0).2 with
        | discarded c => simp only [_hz]; exact ih (b+1) c _ (fun i=>t i.succ) next
        | retained c rows => simp only [_hz]; exact ih (b+1) c _ (fun i=>t i.succ) next
        | halted reason => simp only [_hz]; exact at_terminal _ _ _

theorem first_return {raw k : ℕ} [NeZero N] (slot : Local N C) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw → ReachedPublicCursor.Public N k)
    (t : Fin (raw+1)→Reduced N × C) (book : ℕ→C)
    (address : ∀j : Fin raw, book j.val=(t j.succ).2) :
    fixed (together slot caps (fun rows=>.done (afterRows rows))) t =
      .done (LiteralFusedFinish.run PrivateCompletedTape.read (fun b c a=>slot b c a (book b)) caps
        (List.ofFn fun i=>PairCode.ofAccepted (t i).1) afterRows).1.isSome := by
  simp only [together,fixed,LiteralFusedFinish.run,LiteralFusedFinish.capture,List.ofFn_succ,
    PrivateCompletedTape.read]
  cases _h : guard N (PairCode.ofAccepted (t 0).1).a with
  | some d => rw [at_terminal,finish_same]
  | none =>
    have aligned (j : Fin raw) : book (0+j.val)=(t j.succ).2 := by simpa only [Nat.zero_add] using address j
    have e := replay slot book caps (PairCode.ofAccepted (t 0).1) raw 0 zeroCounts
      (finish (fun rows=>.done (afterRows rows)) (PairCode.ofAccepted (t 0).1).a)
      (fun i=>t i.succ) [] aligned
    rw [List.append_nil] at e
    rw [e,finish_same]

def lookup {raw : ℕ} (fallback : C) (z : Fin raw→C) (b : ℕ) := if h : b<raw then z ⟨b,h⟩ else fallback

theorem captured {raw k : ℕ} [NeZero N] (slot : Local N C) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k))
    (t : Fin (raw+1)→Reduced N × C) :
    let book := lookup (t 0).2 (fun j : Fin raw => (t j.succ).2)
    let cap := LiteralFusedFinish.capture (raw:=raw) PrivateCompletedTape.read (fun i c a=>slot i c a (book i)) caps
      (List.ofFn fun i=>PairCode.ofAccepted (t i).1)
    fixed (together slot caps afterRows) t = finish afterRows cap.1 cap.2.1 := by
  dsimp only
  let book := lookup (t 0).2 (fun j : Fin raw => (t j.succ).2)
  simp only [together,fixed,LiteralFusedFinish.capture,List.ofFn_succ,PrivateCompletedTape.read]
  cases _h : guard N (PairCode.ofAccepted (t 0).1).a with
  | some d => apply at_terminal
  | none =>
    have aligned (j : Fin raw) : book (0+j.val)=(t j.succ).2 := by
      simp only [book,lookup,Nat.zero_add,dif_pos j.isLt]
    have e := replay slot book caps (PairCode.ofAccepted (t 0).1) raw 0 zeroCounts
      (finish afterRows (PairCode.ofAccepted (t 0).1).a) (fun j=>t j.succ) [] aligned
    rw [List.append_nil] at e
    exact e

theorem mixed_mean {raw k : ℕ} [NeZero N] [Nonempty (Reduced N)] [Fintype C] [Nonempty C]
    (readSlot : Screen N) (slot : Local N C)
    (law : ∀ b c a (w : SlotReply N Records → ℝ), (readSlot b c a).mean w =
      avg (fun z : C=>w (slot b c a z))) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k)) :
    ideal (plan readSlot caps afterRows) =
      avg (fun t : Fin (raw+1)→Reduced N × C =>
        let book := lookup (t 0).2 (fun j : Fin raw => (t j.succ).2)
        let cap := LiteralFusedFinish.capture (raw:=raw) PrivateCompletedTape.read (fun i c a=>slot i c a (book i)) caps
          (List.ofFn fun i=>PairCode.ofAccepted (t i).1)
        (finish afterRows cap.1 cap.2.1).mean score) := by
  rw [together_mean readSlot slot law caps afterRows,←ReachedPrivatePlanMean.fixed_mean]
  apply congrArg avg
  funext t
  rw [captured]

end ReachedClassSlotPairs
set_option linter.hashCommand false in
#print axioms ReachedClassSlotPairs.body_mean
