module

public import BitTapeVerifyCollect
public import BitTapeValidatePhase

@[expose] public section

/-! Finish the heap output transcript with a retained input and a decoded
status cell. The raw transcript and all scratch tapes are empty at exit. -/
namespace BitTape.Verify.Finish
open BitXHeap (verify encode value)

abbrev Stack := Option Verify.Stack

def store (x raw d status : List Cell) : Store Stack Cell
  | none => raw
  | some t => Verify.setup x d status t

def collectPorts : Ports Collect.Stack Stack where
  slot
    | .x => some .x
    | .raw => none
    | .d => some .d
    | .xBack => some .xBack
    | .dBack => some .dBack
  owner
    | none => some .raw
    | some .x => some .x
    | some .d => some .d
    | some .xBack => some .xBack
    | some .dBack => some .dBack
    | _ => none
  own i := by cases i <;> rfl
  unique j := by rcases j with _|j <;> first | (intro i h; cases h; rfl) | (cases j <;> intro i h <;> cases h <;> rfl)

def verifyPorts : Ports Verify.Stack Stack where
  slot := some
  owner := id
  own _ := rfl
  unique _ _ h := h.symm

inductive PC where
  | collect (q : Collect.PC)
  | verify (q : Verify.PC)
  | reject
  | check
  | erase
  | done
  deriving Fintype, DecidableEq

def start : PC := .collect .scan

def afterCollect (bad : Bool) : PC := if bad then .reject else .verify Verify.start

def collectRoute : Collect.PC → Option PC
  | .done bad => some (afterCollect bad)
  | _ => none

def verifyRoute : Verify.PC → Option PC
  | .done => some .check
  | _ => none

def rule : Rule Stack Cell PC
  | .collect q, v => Validate.phase (collectPorts.wire Collect.rule) .collect collectRoute q v
  | .verify q, v => Validate.phase (verifyPorts.wire Verify.rule) .verify verifyRoute q v
  | .reject, _ => (.done, fun i => if i = some .status then .push (.bit false) else .stay)
  | .check, v => (if v (some .status) = some (.bit true) then .done else .erase, fun _ => .stay)
  | .erase, v =>
    if (v (some .d)).isSome then (.erase, fun i => if i = some .d then .pop else .stay)
    else (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def candidate (x rev : List Bool) : List Cell :=
  match finishValue x rev with
  | some d => bits (encode x.length d)
  | none => []

theorem candidate_eq (x rev : List Bool) :
    candidate x rev =
      if rev.length ≤ x.length then if verify x (padded x.length rev) then bits (padded x.length rev) else []
      else [] := by
  rw [candidate,finish_eq]
  by_cases fit : rev.length ≤ x.length
  · by_cases ok : verify x (padded x.length rev) = true
    · have h := BitXHeap.encode_value (padded x.length rev)
      rw [padded_length] at h
      simp only [fit,ite_true,ok,h]
    · simp only [fit,ite_true,ok,Bool.false_eq_true,ite_false]
  · simp only [fit,ite_false]

def price (n r : ℕ) : ℕ := Verify.price n+3*n+r+7

private theorem collect (x rev : List Bool) :
    Runs rule start (store (bits x) (bits rev) [] []) (afterCollect (Collect.oversize x rev))
      (store (bits x) [] (Collect.kept x rev) []) (Collect.price x.length rev.length+1) := by
  have placed (a b c : List Cell) : collectPorts.put (fun _ => []) (Collect.prep a b c) = store a b c [] := by
    funext i
    rcases i with _|i
    · rfl
    · cases i <;> rfl
  have run := (Collect.runs x rev).wire collectPorts (fun _ => [])
  rw [placed,placed] at run
  have mounted q v : rule (.collect q) v =
      Validate.phase (collectPorts.wire Collect.rule) .collect collectRoute q v := rfl
  have stops q next : collectRoute q = some next → Stopped (collectPorts.wire Collect.rule) q := by
    cases q with
    | done bad => intro _; exact collectPorts.stopped (Collect.stopped bad)
    | _ => intro h; cases h
  exact (Validate.lift_run mounted stops run).trans
    (Validate.jump mounted (q:=.done (Collect.oversize x rev)) rfl _)

private theorem test (x d : List Bool) (width : x.length=d.length) :
    Runs rule (.verify Verify.start) (store (bits x) [] (bits d) []) .check
      (store (bits x) [] (bits d) [.bit (verify x d)]) (Verify.price x.length+1) := by
  have place (a b s : List Cell) : verifyPorts.put (fun _ => []) (Verify.setup a b s) = store a [] b s := by
    funext i
    cases i <;> rfl
  have run := (Verify.runs x d width).wire verifyPorts (fun _ => [])
  rw [place,place] at run
  have mounted q v : rule (.verify q) v =
      Validate.phase (verifyPorts.wire Verify.rule) .verify verifyRoute q v := rfl
  have stops q next : verifyRoute q = some next → Stopped (verifyPorts.wire Verify.rule) q := by
    cases q <;> intro h <;> first | exact verifyPorts.stopped Verify.stopped | cases h
  exact (Validate.lift_run mounted stops run).trans (Validate.jump mounted (q:=.done) rfl _)

private theorem erase (x d : List Cell) :
    Runs rule .erase (store x [] d [.bit false]) .done (store x [] [] [.bit false]) (d.length+1) := by
  induction d with
  | nil => exact Runs.one rfl (fun _ => rfl)
  | cons b d ih =>
    have step : Runs rule .erase (store x [] (b :: d) [.bit false]) .erase (store x [] d [.bit false]) 1 :=
      Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
    exact (step.trans ih).mono (by simp; omega)

private theorem publish (x d : List Cell) (ok : Bool) :
    Runs rule .check (store x [] d [.bit ok]) .done
      (store x [] (if ok then d else []) [.bit ok]) (d.length+2) := by
  cases ok with
  | false =>
    have step : Runs rule .check (store x [] d [.bit false]) .erase (store x [] d [.bit false]) 1 :=
      Runs.one rfl (fun _ => rfl)
    exact (step.trans (erase x d)).mono (by omega)
  | true =>
    have step : Runs rule .check (store x [] d [.bit true]) .done (store x [] d [.bit true]) 1 :=
      Runs.one rfl (fun _ => rfl)
    exact step.mono (by omega)

theorem runs (x rev : List Bool) :
    Runs rule start (store (bits x) (bits rev) [] []) .done
      (store (bits x) [] (candidate x rev) [.bit (finishValue x rev).isSome]) (price x.length rev.length) := by
  have load := collect x rev
  rw [candidate_eq,finish_eq]
  by_cases fit : rev.length ≤ x.length
  · have bad : ¬x.length < rev.length := by omega
    simp only [Collect.oversize,bad,decide_false,afterCollect,Collect.kept,Bool.false_eq_true,
      ite_false] at load
    let d := padded x.length rev
    have t := test x d (padded_length x.length rev).symm
    have emit := publish (bits x) (bits d) (verify x d)
    rw [bits_length,show d.length=x.length from padded_length _ _] at emit
    have h := (load.trans t).trans emit
    have status : (if verify x d then some (value d) else none).isSome = verify x d := by
      cases verify x d <;> rfl
    simp only [fit,ite_true,← show d = padded x.length rev from rfl,status]
    exact h.mono (by unfold price Collect.price; omega)
  · have bad : x.length < rev.length := by omega
    simp only [Collect.oversize,bad,decide_true,afterCollect,Collect.kept,ite_true] at load
    have reject : Runs rule .reject (store (bits x) [] [] []) .done
        (store (bits x) [] [] [.bit false]) 1 :=
      Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
    simp only [fit,ite_false,Option.isSome_none]
    exact (load.trans reject).mono (by unfold price Collect.price; omega)

inductive Port where
  | x
  | raw
  | d
  | status
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.raw,.d,.status}
  complete i := by cases i <;> simp

def portStore (x raw d status : List Cell) : Store Port Cell
  | .x => x
  | .raw => raw
  | .d => d
  | .status => status

def link : Link Stack Port where
  toSlot
    | none => some .raw
    | some .x => some .x
    | some .d => some .d
    | some .status => some .status
    | _ => none
  fromSlot
    | .x => some (some .x)
    | .raw => some none
    | .d => some (some .d)
    | .status => some (some .status)
  forward := by
    rintro (_|i) j h
    · cases h; rfl
    · cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block : Block Port := link.call rule start .done stopped

theorem exec (x rev : List Bool) :
    block.Exec (portStore (bits x) (bits rev) [] [])
      (portStore (bits x) [] (candidate x rev) [.bit (finishValue x rev).isSome])
      (price x.length rev.length) := by
  apply link.invoke stopped (runs x rev)
  · rintro (_|i) <;> first | rfl | (cases i <;> rfl)
  · rintro (_|i) <;> first | rfl | (cases i <;> rfl)
  · intro i h; cases i <;> cases h

theorem paid (x rev : List Bool) :
    block.Paid (portStore (bits x) (bits rev) [] [])
      (portStore (bits x) [] (candidate x rev) [.bit (finishValue x rev).isSome])
      (2*price x.length rev.length) :=
  (exec x rev).paid

theorem price_le (n r : ℕ) : price n r ≤ 12*(n+1)^2+r := by
  have h := Verify.price_le n
  unfold price
  ring_nf at h ⊢
  omega

end BitTape.Verify.Finish
#print axioms BitTape.Verify.Finish.paid
