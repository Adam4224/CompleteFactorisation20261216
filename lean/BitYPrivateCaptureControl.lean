module

public import BitYPrivateCaptureData
public import BitPrivateScreenEpoch

@[expose] public section

/-! The private raw controller enters a draw-and-screen slot at most
once. Returning from a child links one chronology item. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (Row step)
open PrivateChronologicalLinear (prepend)
open PrivateWordProduct (Records)
open MainPrivateScreenScan (Caps Counts)
open MainPrivateStoppedDriver (Halt SlotReply)
open FairCursorLaw (Cursor)
open KalaiClassLaw (Reduced)
open MainPrivateStoppedDriver (keep)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev CaptureReply (N : ℕ) := Option (ReachedPublicCursor.Private N) × List Bool

inductive CaptureStep (N : ℕ) where
  | stop : CaptureReply N → CaptureStep N
  | next : Row N → Option Records → Counts → List Bool → CaptureStep N

abbrev CaptureSlot (N : ℕ) := ℕ → Counts → List Bool → CaptureStep N

def captureSlotValue {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N)))
    (screen : BitPrivateDirectDriver.Screen N) (I : PairCode) : CaptureSlot N := fun b used w =>
  match draw w with
  | (none,t) => .stop (none,t)
  | (some q,t) =>
    match step N I (.ofAccepted q) with
    | .factor d => .stop (some (.factor d [b]),t)
    | .accepted row =>
      match screen b used row.endpoint.a t with
      | none => .stop (none,[])
      | some (.discarded c,s) => .next row none c s
      | some (.retained c got,s) => .next row (some got) c s
      | some (.halted why,s) => .stop (some (prepend b (fun _ => none) row (.returned [] [] why [])),s)

def captureDone {N : ℕ} (why : Halt N) (w : List Bool) : CaptureReply N :=
  (some (.returned [] [] why []),w)

def captureWalk {N : ℕ} (rowCap : ℕ) (next : CaptureSlot N) :
    ℕ → ℕ → Counts → List Bool → CaptureReply N
  | 0,_,used,w => captureDone (if rowCap≤used.rows then .rows else .exhaustion .raw) w
  | h+1,b,used,w =>
    if rowCap≤used.rows then captureDone .rows w else
    match next b used w with
    | .stop answer => answer
    | .next row keep c tail => prependReply b keep row (captureWalk rowCap next h (b+1) c tail)

theorem capture_walk_source {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N)))
    (screen : BitPrivateDirectDriver.Screen N) (I : PairCode) (caps : Caps)
    (h b : ℕ) (used : Counts) (w : List Bool) :
    captureWalk caps.rows (captureSlotValue draw screen I) h b used w =
      BitPrivateCapture.body draw screen caps I h b used (fun o t => (some o,t)) w := by
  induction h generalizing b used w with
  | zero =>
    by_cases rows : caps.rows≤used.rows <;> simp only [captureWalk,captureDone,BitPrivateCapture.body,rows,ite_true,ite_false]
  | succ h ih =>
    by_cases rows : caps.rows≤used.rows
    · simp only [captureWalk,captureDone,BitPrivateCapture.body,rows,ite_true]
    · simp only [captureWalk,captureSlotValue,BitPrivateCapture.body,rows,ite_false,BitPrivateDirectDriver.use]
      rcases got : draw w with ⟨v,t⟩
      cases v with
      | none => rfl
      | some q =>
        dsimp only
        cases decision : step N I (.ofAccepted q) with
        | factor d => rfl
        | accepted row =>
          dsimp only
          cases screened : screen b used row.endpoint.a t with
          | none => rfl
          | some o =>
            obtain ⟨reply,last⟩ := o
            have forward (c : Counts) (kept : Option Records) :
                BitPrivateCapture.forward (fun out rest => (some (prepend b (fun _ => kept) row out),rest))
                    (BitPrivateCapture.body draw screen caps I h (b+1) c (fun o s => (some o,s)) last) =
                  BitPrivateCapture.body draw screen caps I h (b+1) c
                    (fun out rest => (some (prepend b (fun _ => kept) row out),rest)) last :=
              BitPrivateCapture.body_forward draw screen caps I h (b+1) c _ _ last
            cases reply with
            | halted why => rfl
            | discarded c =>
              simp only [ih,keep]
              rw [←forward c none]
              cases BitPrivateCapture.body draw screen caps I h (b+1) c (fun o t => (some o,t)) last with
              | mk ans t => cases ans <;> rfl
            | retained c got =>
              simp only [ih,keep]
              rw [←forward c (some got)]
              cases BitPrivateCapture.body draw screen caps I h (b+1) c (fun o t => (some o,t)) last with
              | mk ans t => cases ans <;> rfl

def captureStepTree {N : ℕ} (rows : Records → T) (counts : Counts → T) : CaptureStep N → T
  | .stop r => .pair .nil (captureTape rows r)
  | .next row keep c tail =>
    .pair (.tag 1) (.pair (rowTree row) (.pair (retainedTree rows keep) (.pair (counts c) (.bits tail))))

def controllerSlotInput (counts : Counts → T) (b : ℕ) (c : Counts) (w : List Bool) : T :=
  .pair (num b) (.pair (counts c) (.bits w))

def controllerInput (counts : Counts → T) (h b : ℕ) (c : Counts) (w : List Bool) : T :=
  .pair (num h) (controllerSlotInput counts b c w)

def controllerAfter : T :=
  let old := T.fst .outer
  let h := T.fst old
  let b := T.fst (.snd old)
  let data := T.snd .arg
  let row := T.fst data
  let keep := T.fst (.snd data)
  let c := T.fst (.snd (.snd data))
  let tail := T.snd (.snd (.snd data))
  let loop := T.snd .outer
  let arg := T.mk (.app predCode h) (.mk (.app succCode b) (.mk c tail))
  let finish := T.mk (.literal prependBody) (.mk b (.mk row keep))
  .branch (.fst .arg) data (.app finish (.app loop arg))

def controller : T :=
  let h := T.fst .arg
  let input := T.snd .arg
  let counts := T.fst (.snd input)
  let tape := T.snd (.snd input)
  let found := T.fst (.snd (.snd counts))
  let cap := T.snd .outer
  let done := fun {N : ℕ} (why : Halt N) =>
    T.mk (.literal (.pair (privateTree (fun _ => .nil) (.returned [] [] why [])) .nil)) tape
  let read := T.app (.fst .outer) input
  .branch (.app (.app leCode cap) found)
    (.branch h (done (.exhaustion .raw : Halt 0)) (.app (.lam controllerAfter) read))
    (done (.rows : Halt 0))

structure CaptureQuota {N : ℕ} (next : CaptureSlot N)
    (cost : ℕ → Counts → List Bool → ℕ) (valid : Counts → Prop) (reserve : Counts → ℕ) : Prop where
  stop : ∀ b c w, valid c → cost b c w≤reserve c
  advance : ∀ b c w row keep d tail, valid c → next b c w=.next row keep d tail →
    valid d ∧ cost b c w+reserve d≤reserve c

end BitYPrivate
