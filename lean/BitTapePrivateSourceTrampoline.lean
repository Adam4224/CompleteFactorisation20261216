module

public import BitTapePrivateSourceFrame

@[expose] public section

/-! One fixed trampoline instruction. The only fair-layer call is a
single trial plan. Child recursion changes the local job header and
pushes a continuation instead of nesting the physical program. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open BitYCost (Within Call)
open TreeIO (state width)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000

def returned (x : T) (act : Bool) := T.mk x (.literal (.bit act))
def trialTest (data yes no : T) : T :=
  let c := data.snd
  .branch c.fst no (.branch c.snd.fst no (.branch c.snd.snd.fst no yes))

def scheduleBody : T :=
  let ctl := T.fst .arg
  let data := T.fst (.snd .arg)
  let idle := (T.pair .nil .nil).literal
  .branch ctl idle (.branch ctl.snd (trialTest data (returned data.fst true) idle) idle)

def scheduleCode := T.pair scheduleBody .nil

def enterBody (dispatch : T) : T :=
  .app (.lam (.branch .arg
    (tagged 3 (.literal failed) (.snd (.fst .outer)))
    (.branch (.fst .arg) (tagged 3 (.literal (.pair (.tag 1) .nil)) (.snd (.fst .outer)))
      (tagged 1 .arg (.snd (.fst .outer)))))) (.app (.literal dispatch) (.fst .arg))

def enterCode (dispatch : T) := T.pair (enterBody dispatch) .nil

def kidsBody : T :=
  let w := T.fst .arg
  let d := w.fst
  let a := w.snd.fst
  let qs := w.snd.snd.fst
  let r := w.snd.snd.snd
  let fuel := r.fst
  let acc := r.snd
  let K := T.snd .arg
  let done := fun out=>T.app (.literal frameResumeCode) (.mk (qualified out) (.mk d K))
  .branch qs (done (.mk (.literal (.tag 1)) (.mk a acc)))
    (.branch fuel (done (.literal failed)) (.app (.literal childCode) .arg))

def kidsCode := T.pair kidsBody .nil

def backBody : T :=
  let o := T.fst .arg
  let K := T.snd .arg
  let state := K.fst
  let parent := state.fst
  let turn := fun out=>T.app (.literal frameResumeCode) (.mk (qualified out) (.mk parent K.snd))
  let resume := T.app (.literal acceptChildCode) (.mk o K)
  let again := T.branch o.fst (turn o) (.branch o.fst.snd resume (turn o))
  .branch K (returned o false) (returned again true)

def backCode := T.pair backBody .nil

def commitBody (dispatch : T) : T :=
  let reply := T.fst .arg
  let control := T.snd .arg
  let phase := control.fst
  let payload := control.snd
  let enter := T.app (.literal (enterCode dispatch)) payload
  let trial := T.branch reply (tagged 3 (.literal failed) payload.snd)
    (.app (.literal planCode) (.mk reply payload))
  let kid := T.app (.literal kidsCode) payload
  .branch phase (returned enter true)
    (.branch phase.snd (returned trial true)
      (.branch phase.snd.snd (returned kid true) (.app (.literal backCode) payload)))

def commitCode (dispatch : T) := T.pair (commitBody dispatch) .nil

def bootBody := returned (tagged 0 .arg (.literal .nil)) true
def bootCode := T.pair bootBody .nil

def step (dispatch : T) (B : Draw.Block Pair.Port) := Suspend.step scheduleCode (commitCode dispatch) B

def program (dispatch : T) (B : Draw.Block Pair.Port) :=
  (TreeIO.body bootCode).draw.seq ((step dispatch B).again .second)

theorem boot (x : T) : Call bootCode x (.pair (requestState x .nil) (.bit true)) 20 := by
  apply Call.body
  exact (Within.mk (Within.mk Within.literal (Within.mk Within.arg Within.literal)) Within.literal).mono (by decide)

end BitTape.Private.Source
