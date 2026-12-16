module

public import BitTapePrivateCaptureRecord
public import BitTapePrivateEndpoint
public import BitTapePrivateScreens
public import BitTapePrivateFactorScan
public import BitTapePrivateFactorTest
public import BitTapeRationalBranch

@[expose] public section

/-! The complete ordinary-slot routing packet is short. It carries
the exact accepted row only until its individual book entries are emitted. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call Within)
open MainPrivateScreenScan (Caps Counts printedOrder)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open KalaiClassLaw (Reduced)
open BitYPrivate (rowTree pairCodeTree)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def model (N : ℕ) (ctx : T) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) :=
  T.pair (packet N I cap h b c) ctx

def pN (x : T) := x.fst.fst
def pI (x : T) := x.fst.snd.fst
def pCap (x : T) := x.fst.snd.snd.fst
def pH (x : T) := x.fst.snd.snd.snd.fst
def pB (x : T) := x.fst.snd.snd.snd.snd.fst
def pCounts (x : T) := x.fst.snd.snd.snd.snd.snd
def pK (x : T) := x.snd.fst.snd.fst

def closed (ctx : T) (why d : T) := T.pair why (.pair d ctx)
def stop (ctx why d : T) := T.mk why (.mk d ctx)

def depletedRows (ctx : T) := closed ctx (.tag 1) .nil
def exhausted (ctx : T) := closed ctx (.tag 0) .nil
def discovered (ctx : T) (d : ℕ) := closed ctx (.tag 2) (num d)
def accept {N : ℕ} (ctx : T) (row : PrivateChronological.Row N) := closed ctx (.tag 3) (rowTree row)

def rowsMet (x : T) :=
  T.app (.app BitXCode.leCode (pCap x).snd.snd) (pCounts x).snd.snd.fst

def wait (x : T) := T.mk x (.literal (.bit true))
def idle := T.literal (.pair .nil .nil)

def classPrepareBody : T :=
  .branch (rowsMet .arg) (.branch (pH .arg) idle (wait (.mk (pK .arg) (pN .arg)))) idle

def classPrepare := T.pair classPrepareBody .nil

def classCommitBody : T :=
  let v := T.fst .arg
  let x := T.snd .arg
  let o := T.app (.literal Endpoint.code) (.mk (pN x) (.mk (pI x) v.fst))
  let d := T.outer.fst.snd
  let route := T.branch T.arg.fst (stop d (.literal (.tag 2)) T.arg.snd.fst)
    (stop d (.literal (.tag 3)) T.arg.snd.fst)
  let none := stop x (.literal (.tag 0)) (.literal .nil)
  let terminal := T.branch (rowsMet x) none (stop x (.literal (.tag 1)) (.literal .nil))
  wait (.branch v terminal (.branch v.fst none (.app (.lam route) o.fst)))

def classCommit := T.pair classCommitBody .nil

def classify := Suspend.step classPrepare classCommit ClassCall.block

def screenPrepareBody : T :=
  let x := T.arg.snd.snd
  let a := T.arg.snd.fst.fst.fst
  let init := T.mk (.literal .nil) (.mk a (.literal BitYScreen.proofData))
  let screen := T.mk (pK x) (.mk (pN x) (.mk a (.mk (pCap x)
    (.mk (pCounts x) (.mk init (.literal (Screens.ids printedOrder)))))))
  .branch T.arg.fst idle (.branch T.arg.fst.snd idle (.branch T.arg.fst.snd.snd idle (wait screen)))

def screenPrepare := T.pair screenPrepareBody .nil

def advanced {N : ℕ} (old : T) (row : PrivateChronological.Row N) (c : Counts) (keep : Option Records) :=
  closed old (.tag 4) (.pair (rowTree row) (.pair (counts c) ((keep.map fun r=>T.pair (Log.recordsTree r) .nil).getD .nil)))

def interrupted {N : ℕ} (old : T) (row : PrivateChronological.Row N) :=
  closed old (.tag 5) (rowTree row)

def launched {N : ℕ} (old : T) (row : PrivateChronological.Row N) (c : Counts) (fs : SmallPart.Factors) :=
  closed old (.tag 6) (.pair (rowTree row) (.pair (counts c) (Log.factorsTree fs)))

def reported {N : ℕ} (old : T) (row : PrivateChronological.Row N) (d : ℕ) :=
  closed old (.tag 7) (.pair (rowTree row) (num d))

def screenCommitBody : T :=
  let old := T.arg.snd
  let reply := T.arg.fst
  let tag := reply.fst
  let payload := reply.snd
  let source := old.snd.snd
  let row := old.snd.fst
  let dropped := stop source (.literal (.tag 4)) (.mk row (.mk payload (.literal .nil)))
  let terminal := stop source (.literal (.tag 5)) row
  let go := stop source (.literal (.tag 6)) (.mk row payload)
  wait (.branch reply old (.branch tag dropped (.branch tag.snd terminal go)))
def screenCommit := T.pair screenCommitBody .nil

def screen (P : Draw.Block Pair.Port) := Suspend.step screenPrepare screenCommit (Screens.block P)

def factorPrepareBody : T :=
  let x := T.arg
  let tag := x.fst
  let old := x.snd.snd
  let factors := x.snd.fst.snd.snd
  let req := T.mk old.snd factors
  let act := T.branch tag.snd.snd.snd.snd.snd.snd (wait req) idle
  let guard := T.branch tag.snd.snd.snd.snd.snd idle act
  .branch tag idle (.branch tag.snd idle (.branch tag.snd.snd idle (.branch tag.snd.snd.snd idle
    (.branch tag.snd.snd.snd.snd idle guard))))
def factorPrepare := T.pair factorPrepareBody .nil

def checkedBody : T :=
  let reply := T.outer.fst.fst
  let old := T.outer.fst.snd
  let data := old.snd.snd
  let row := old.snd.fst.fst
  let c := old.snd.fst.snd.fst
  let marked := T.mk c.fst (.mk c.snd.fst (.mk (.app BitXCode.succCode c.snd.snd.fst) (.literal .nil)))
  let keep := stop data (.literal (.tag 4)) (.mk row (.mk marked (.mk reply.snd (.literal .nil))))
  let drop := stop data (.literal (.tag 4)) (.mk row (.mk c (.literal .nil)))
  let fields := T.arg.snd.snd
  let req := T.mk (pN data) (.mk fields.fst (.mk fields.snd (.mk row.fst.fst reply.snd)))
  .branch (.app (.literal FactorScan.testCode) req) drop keep

def factorCommitBody (config : T) : T :=
  let reply := T.arg.fst
  let old := T.arg.snd
  let data := old.snd.snd
  let row := old.snd.fst.fst
  let c := old.snd.fst.snd.fst
  let dropped := stop data (.literal (.tag 4)) (.mk row (.mk c (.literal .nil)))
  let found := stop data (.literal (.tag 7)) (.mk row reply.snd)
  let check := T.app (.literal config) data.snd
  let turn := T.app (.lam checkedBody) check
  wait (.branch reply old (.branch reply.fst dropped (.branch reply.fst.snd turn found)))

def factorCommit (config : T) := T.pair (factorCommitBody config) .nil
def descend (config : T) (P : Draw.Block Pair.Port) :=
  Suspend.step factorPrepare (factorCommit config) (FactorScan.block P)

def isActive (v : View Port Cell) := (v .flag).isSome

def saveRecord (p : T) (i : Port) (ne : .request≠i) :=
  (recordDraft p).seq (Rational.Branch.choose isActive
    ((emit i ne).seq (Block.clear .flag)) (Block.clear .request))

def logPayload : T :=
  let tag := T.arg.fst
  let payload := T.arg.snd.fst
  .branch tag.snd.snd.snd.snd payload.fst (.branch tag.snd.snd.snd.snd.snd payload payload.fst)

def sampleRecord (scalar : Bool) : T :=
  let bound := T.arg.fst.snd.snd.snd
  let key := pB T.arg.snd.snd
  let row := logPayload
  .branch bound idle (wait (.mk key (if scalar then row else row.fst.fst)))
def obsCode := T.pair (sampleRecord false) .nil
def scalarCode := T.pair (sampleRecord true) .nil

def keptCode : T :=
  let tag := T.arg.fst
  let keep := T.arg.snd.fst.snd.snd
  let row := T.mk (pB T.arg.snd.snd) keep.fst
  let emit := T.branch keep idle (wait row)
  .pair (.branch tag.snd.snd.snd.snd (.branch tag.snd.snd.snd idle emit) idle) .nil

def books := (saveRecord obsCode .obs (by decide)).seq
  ((saveRecord keptCode .kept (by decide)).seq (saveRecord scalarCode .scalars (by decide)))

def resultCode : T :=
  let tag := T.arg.fst.fst
  let body := T.arg.fst.snd.fst
  let zeros := T.literal (.pair (num 0) (num 0))
  let rows := T.literal (.pair (num 0) (num 1))
  let factor := T.mk body (.literal .nil)
  let later := T.mk body.snd (.literal .nil)
  let large := T.branch tag.snd.snd.snd.snd.snd.snd zeros later
  .pair (.branch tag zeros (.branch tag.snd rows (.branch tag.snd.snd factor large))) .nil

def updateCode : T :=
  let flag := T.arg.fst
  let old := T.arg.snd.snd
  let state := T.mk (pN old) (.mk (pI old) (.mk (pCap old)
    (.mk (.app BitXCode.predCode (pH old))
         (.mk (.app BitXCode.succCode (pB old)) T.arg.snd.fst.snd.fst))))
  let pay := T.branch flag.snd.snd.snd (T.literal (.pair .nil .nil))
    (.branch flag.snd.snd.snd.snd (wait state) (T.literal (.pair .nil .nil)))
  .pair pay .nil

def exitPorts : Pair.Port → Port
  | .x => .localState
  | .arg => .request
  | .first => .factor
  | .second => .exit
def exitLink := Private.link exitPorts (by intro i j proof; cases i <;> cases j <;> cases proof <;> rfl)

def stampFactor (_ : View Port Cell) (i : Port) : Cmd Cell :=
  if i=.exit then .push (.bit false) else .stay
def nonemptyFactor (v : View Port Cell) := (v .factor).isSome
def keepLoop (v : View Port Cell) := (v .flag).isSome
def idleBlock := Order.Control.one (fun (_ : View Port Cell) (_ : Port)=>.stay)
def finish :=
  (exitLink.subcall (RawPair.block resultCode)).seq
    ((Rational.Branch.choose nonemptyFactor (Order.Control.one stampFactor) idleBlock).seq
      ((activate .flag).seq ((localLink.subcall (TreeIO.body updateCode)).seq
        (Rational.Branch.choose keepLoop (Block.clear .flag)
          ((Block.clear .localState).seq (Block.clear .loop))))))

def logic (config : T) (G P : Draw.Block Pair.Port) :=
  classify.seq ((screen G).seq (descend config P))
def block (config : T) (G P : Draw.Block Pair.Port) :=
  augment.draw.seq ((localLink.drawSub (logic config G P)).seq
    ((Block.clear .flag).draw.seq (books.draw.seq finish.draw)))

end BitTape.Private.Capture.Slot
