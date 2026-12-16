module

public import BitTapePrivateBootRun

@[expose] public section

/-! A nonzero factor head selects the immediate return. Otherwise the
initial class is copied into the counter packet and the ordinary slot
loop is entered. Neither branch uses a fresh random bit to choose. -/
noncomputable section
namespace BitTape.Private.Capture.Boot
open BitXCode (T num)
open BitYCost (Call Within)
open TreeIO (state width tape)
open BitTape.Compact (bin)
open KalaiClassLaw (Reduced)
open BitTape.Probe.Cache (Load)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitPrivateInitializedSlot (raw caps columns)
open MainPrivateScreenScan (zeroCounts)
open PrivateCanonicalProduct (PairCode)
set_option maxHeartbeats 750000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 120000
set_option autoImplicit false
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)

def stopCmd (_ : View Port Cell) : Port → Cmd Cell
  | .exit => .push (.bit false)
  | .flag => .pop
  | _ => .stay
def stop := (Block.clear Port.localState).seq (Order.Control.one stopCmd)
def ready := (localLink.drawSub (TreeIO.body init).draw).seq (activate .loop).draw
def found (v : View Port Cell) := (v .factor).isSome
def body (R : Draw.Block Port) := draw.seq (Draw.Block.choose found stop.draw (ready.seq (loop R)))
def startFee (C : ℕ) := TreeIO.bill init (both l x u I) (seed l I) false (2*C+100)+1+1
def debit (C : ℕ) := fee l x u I+width (both l x u I)+startFee l x u I C+10

theorem stopped {d : ℕ} (hit : PrivateChronological.guard N I.a=some d) :
    found (peek (initial l x u I))=true ∧
    stop.Exec (initial l x u I) (closed (ctx l x u) (.ofAccepted I) (bin d) [.bit false] .blank)
      (width (both l x u I)+4) := by
  have eq : gcdOut I=d := by simp [gcdOut,hit]
  unfold initial
  rw [eq]
  constructor
  · change (bin d).head?.isSome=true
    have e := Pre.nonempty ((gcd_spec I).2 d hit).ne'
    cases b : bin d with
    | nil => exact (e b).elim
    | cons => rfl
  let m := bank (ctx l x u) (bin I.a) (bin d) [] (bin 1) (tape (both l x u I)) [] [] [] .blank
  let s := bank (ctx l x u) (bin I.a) (bin d) [] (bin 1) [] [] [] [] .blank
  let t := closed (ctx l x u) (.ofAccepted I) (bin d) [.bit false] .blank
  have a : (Block.clear Port.localState).Exec m s ((tape (both l x u I)).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h; cases i <;> first | exact (h rfl).elim | rfl)
  have b : (Order.Control.one stopCmd).Exec s t 1 := by
    apply Order.Control.exec
    intro i; cases i <;> rfl
  have h := a.seq b
  rw [TreeIO.tape_len] at h
  exact h

theorem into_loop {p y z : T} {a n : ℕ} (call : Call init y (.pair z (.bit false)) n) :
    ready.Exec (bank p (bin a) [] [] (bin 1) (tape y) [] [] [] .blank)
      (bank p (bin a) [] (bin 1) [] (tape z) [] [] [] .blank) [] (TreeIO.bill init y z false n+1+1) := by
  let m := bank p (bin a) [] [] (bin 1) (tape y) [] [] [] .blank
  let s := bank p (bin a) [] [] [] (tape z) [] [] [] .blank
  let t := bank p (bin a) [] (bin 1) [] (tape z) [] [] [] .blank
  have r := local_run (x:=y) (y:=z) (m:=m) (e:=s) (TreeIO.one call).draw
    rfl rfl rfl rfl rfl rfl rfl rfl
    (by intro i h j k f; cases i <;> first | exact (h rfl).elim | exact (f rfl).elim | rfl)
  have b := activate_exec (m:=s) (e:=t) .loop rfl (by intro i h;cases i <;> first | exact (h rfl).elim | rfl)
  exact r.seq b.draw

theorem started {C : ℕ} (ok : Call Config.code (ctx l x u) (Config.value l) C)
    (hit : PrivateChronological.guard N I.a=none) :
    found (peek (initial l x u I))=false ∧
    ready.Exec (initial l x u I) (live N (ctx l x u) (.ofAccepted I) (cap l) (raw k N) 0 zeroCounts .blank)
      [] (startFee l x u I C) := by
  have eq : gcdOut I=0 := by simp [gcdOut,hit]
  unfold initial
  rw [eq]
  refine ⟨rfl,?_⟩
  exact into_loop (a:=I.a) (p:=ctx l x u) (init_ok l x u I ok)

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.started
