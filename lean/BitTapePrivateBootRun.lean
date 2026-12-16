module

public import BitTapePrivateBootCode
public import BitTapePrivateCaptureRecord
public import BitTapePreAttempt
public import BitTapeChoice

@[expose] public section

/-! Draw the initial class on the actual fair path and export the
shared coefficient and optional divisor to persistent binary tapes. -/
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 120000
set_option autoImplicit false
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)

def request := (Block.copy Port.context Port.localState (by decide)).seq (activate .flag)
def answer := localLink.drawSub ((TreeIO.body header).draw.seq ClassCall.block)
def exportPorts : Pair.Port → Port
  | .x => .localState
  | .arg => .request
  | .first => .start
  | .second => .factor
def exportLink := Private.link exportPorts (by intro i j eq; cases i <;> cases j <;> cases eq <;> rfl)
def route := exportLink.subcall (RawPair.block exportCode)
def draw := request.draw.seq (answer.seq (augment.seq route).draw)

def initial := bank (ctx l x u) (bin I.a) (bin (gcdOut I)) [] (bin 1) (tape (both l x u I)) [] [] [] .blank
def first := 3*width (ctx l x u)+6
def askFee := TreeIO.bill header (ctx l x u) (.pair (num k) (num N)) true 10
def routeFee := RawPair.price exportCode (both l x u I) 0 I.a (gcdOut I) (BitYGuarded.allCost N+100)
def fee := first l x u + 1 + (askFee l x u+1+ClassCall.price k N + 1 +
  (augmentPrice (ctx l x u) (Class.returned (some I))+1+routeFee l x u I))

theorem request_ok (p : T) :
    request.Exec (entry p) (bank p [] [] [] (bin 1) (tape p) [] [] [] .blank) (3*width p+6) := by
  let m := bank p [] [] [] [] (tape p) [] [] [] .blank
  have a : (Block.copy Port.context Port.localState (by decide)).Exec (entry p) m (3*(tape p).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl
      (by intro i no; cases i <;> first | rfl | exact (no rfl).elim)
  have e := activate_exec (m:=m) (e:=bank p [] [] [] (bin 1) (tape p) [] [] [] .blank) .flag rfl
    (by intro i no; cases i <;> first | rfl | exact (no rfl).elim)
  have h := a.seq e
  rw [TreeIO.tape_len] at h
  exact h

theorem route_ok : route.Exec
    (bank (ctx l x u) [] [] [] (bin 1) (tape (both l x u I)) [] [] [] .blank)
    (initial l x u I) (routeFee l x u I) := by
  apply exportLink.subrun (RawPair.run (k:=0) (x:=both l x u I) (export_ok l x u I))
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i missing; cases i <;> first | rfl | cases missing

theorem draw_ok (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    {w t : List Bool} (margin : BitXUncut.margin N≤ t.length)
    (hit : DrawCode.cursor rh grh k N w=(some I,t)) :
    ∃ v,w=v++t ∧ draw.Exec (entry (ctx l x u)) (initial l x u I) v (fee l x u I) := by
  let p := ctx l x u
  let y := Class.returned (some I)
  obtain ⟨v,wv,ok⟩ := ClassCall.run rh grh odd margin hit
  have a := (TreeIO.one (header_ok l x u)).draw.seq ok
  have b := local_run (m:=bank p [] [] [] (bin 1) (tape p) [] [] [] .blank)
    (e:=bank p [] [] [] [] (tape y) [] [] [] .blank) (y:=y) a rfl rfl rfl rfl rfl rfl rfl rfl
    (by intro i h j k f; cases i <;> first | rfl | exact (h rfl).elim | exact (f rfl).elim)
  have c := (augment_exec p y [] [] [] [] .blank).seq (route_ok l x u I)
  refine ⟨v,wv,?_⟩
  have r := (request_ok p).draw.seq (b.seq c.draw)
  simp only [List.nil_append,List.append_nil] at r
  exact r

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.draw_ok
