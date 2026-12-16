module

public import BitTapePrivateQuery
public import BitTapeDrawSubcall
public import BitTapeScanBase

@[expose] public section

/-! Preserve a local tree request across one draw call. This copies
only the request. Any large surrounding stream remains off the ports. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T)
open Pair (Port setup)
open TreeIO (tape width state)
open Private.Move (turn turn_exec)
set_option maxHeartbeats 1100000

def joinHeader (_ : View Port Cell) : Port → Cmd Cell
  | .x => .push (.bit false)
  | .second => .push (.bit true)
  | _ => .stay

def stash := (Block.copy Port.x .first (by decide)).seq (turn .first .arg (by decide))
def restore := (turn Port.arg .x (by decide)).seq (Order.Control.one joinHeader)
def keep (P : Draw.Block Port) := (stash.draw.seq (ScanReader.link.drawSub P)).seq restore.draw

def keepCost (n k : ℕ) := 5*n+14+k

theorem keep_exec {P : Draw.Block Port} {h y : T} {u : List Bool} {k : ℕ}
    (r : P.Exec (state h true) (state y false) u k) :
    (keep P).Exec (state h true) (state (.pair h y) true) u (keepCost (width h) k) := by
  let a := setup (tape h) [] (tape h) (Compact.bin 1)
  let b := setup (tape h) (tape h).reverse [] (Compact.bin 1)
  let c := setup (tape y) (tape h).reverse [] []
  let d := setup (tape h++tape y) [] [] []
  have save := Block.copy_exec (m:=state h true) (s:=a) (a:=tape h)
    Port.x .first (by decide) rfl rfl rfl
    (by intro i ne;cases i <;> first | rfl | cases (ne rfl))
  have inv := turn_exec (m:=a) (s:=b) (x:=tape h) (z:=[])
    Port.first .arg (by decide) rfl rfl rfl (List.append_nil _).symm
    (by intro i ni nj;cases i <;> first | rfl | cases (ni rfl) | cases (nj rfl))
  have go := ScanReader.link.drawRun r (m:=b) (s:=c) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i ne;cases i <;> first | rfl | cases ne)
  have out := turn_exec (m:=c) (s:=d) (x:=(tape h).reverse) (z:=tape y)
    Port.arg .x (by decide) rfl rfl rfl (by rw [List.reverse_reverse];rfl)
    (by intro i ni nj;cases i <;> first | rfl | cases (ni rfl) | cases (nj rfl))
  have push : (Order.Control.one joinHeader).Exec d (state (.pair h y) true) 1 := by
    apply Order.Control.exec
    intro i
    cases i <;> first | rfl | simp [joinHeader,d,state,tape,TreeIO.word,bits,setup,Cmd.act]
  have g := ((save.seq inv).draw.seq go).seq (out.seq push).draw
  rw [List.nil_append,List.append_nil] at g
  exact g.mono (by simp only [List.length_reverse,TreeIO.tape_len,keepCost];omega)

def optional (P : Draw.Block Port) := P.again .second

theorem run {P : Draw.Block Port} {x y : T} {u : List Bool} {k : ℕ}
    (h : P.Exec (state x true) (state y false) u k) :
    (optional P).Exec (state x true) (state y false) u (k+3) :=
  (Draw.Block.Exec.travel (i:=Port.second) h (by nofun)).exit rfl

theorem skipped (P : Draw.Block Port) (x : T) :
    (optional P).Exec (state x false) (state x false) [] 1 := by
  have r : P.Travel .second (state x false) (state x false) [] 0 := Draw.Runs.refl _ _
  exact r.exit rfl

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.keep_exec
