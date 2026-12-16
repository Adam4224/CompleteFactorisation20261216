module

public import BitTapeBridgeWire

@[expose] public section

/-! Composition of the local banks with abstract private and public
blocks. The only full sweeps before the solver are reclamation of
the observation tape, and in the direct case, of the two row tapes. -/
noncomputable section
namespace BitTape.Bridge
open BitXCode (T)
open TreeIO (width tape)
open Packing
open Compact (bin)
open Private.Capture (Books)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
variable {N k K : ℕ} {u : List Bool}

def start (x : T) := Private.Capture.bank x [] [] [] [] [] [] [] [] Books.blank
def finish (x : T) (s d status : L) (b : Books) := Private.Capture.bank x s d [] [] [] [] [] status b

def collect (P : Draw.Block Private.Port) :=
  (transfer.draw.seq (screen.drawSub P)).seq dropObs.draw

theorem collected {P : Draw.Block Private.Port} {x : T} {s d flag : L} {b : Books}
    (c : Local) (h : P.Exec (start x) (finish x s d flag b) u K) :
    (collect P).Exec (cold c x) (clearing c (cargo x s b) d) u
      (4*width x + K + b.obs.length + flag.length + 14) := by
  let next := state c (cargo x s b) b.obs flag [] [] d
  have hit : (screen.drawSub P).Exec (loaded c x) next u K :=
    screen.drawRun h (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by rintro (i|i) e <;> cases i <;> first | rfl | cases e)
  have go := ((transfer_exec c x).draw.seq hit).seq (drop_exec c _ b.obs flag d).draw
  rw [List.nil_append,List.append_nil] at go
  exact go.mono (by omega)

def labels (B D : Block Once.Port) := (filterBase.subcall B).seq (demand.subcall D)
theorem label_exec {B D : Block Once.Port} (c : Local) (h : Cargo) {base ps : L} {i j : ℕ}
    (b : B.Exec (Once.bank h.ctx []) (Once.bank h.ctx base) i)
    (d : D.Exec (Once.bank base h.kept) (Once.bank ps h.kept) j) :
    (labels B D).Exec (clearing c h []) (state c h [] [] ps [] []) (i+1+j) := by
  let mid := state c h [] [] base [] []
  have head : (filterBase.subcall B).Exec (clearing c h []) mid i :=
    filterBase.subrun b (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by rintro (i|i) e <;> cases i <;> first | rfl | cases e)
  have body : (demand.subcall D).Exec mid (state c h [] [] ps [] []) j :=
    demand.subrun d (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by rintro (i|i) e <;> cases i <;> first | rfl | cases e)
  exact head.seq body

def requests (B D : Block Once.Port) (Q : Draw.Block Queue.Port) :=
  (labels B D).draw.seq (queue.drawSub Q)

theorem requests_exec {B D : Block Once.Port} {Q : Draw.Block Queue.Port}
    (c : Local) (h : Cargo) {base ps pivots d flag : L} {i j : ℕ}
    (b : B.Exec (Once.bank h.ctx []) (Once.bank h.ctx base) i)
    (r : D.Exec (Once.bank base h.kept) (Once.bank ps h.kept) j)
    (q : Q.Exec (Queue.bank ps h.ctx [] [] []) (Queue.bank [] h.ctx pivots d flag) u K) :
    (requests B D Q).Exec (clearing c h []) (state c h [] flag [] pivots d) u
      (i+1+j+1+K) := by
  have run : (queue.drawSub Q).Exec (state c h [] [] ps [] []) (state c h [] flag [] pivots d) u K :=
    queue.drawRun q (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by rintro (i|i) e <;> cases i <;> first | rfl | cases e)
  exact (label_exec c h b r).draw.seq run

def arranged (c : Local) (h : Cargo) (pivots flag idx n den raw mark data : L) :=
  bank (localTapes c data [] flag) (supply h.kept pivots h.scalars h.start h.ctx idx n den raw mark)

theorem distribute_exec {S : Block Supply.Port} (c : Local) (h : Cargo) (pivots flag : L)
    {idx n raw mark den data : L}
    (v : S.Exec (Supply.bank h.ctx [] [] [] [] [] []) (Supply.bank h.ctx idx n raw mark den data) K) :
    (distribute.subcall S).Exec (state c h [] flag [] pivots [])
      (arranged c h pivots flag idx n den raw mark data) K :=
  distribute.subrun v (by rintro (_|i);rfl;cases i <;> rfl)
    (by rintro (_|i);rfl;cases i <;> rfl)
    (by rintro (i|i) e <;> cases i <;> first | rfl | cases e)

def found (v : View Port Cell) := (v (.inl .d)).isSome
def process (B D : Block Once.Port) (Q : Draw.Block Queue.Port) (S : Block Supply.Port) :=
  (requests B D Q).seq (Draw.Block.choose found clear.draw (distribute.subcall S).draw)

def action (P : Draw.Block Private.Port) (B D : Block Once.Port) (Q : Draw.Block Queue.Port)
    (S : Block Supply.Port) :=
  (collect P).seq (Draw.Block.choose found clear.draw (process B D Q S))

theorem first_direct (B D : Block Once.Port) (Q : Draw.Block Queue.Port) (S : Block Supply.Port)
    {P : Draw.Block Private.Port} {x : T} {s d flag : L} {b : Books}
    (c : Local) (h : P.Exec (start x) (finish x s d flag b) u K) (yes : d ≠ []) :
    (action P B D Q S).Exec (cold c x) (direct c d) u
      (4*width x+K+b.obs.length+flag.length+mass (cargo x s b)+28) := by
  have ok : found (peek (clearing c (cargo x s b) d))=true := by
    cases d <;> first | rfl | cases (yes rfl)
  have ev := (collected c h).seq (Draw.Block.choose_yes (D:=process B D Q S) ok
    (clear_exec c (cargo x s b) d).draw)
  rw [List.append_nil] at ev
  exact ev.mono (by omega)

theorem finish_direct (S : Block Supply.Port) {B D : Block Once.Port} {Q : Draw.Block Queue.Port}
    (c : Local) (h : Cargo) {d : L}
    (request : (requests B D Q).Exec (clearing c h []) (clearing c h d) u K) (yes : d ≠ []) :
    (process B D Q S).Exec (clearing c h []) (direct c d) u (K+mass h+14) := by
  have ok : found (peek (clearing c h d))=true := by cases d <;> first | rfl | cases (yes rfl)
  have ev := request.seq (Draw.Block.choose_yes (D:=(distribute.subcall S).draw) ok (clear_exec c h d).draw)
  rw [List.append_nil] at ev
  exact ev.mono (by omega)

theorem finish_archive {B D : Block Once.Port} {Q : Draw.Block Queue.Port} {S : Block Supply.Port}
    (c : Local) (h : Cargo) {pivots flag : L} {m : Mem} {J : ℕ}
    (request : (requests B D Q).Exec (clearing c h []) (state c h [] flag [] pivots []) u K)
    (arrange : (distribute.subcall S).Exec (state c h [] flag [] pivots []) m J) :
    (process B D Q S).Exec (clearing c h []) m u (K+J+3) := by
  have ok : found (peek (state c h [] flag [] pivots []))=false := rfl
  have ev := request.seq (Draw.Block.choose_no (P:=clear.draw) ok arrange.draw)
  rw [List.append_nil] at ev
  exact ev.mono (by omega)

theorem follow_up {P : Draw.Block Private.Port} {B D : Block Once.Port} {Q : Draw.Block Queue.Port}
    {S : Block Supply.Port} {x : T} {s flag : L} {b : Books} {m : Mem} {v : List Bool} {J : ℕ}
    (c : Local) (h : P.Exec (start x) (finish x s [] flag b) u K)
    (p : (process B D Q S).Exec (clearing c (cargo x s b) []) m v J) :
    (action P B D Q S).Exec (cold c x) m (u++v) (4*width x+K+b.obs.length+flag.length+J+17) := by
  have ok : found (peek (clearing c (cargo x s b) []))=false := rfl
  exact ((collected c h).seq (Draw.Block.choose_no (P:=clear.draw) ok p)).mono (by omega)

end BitTape.Bridge
#print axioms BitTape.Bridge.first_direct
#print axioms BitTape.Bridge.follow_up
