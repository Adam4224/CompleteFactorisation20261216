module

public import BitTapeEuclidFrame

@[expose] public section

namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim Row first second)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

def scanLink : Link Degree.Stack Stack where
  toSlot
    | .src => some .y
    | .size => some .cnt
    | .trimmed => some .tmp
    | .lead => some .lead
    | _ => none
  fromSlot
    | .y => some (.src)
    | .cnt => some (.size)
    | .tmp => some (.trimmed)
    | .lead => some (.lead)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def scan := scanLink.call Degree.rule Degree.start Degree.done Degree.stopped

theorem scan_run (v : Frame) (p : PolyTape k) (inp : v.y = poly p)
    (e : v.tmp = []) (c : v.cnt = []) (l : v.lead = []) :
    scan.Exec (bank v)
      (bank {v with tmp := poly (trim p), cnt := tally (trim p).length, lead := peak p})
      (Degree.price k p.length) := by
  apply scanLink.invoke Degree.stopped (Degree.run p)
  · intro i; cases i <;> first | rfl | exact inp.symm | exact e.symm | exact c.symm | exact l.symm
  · intro i; cases i <;> first | rfl | exact inp.symm
  · intro j h; cases j <;> first | rfl | cases h

def remScanLink : Link Degree.Stack Stack where
  toSlot
    | .src => some .r
    | .size => some .cnt
    | .trimmed => some .y
    | .lead => some .lead
    | _ => none
  fromSlot
    | .r => some (.src)
    | .cnt => some (.size)
    | .y => some (.trimmed)
    | .lead => some (.lead)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def remScan := remScanLink.call Degree.rule Degree.start Degree.done Degree.stopped

theorem remScan_run (v : Frame) (p : PolyTape k) (inp : v.r = poly p)
    (e : v.y = []) (c : v.cnt = []) (l : v.lead = []) :
    remScan.Exec (bank v)
      (bank {v with y := poly (trim p), cnt := tally (trim p).length, lead := peak p})
      (Degree.price k p.length) := by
  apply remScanLink.invoke Degree.stopped (Degree.run p)
  · intro i; cases i <;> first | rfl | exact inp.symm | exact e.symm | exact c.symm | exact l.symm
  · intro i; cases i <;> first | rfl | exact inp.symm
  · intro j h; cases j <;> first | rfl | cases h

def denScanLink : Link Degree.Stack Stack where
  toSlot
    | .src => some .u
    | .size => some .cnt
    | .trimmed => some .b
    | .lead => some .lead
    | _ => none
  fromSlot
    | .u => some (.src)
    | .cnt => some (.size)
    | .b => some (.trimmed)
    | .lead => some (.lead)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def denScan := denScanLink.call Degree.rule Degree.start Degree.done Degree.stopped

theorem denScan_run (v : Frame) (p : PolyTape k) (inp : v.u = poly p)
    (e : v.b = []) (c : v.cnt = []) (l : v.lead = []) :
    denScan.Exec (bank v)
      (bank {v with b := poly (trim p), cnt := tally (trim p).length, lead := peak p})
      (Degree.price k p.length) := by
  apply denScanLink.invoke Degree.stopped (Degree.run p)
  · intro i; cases i <;> first | rfl | exact inp.symm | exact e.symm | exact c.symm | exact l.symm
  · intro i; cases i <;> first | rfl | exact inp.symm
  · intro j h; cases j <;> first | rfl | cases h

def test : Block Stack :=
  ((scan.seq (Block.clear .lead)).seq (Block.clear .tmp)).seq gate

def testPrice (k m n : ℕ) := 20*(n+1)*(k+2)+2*m

theorem test_run (s : Seed k) (m : ℕ) (mp : 0<m) (x y : SparseRecoveryEuclid.Row k) :
    test.Exec (bank (rows s m x y)) (bank (live s m x y)) (testPrice k m y.rem.length) := by
  let v := rows s m x y
  let p := y.rem
  let t := tally (trim p).length
  let z := poly (trim p)
  have a := scan_run v p rfl rfl rfl rfl
  have b := clear {v with tmp := z, cnt := t, lead := peak p} .lead
  have c := clear {v with tmp := z, cnt := t} .tmp
  have d := gate_run v.f v.x v.y v.a v.b m mp p
  apply (((a.seq b).seq c).seq d).mono
  change Degree.price k p.length+1+((peak p).length+2)+1+(z.length+2)+1+
    (2*m+p.length+2) ≤ testPrice k m p.length
  have h := peak_bound p
  have l := Nat.mul_le_mul_right (k+1) (BitSparseRecovery.trim_le p)
  simp only [z,Field.poly_length,testPrice,Degree.price]
  ring_nf at l ⊢
  omega

end BitTape.Euclid
#print axioms BitTape.Euclid.test_run
