module

public import BitTapeEuclidInit
public import BitTapeEuclidPrice
public import BitTapeSubcall
public import BitTapePolyNorm

@[expose] public section

namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

open SparseRecoveryEuclid (normalize)
open BitSparseRecovery (fits)

def initLink : Link Init.Stack Stack where
  toSlot
    | .src => some .r
    | .x => some .x
    | .y => some .y
    | .b => some .b
    | .m => some .m
    | _ => none
  fromSlot
    | .r => some (.src)
    | .x => some (.x)
    | .y => some (.y)
    | .b => some (.b)
    | .m => some (.m)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def initRows := initLink.call Init.rule .start .done Init.stopped

def setup (f reads result : L) := bank {f, r := reads, q := result}

theorem initRows_run (s : Seed k) (pos : 0<k) (m : ℕ) (mp : 0<m)
    (vs : PolyTape k) (len : vs.length=2*m) :
    initRows.Exec (setup (literal (seedWord s)) (poly vs) [])
      (bank (rows s m (SparseRecoveryEuclid.first k m) (SparseRecoveryEuclid.second vs.reverse)))
      (Init.price k m) := by
  apply initLink.invoke Init.stopped (Init.run pos m mp vs len)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

def normLink : Link PolyNorm.Stack Stack where
  toSlot
    | .f => some .f
    | .a => some .b
    | .dst => some .q
    | _ => none
  fromSlot
    | .f => some (.f)
    | .b => some (.a)
    | .q => some (.dst)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def norm := normLink.subcall PolyNorm.program

theorem norm_run (s : Seed k) (pos : 0<k) (b : PolyTape k) (tb : trim b=b) :
    let f := seedWord s
    norm.Exec (bank {f := literal f, b := poly b})
      (bank {f := literal f, b := poly b, q := poly (normalize f b)}) (PolyNorm.price k b.length) := by
  intro f
  apply normLink.subrun (PolyNorm.run s pos b tb)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

def clean : Block Stack :=
  (((Block.clear .m).seq (Block.clear .x)).seq (Block.clear .y)).seq (Block.clear .a)

def last : Block Stack := (clean.seq norm).seq (Block.clear .b)

def lastPrice (k w : ℕ) := 10000*(w+1)*(k+1)^4

theorem last_run (s : Seed k) (pos : 0<k) (m w : ℕ) (small : m ≤ w) (a z : ERow k)
    (fa : fits w w a) (fz : fits w w z) (tz : trim z.den=z.den) :
    let f := seedWord s
    last.Exec (bank (rows s m a z)) (setup (literal f) [] (poly (normalize f z.den)))
      (lastPrice k w) := by
  intro f
  let l := literal f
  let v := poly z.den
  have c := clear (rows s m a z) .m
  have d := clear (frame l [] (poly a.rem) (poly z.rem) (poly a.den) v) .x
  have e := clear (frame l [] [] (poly z.rem) (poly a.den) v) .y
  have g := clear (frame l [] [] [] (poly a.den) v) .a
  have h := norm_run s pos z.den tz
  have i := clear {f := l, b := v, q := poly (normalize f z.den)} .b
  apply (((((c.seq d).seq e).seq g).seq h).seq i).mono
  rcases fa with ⟨ax,_,aa⟩
  rcases fz with ⟨zy,_,zb⟩
  simp only [rows,frame,bank,tally,List.length_replicate,v,Field.poly_length,PolyNorm.price]
  calc
    _ ≤ w+2+1+(w*(k+1)+2)+1+(w*(k+1)+2)+1+(w*(k+1)+2)+1+
      6000*(w+1)*(k+1)^4 + 1+(w*(k+1)+2) := by gcongr
    _ ≤ _ := by unfold lastPrice; ring_nf; omega

end BitTape.Euclid
#print axioms BitTape.Euclid.initRows_run
#print axioms BitTape.Euclid.last_run
