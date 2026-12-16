module

public import BitTapePolyShapeRead
public import BitTapeMove
public import BitSparseRecovery

@[expose] public section

/-! The replay input is the trimmed tail of the recovered polynomial.
No successful-shape assumption is required for producing that tape. -/
namespace BitTape.PolyShape
open BitTape.Field (poly word)
open BitTape.Degree (peak tally)
open SparseRecoveryEuclid (trim)
open SparseRecoveryCodec (PolyTape Code isZeroCode)
open SparseSequentialEvaluation (shape)
open Sparse (encode)
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
variable {k : ℕ}

inductive Stack where
  | p | dst | flag | tailTape | size | lead
  deriving DecidableEq
instance : Fintype Stack :=
  ⟨{.p,.dst,.flag,.tailTape,.size,.lead},by intro i; cases i <;> simp⟩

def bank (p d f t n l : L) : Store Stack Cell
  | .p => p
  | .dst => d
  | .flag => f
  | .tailTape => t
  | .size => n
  | .lead => l

def setup (p d f : L) := bank p d f [] [] []

def cutLink : Link Cut.Stack Stack where
  toSlot
    | .src => some .p
    | .dst => some .tailTape
    | .flag => some .flag
    | _ => none
  fromSlot
    | .p => some (.src)
    | .tailTape => some (.dst)
    | .flag => some (.flag)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def scanLink : Link Degree.Stack Stack where
  toSlot
    | .src => some .tailTape
    | .size => some .size
    | .trimmed => some .dst
    | .lead => some .lead
    | _ => none
  fromSlot
    | .tailTape => some (.src)
    | .size => some (.size)
    | .dst => some (.trimmed)
    | .lead => some (.lead)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def cut := cutLink.call Cut.rule (.first true) .done Cut.stopped
def scan := scanLink.call Degree.rule Degree.start Degree.done Degree.stopped
def program :=
  ((((cut.seq scan).seq (Block.clear .tailTape)).seq (Block.clear .size)).seq (Block.clear .lead))

def price (k n : ℕ) := 20*(n+1)*(k+2)

theorem priced (p : PolyTape k) :
    Cut.price k p.length+1+Degree.price k p.tail.length+1+((poly p.tail).length+2)+1+
      ((tally (trim p.tail).length).length+2)+1+((peak p.tail).length+2) ≤ price k p.length := by
  have h : (peak p.tail).length ≤ k+1 := by
    unfold peak
    split <;> simp
  have g : (tally (trim p.tail).length).length ≤ p.length := by
    rw [tally,List.length_replicate]
    exact (BitSparseRecovery.trim_le _).trans (by simp)
  have t : p.tail.length ≤ p.length := by simp
  rw [Field.poly_length]
  unfold Degree.price
  calc
    _ ≤ Cut.price k p.length+1+10*(p.length+1)*(k+2)+1+(p.length*(k+1)+2)+1+
      (p.length+2)+1+(k+1+2) := by gcongr
    _ ≤ _ := by unfold Cut.price price; ring_nf; omega

theorem read (p : PolyTape k) :
    cut.Exec (setup (poly p) [] []) (bank (poly p) [] (flag p) (poly p.tail) [] [])
      (Cut.price k p.length) := by
  apply cutLink.invoke Cut.stopped (Cut.run p)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem measure (p : PolyTape k) :
    scan.Exec (bank (poly p) [] (flag p) (poly p.tail) [] [])
      (bank (poly p) (poly (trim p.tail)) (flag p) (poly p.tail)
        (tally (trim p.tail).length) (peak p.tail))
      (Degree.price k p.tail.length) := by
  apply scanLink.invoke Degree.stopped (Degree.run p.tail)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem run (p : PolyTape k) :
    program.Exec (setup (poly p) [] []) (setup (poly p) (poly (trim p.tail)) (flag p))
      (price k p.length) := by
  let a := poly p
  let d := poly (trim p.tail)
  let f := flag p
  let t := poly p.tail
  let n := tally (trim p.tail).length
  let l := peak p.tail
  have h : (Block.clear .tailTape).Exec (bank a d f t n l)
      (bank a d f [] n l) (t.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  have u : (Block.clear .size).Exec (bank a d f [] n l)
      (bank a d f [] [] l) (n.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  have v : (Block.clear .lead).Exec (bank a d f [] [] l)
      (setup a d f) (l.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  exact (((((read p).seq (measure p)).seq h).seq u).seq v).mono (priced p)

theorem paid (p : PolyTape k) :
    program.Paid (setup (poly p) [] []) (setup (poly p) (poly (trim p.tail)) (flag p))
      (2*price k p.length) :=
  (run p).paid

end BitTape.PolyShape
#print axioms BitTape.PolyShape.paid
