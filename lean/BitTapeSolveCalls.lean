module

public import BitTapeSolve
public import BitTapeReplayLoad
public import BitTapeValidate

@[expose] public section

namespace BitTape.Solve
open SparseRecoveryCodec (Code PolyTape)
open SparseRecoveryEuclid (trim recover)
open SparseSequentialEvaluation (shape)
open SparseSupportTranspose (Table)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Field (word poly literal)
open BitTape.Pass (vector weight zeroRows)
open BitSparseIndexed (replay)
set_option maxHeartbeats 5600000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

def replayLink : Link ReplayLoad.Stack Stack where
  toSlot
    | .inl (some (some .fwEdge)) => some .fe
    | .inl (some (some .fwZero)) => some .fz
    | .inl (some (some .fwMasks)) => some .fd
    | .inl (some (some .bwEdge)) => some .be
    | .inl (some (some .bwZero)) => some .bz
    | .inl (some (some .bwMasks)) => some .bd
    | .inl (some (some .vector)) => some .x
    | .inr .literal => some .f
    | .inr .poly => some .tail
    | _ => none
  fromSlot
    | .fe => some (.inl (some (some .fwEdge)))
    | .fz => some (.inl (some (some .fwZero)))
    | .fd => some (.inl (some (some .fwMasks)))
    | .be => some (.inl (some (some .bwEdge)))
    | .bz => some (.inl (some (some .bwZero)))
    | .bd => some (.inl (some (some .bwMasks)))
    | .x => some (.inl (some (some .vector)))
    | .f => some (.inr .literal)
    | .tail => some (.inr .poly)
    | _ => none
  forward := by
                rintro ((_ | (_ | i)) | i) j h
                · cases h
                · cases h
                · cases i <;> cases h <;> rfl
                · cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def validLink : Link Validate.Stack Stack where
  toSlot
    | .edge => some .be
    | .fieldZero => some .bz
    | .bitZero => some .binaryZero
    | .query => some .query
    | .z => some .x
    | .x => some .ans
    | .status => some .status
    | _ => none
  fromSlot
    | .be => some (.edge)
    | .bz => some (.fieldZero)
    | .binaryZero => some (.bitZero)
    | .query => some (.query)
    | .x => some (.z)
    | .ans => some (.x)
    | .status => some (.status)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def evaluate := replayLink.call ReplayLoad.rule ReplayLoad.start ReplayLoad.done ReplayLoad.stopped
def check := validLink.call Validate.rule Validate.start Validate.done Validate.stopped

abbrev Answer := Option (List (ℕ × ZMod 2))

def result (w : ℕ) (z p t : L) (ans : Answer) : Data :=
  {x := z, p, tail := t, ans := Validate.binary w ans, status := [.bit ans.isSome]}

def checking (z p t : L) : Data := {x := z,p,tail := t}

variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (i : Fin m) (d : Table m (Code k)) (e : Table n (Code k))

noncomputable def fixed (w : ℕ) : Fixed :=
  ⟨Advance.prepared s fw bw d e w,literal (seedWord s),zeroRows w 1 n,Merge.support w [(i.val,0)]⟩

theorem evaluate_run (hm : m≤2^w) (hn : n≤2^w) (p : L) (t : PolyTape k) (x : Table m (Code k)) :
    let r := fixed s fw bw i d e w
    let z := (replay (seedWord s) fw bw d e t x).1
    evaluate.Exec (bank r (checking (vector w x) p (poly t)))
      (bank r (checking (vector w z) p (poly t))) (ReplayLoad.price (weight fw) (weight bw) m n w k t.length) := by
  intro r z
  apply replayLink.invoke ReplayLoad.stopped (ReplayLoad.run s fw bw d e hm hn t x)
  · rintro ((_ | (_ | j)) | j) <;> first | rfl | (cases j <;> rfl)
  · rintro ((_ | (_ | j)) | j) <;> first | rfl | (cases j <;> rfl)
  · intro j h; cases j <;> first | rfl | cases h

theorem check_run (hm : m≤2^w) (hn : n≤2^w) (p t : L) (z : Table m (Code k)) :
    let r := fixed s fw bw i d e w
    let ans := (BitSparseCost.check bw i z).1
    check.Exec (bank r (checking (vector w z) p t))
      (bank r (result w (vector w z) p t ans)) (Validate.price (weight bw) m n w k) := by
  intro r ans
  apply validLink.invoke Validate.stopped (Validate.runs bw i z hm hn)
  · intro j; cases j <;> rfl
  · intro j; cases j <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

end BitTape.Solve
#print axioms BitTape.Solve.evaluate_run
#print axioms BitTape.Solve.check_run
