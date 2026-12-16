module

public import BitTapeValidateControl

@[expose] public section

/-! Each stage call uses the existing encoded values and leaves all
resident tapes in their agreed places. -/
namespace BitTape.Validate
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseSequentialTrial (zeroField zeroBinary)
open BitSparseIndexed (keyed multiply)
open Pass (edgeTape vector zeroRows weight)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable {m c k w : ℕ}

def prepared (w k : ℕ) (bw : Table c (List (Fin m))) (i : Fin m) : Prepared :=
  ⟨edgeTape w bw,zeroRows w k c,zeroRows w 1 c,Merge.support w [(i.val,0)]⟩

def fieldFee (e m c w k : ℕ) := Pass.price e c m w k+c*(w+k+3)+3
def markFee (m w k : ℕ) := (m+2)*(10*(w+k)+30)+w+2*k+6
def binaryFee (e m c w k : ℕ) := ProjectTape.price w k m+Pass.price e c m w 1+c*(w+4)+4

private theorem product_scan (p : Prepared) (a x : List Cell) (z : Table c (Code k)) :
    Runs (zeroPort.wire ZeroGate.rule) (.key true) (store p a x (vector w z) [])
      (.done (zeroField (keyed z))) (store p a x [] []) (c*(w+k+3)+1) := by
  have read := ZeroGate.scan w (fieldRows z) true
  simp only [Bool.true_and,field_zero] at read
  have h := read.wire zeroPort (store p a x [] [])
  simp only [zero_store,fieldRows,Sparse.output_length,BitSparseIndexed.keyed_length] at h
  exact h

theorem field_call (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code k))
    (hm : m ≤ 2^w) (hc : c ≤ 2^w) :
    let p := prepared w k bw i
    Runs rule start (setup p (vector w z))
      (if zeroField (keyed (multiply bw z).1) then .locate .start else .exit .reject)
      (setup p (vector w z)) (fieldFee (weight bw) m c w k) := by
  intro p
  have work := (Pass.run bw z hc hm).wire (passPort false) (setup p (vector w z))
  change Runs _ _ ((passPort false).put (store p (vector w z) [] [] []) (Pass.store p.edge (vector w z) p.fieldZero [])) _
    ((passPort false).put (store p (vector w z) [] [] [])
      (Pass.store p.edge (vector w z) p.fieldZero (vector w (multiply bw z).1))) _ at work
  rw [field_store,field_store] at work
  have read := product_scan (w:=w) p (vector w z) [] (multiply bw z).1
  exact ((Control.field work).trans (Control.field_gate read)).mono (by unfold fieldFee; omega)

theorem mark_call (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code k)) (hm : m ≤ 2^w) :
    let p := prepared w k bw i
    let hit := (mark (z.get i)).map Fin.val
    Runs rule (.locate .start) (setup p (vector w z))
      (if hit.isSome then .project .start else .exit .reject)
      (store p (vector w z) [] [] (MarkScan.tally hit [])) (markFee m w k) := by
  intro p hit
  have query : ∀ e ∈ [(i.val,0)], e.1 < 2^w := by
    intro e h
    obtain rfl := List.mem_singleton.mp h
    exact i.isLt.trans_le hm
  have loc := Merge.run query (field_fit z hm)
  rw [distinguished z i] at loc
  have wired := loc.wire locatePort (setup p (vector w z))
  change Runs _ _ (locatePort.put (store p (vector w z) [] [] []) (Merge.setup p.query (vector w z) [])) _
    (locatePort.put (store p (vector w z) [] [] [])
      (Merge.setup p.query (vector w z) (input w [(0,Sparse.encode (z.get i))]))) _ at wired
  rw [locate_store,locate_store] at wired
  simp only [List.length_singleton,fieldRows,Sparse.length_payloads,BitSparseIndexed.keyed_length] at wired
  have idx := MarkScan.runs w (Sparse.encode (z.get i))
  rw [first_mark,Sparse.length_encode] at idx
  have scan := idx.wire markPort (store p (vector w z) [] [] [])
  rw [mark_store,mark_store] at scan
  exact ((Control.locate wired).trans (Control.mark_scan scan)).mono (by unfold markFee; rw [show 1+m+1=m+2 by omega]; omega)

theorem binary_call (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code k)) (j : Fin k)
    (hm : m ≤ 2^w) (hc : c ≤ 2^w) :
    let p := prepared w k bw i
    let x := project z j
    let ok := zeroBinary (keyed (multiply bw x).1)
    Runs rule (.project .start) (store p (vector w z) [] [] (ProjectTape.position j.val))
      (.exit (if ok then .accept else .reject)) (store p (vector w z) (vector w (unary x)) [] [])
      (binaryFee (weight bw) m c w k) := by
  intro p x ok
  have projection := (ProjectTape.runs_field w z j).wire projectPort (setup p [])
  rw [project_store,project_store] at projection
  have work := (Pass.run bw (unary x) hc hm).wire (passPort true) (store p (vector w z) (vector w (unary x)) [] [])
  change Runs _ _ ((passPort true).put (store p (vector w z) (vector w (unary x)) [] [])
    (Pass.store p.edge (vector w (unary x)) p.bitZero [])) _
    ((passPort true).put (store p (vector w z) (vector w (unary x)) [] [])
      (Pass.store p.edge (vector w (unary x)) p.bitZero (vector w (multiply bw (unary x)).1))) _ at work
  rw [binary_store,binary_store,multiply_unary] at work
  have read := product_scan (w:=w) p (vector w z) (vector w (unary x)) (unary (multiply bw x).1)
  rw [zero_unary] at read
  have widthEq : w+1+3=w+4 := by omega
  rw [widthEq] at read
  exact ((Control.project projection).trans ((Control.binary work).trans (Control.binary_gate read))).mono
    (by unfold binaryFee; omega)

theorem reject (p : Prepared) (z x : List Cell) :
    Runs rule (.exit .reject) (store p z x [] []) done (store p z [] [] [.bit false]) (x.length+1) := by
  have h := (Exit.reject x).wire exitPort (setup p z)
  rw [exit_store,exit_store] at h
  exact Control.exit h

theorem accept (p : Prepared) (z x : List Cell) :
    Runs rule (.exit .accept) (store p z x [] []) done (store p z x [] [.bit true]) 1 := by
  have h := (Exit.accept x).wire exitPort (setup p z)
  rw [exit_store,exit_store] at h
  exact Control.exit h

end BitTape.Validate
