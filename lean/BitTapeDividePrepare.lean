module

public import BitTapeDivideRule

@[expose] public section

/-! Compute true lengths and leading coefficients before running division.
Only the trimmed divisor is stored in the working frame. -/
namespace BitTape.Divide.Prepare
open BitTape.Field (word poly literal)
open SparseRecoveryCodec (Code PolyTape degree? inverseCode shift plus)
open SparseRecoveryDivision (loop eliminate steps divide)
open SparseRecoveryEuclid (trim)
open SparseBitField (seedWord)
open SparseSequentialBits (prod)
open SparseSolverField (Seed)
set_option maxRecDepth 32000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 6000000
variable {k : ℕ}

def charge (k n m : ℕ) := (n+m+1)*(6000*(k+1)^4)

theorem priced (k n m y d e : ℕ) (hy : y≤n) (hd : d≤m) (he : e≤k+1) :
    Degree.price k n+1+Degree.price k m+1+
      (FieldInverse.price k+1+(y*(k+1)+e+(k+1)+4*(y+d)+6+1+
       (2*0+3*(n*(k+1))+4))) ≤ charge k n m := by
  calc
    _ ≤ Degree.price k n+1+Degree.price k m+1+
      (FieldInverse.price k+1+(n*(k+1)+(k+1)+(k+1)+4*(n+m)+6+1+
       (2*0+3*(n*(k+1))+4))) := by gcongr
    _ ≤ _ := by
      unfold Degree.price FieldInverse.price charge
      nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le m,
        Nat.zero_le (k*k),Nat.zero_le (k*k*k),Nat.zero_le (k*k*k*k),
        Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le (n*k*k*k),Nat.zero_le (n*k*k*k*k),
        Nat.zero_le (m*k),Nat.zero_le (m*k*k),Nat.zero_le (m*k*k*k),Nat.zero_le (m*k*k*k*k)]

theorem peak_len (a : PolyTape k) : (Degree.peak a).length ≤ k+1 := by
  unfold Degree.peak
  split <;> simp

theorem run (s : Seed k) (pos : 0<k) (a b : PolyTape k) {d : ℕ} (db : degree? b = some d) :
    let f := seedWord s
    let y := trim b
    let i := inverseCode f (y.getD d 0)
    Runs rule start (setup (literal f) (poly a) (poly b) [] [])
      done (bank (frame s a b y i d (steps a d) a [])) (charge k a.length b.length) := by
  let f := seedWord s
  let y := trim b
  let z := y.getD d 0
  let i := inverseCode f z
  let m : Mem := {f:=literal f,a:=poly a,b:=poly b}
  let w := {m with sel:=poly (trim a),c:=Degree.peak a,count:=marks (trim a).length}
  let v := {w with den:=poly y,t:=word z,high:=marks (d+1)}
  have ha := (Degree.run a).wire aDegreePort (bank m)
  rw [aDegree_put,aDegree_put] at ha
  have hb := (Degree.run b).wire bDegreePort (bank w)
  have eq : Degree.peak b = word z := by
    rw [Degree.peak_eq db]
    simp [z,y,trim,db,List.getD]
  rw [bDegree_put,bDegree_put,eq,Degree.length_trim db] at hb
  have hv := (FieldInverse.run s pos z).wire invertPort (bank v)
  rw [invert_put,invert_put] at hv
  have hc := Counter.run {v with inv:=word i} (poly (trim a)) (Degree.peak a)
    (word z) (trim a).length d
  rw [Counter.shifts] at hc
  have hp := (Pad.runs [] (poly a)).wire copyPort (bank (frame s a b y i d (steps a d) a []))
  rw [copy_put,copy_put] at hp
  have one := ha.follow (aDegreePort.stopped Degree.stopped) hb
  have two := hv.follow (invertPort.stopped FieldInverse.stopped) (hc.follow Counter.stopped hp)
  have full := one.follow (chain_stopped _ _ _ (bDegreePort.stopped Degree.stopped)) two
  simp only [Field.poly_length,Field.word_length,List.length_nil] at full
  exact full.mono (priced k a.length b.length (trim a).length d (Degree.peak a).length
    (BitSparseRecovery.trim_le a) (Degree.degree_lt db).le (peak_len a))

end BitTape.Divide.Prepare
#print axioms BitTape.Divide.Prepare.run
