module

public import BitTapeHalfPorts
public import BitTapePassProduct
public import BitTapeScaleRun

@[expose] public section

/-! One scaled product consumes a vector, clears its intermediate
material and leaves the prepared support and diagonal data intact. -/
namespace BitTape.Half
open SparseSolverField (Seed)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseBitField (seedWord)
open BitSparseIndexed (keyed keyed_length scale multiply scale_value)
open BitTape.Pass (edgeTape vector zeroRows weight)
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000
variable {m n w k : ℕ}

noncomputable def diagonal (s : Seed k) (d : Table m (Code k)) :=
  (ScaleMath.blocks (seedWord s) (keyed d)).flatMap ScaleRun.masks

def price (e m n w k : ℕ) := 50*(e+m+n+1)*(w+k+3)^2

theorem price_ok (e m n w k : ℕ) :
    Pass.price e m n w k + 1 +
      (4+m*ScaleRun.fee w k+1+(n*(w+k+3)+m*(w+k+3)+2)) ≤ price e m n w k := by
  unfold Pass.price ScaleRun.fee price
  ring_nf
  omega

theorem vector_size (w : ℕ) (x : Table m (Code k)) :
    (vector w x).length = m*(w+k+3) := by
  rw [vector,Sparse.output_length,keyed_length]

theorem run (s : Seed k) (a : Table m (List (Fin n))) (d : Table m (Code k)) (x : Table n (Code k))
    (hm : m≤2^w) (hn : n≤2^w) :
    let e := edgeTape w a
    let z := zeroRows w k m
    let g := diagonal s d
    Runs rule start (store e z g (vector w x) [] []) done
      (store e z g [] [] (vector w (scale (seedWord s) d (multiply a x).1)))
      (price (weight a) m n w k) := by
  intro e z g
  let b := (multiply a x).1
  let y := scale (seedWord s) d b
  let base := store e z g (vector w x) [] []
  have p := (Pass.run a x hm hn).wire passPort base
  have q := ScaleRun.scale_run s w (d:=keyed d) (x:=keyed b) (by simp)
  rw [←scale_value,keyed_length] at q
  have t := q.wire scalePort base
  have c := (Erase.run (vector w x) (vector w b)).wire clearPort (store e z g [] [] (vector w y))
  simp only [base,e,z,pass_store] at p
  change Runs _ _ (scalePort.put (store e z g (vector w x) [] []) (ScaleRun.setup (vector w b) g []))
    _ (scalePort.put (store e z g (vector w x) [] []) (ScaleRun.setup (vector w b) g (vector w y))) _ at t
  rw [scale_store,scale_store] at t
  rw [clear_store,clear_store,vector_size,vector_size] at c
  exact (p.follow (passPort.stopped Pass.stopped)
    (t.follow (scalePort.stopped ScaleRun.stopped) c)).mono (price_ok _ _ _ _ _)

end BitTape.Half
#print axioms BitTape.Half.run
