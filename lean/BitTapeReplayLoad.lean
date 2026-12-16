module

public import BitTapeReplay
public import BitTapeReplayLoadPorts
public import BitTapeFieldCore

@[expose] public section

/-! Prepare each replay coefficient directly from its literal bits.
The original polynomial and field word survive the complete run. -/
namespace BitTape.ReplayLoad
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 65536

open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code PolyTape)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitSparseIndexed (combine tabulate replay advance)
open Pass (vector weight)
open Sparse (encode)
variable {m n k w : ℕ}

open BitTape.Field (literal poly)

theorem load (s : Seed k) (p : PolyTape k) :
    Runs MaskPrepare.rule MaskPrepare.start (MaskPrepare.setup (poly p) (literal (seedWord s)) [])
      MaskPrepare.done (MaskPrepare.setup (poly p) (literal (seedWord s)) (Replay.coeffs s p))
      (MaskPrepare.price k p.length) := by
  have h := MaskPrepare.run s (p.map (fun x=>(0,x)))
  dsimp only at h
  simp only [Column.source,List.flatMap_map,MaskGen.result,ScaleMath.blocks,
    List.map_map,Function.comp_def,List.length_map] at h
  simp only [Replay.coeffs,List.flatMap_map]
  exact h

variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (d : Table m (Code k)) (e : Table n (Code k))


theorem run (hm : m≤2^w) (hn : n≤2^w) (p : PolyTape k) (x : Table m (Code k)) :
    let u := Advance.prepared s fw bw d e w
    let f := literal (seedWord s)
    Runs rule start (setup u (vector w x) f (poly p))
      done (setup u (vector w (replay (seedWord s) fw bw d e p x).1) f (poly p))
      (price (weight fw) (weight bw) m n w k p.length) := by
  intro u f
  have init := (load s p).wire loadPort (setup u (vector w x) f (poly p))
  have exec := (Replay.run s fw bw d e hm hn p x).wire runPort (setup u [] f (poly p))
  unfold f u at init exec
  rw [load_store,load_store] at init
  rw [run_store,run_store] at exec
  exact init.follow (loadPort.stopped MaskPrepare.stopped) exec

theorem halts (hm : m≤2^w) (hn : n≤2^w) (p : PolyTape k) (x : Table m (Code k))
    (i : ℕ) (r : Stream) :
    let u := Advance.prepared s fw bw d e w
    let f := literal (seedWord s)
    (compile rule done).Halts r
      (enter start (setup u (vector w x) f (poly p)) i)
      (enter done (setup u (vector w (replay (seedWord s) fw bw d e p x).1) f (poly p)) i)
      (500*(p.length+1)*(weight fw+weight bw+m+n+1)*(w+k+3)^3) := by
  intro u f
  exact ((run s fw bw d e hm hn p x).toMachine stopped i r).mono
    (price_le _ _ _ _ _ _ _) |>.halts (by simp [compile,enter])

end BitTape.ReplayLoad
#print axioms BitTape.ReplayLoad.halts
