module

public import BitTapeReplayForward

@[expose] public section

/-! The replay kernel occupies fourteen tapes and consumes one
coefficient matrix per iteration. It returns a ready keyed vector. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16384

open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code PolyTape)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitSparseIndexed (combine tabulate replay advance)
open Pass (vector weight)
open Sparse (encode)
variable {m n k w : ℕ}

variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (d : Table m (Code k)) (e : Table n (Code k))


theorem run (hm : m≤2^w) (hn : n≤2^w) (p : PolyTape k) (x : Table m (Code k)) :
    let u := Advance.prepared s fw bw d e w
    Runs rule start (setup u (vector w x) (coeffs s p))
      done (setup u (vector w (replay (seedWord s) fw bw d e p x).1) [])
      (price (weight fw) (weight bw) m n w k p.length) := by
  intro u
  let y := (forward s fw bw d e p x (zero m k)).1
  let z := (replay (seedWord s) fw bw d e p x).1
  have init := (Frame.initial w x).wire framePort (setup u [] (coeffs s p))
  rw [frame_store,frame_store] at init
  have walk := forward_run s fw bw d e hm hn p x (zero m k)
  dsimp only at walk
  rw [forward_zero] at walk
  have clean := (Frame.finish (x:=vector w y) (z:=vector w z)
    (by rw [Half.vector_size,Half.vector_size])).wire framePort (setup u [] [])
  rw [frame_store,frame_store,Half.vector_size] at clean
  have core := walk.follow (While.stopped none step next endStep) clean
  have full := init.follow (framePort.stopped Frame.stopped) core
  exact full.mono (by unfold price; omega)

theorem halts (hm : m≤2^w) (hn : n≤2^w) (p : PolyTape k) (x : Table m (Code k))
    (i : ℕ) (r : Stream) :
    let u := Advance.prepared s fw bw d e w
    (compile rule done).Halts r
      (enter start (setup u (vector w x) (coeffs s p)) i)
      (enter done (setup u (vector w (replay (seedWord s) fw bw d e p x).1) []) i)
      (260*(p.length+1)*(weight fw+weight bw+m+n+1)*(w+k+3)^2) := by
  intro u
  exact ((run s fw bw d e hm hn p x).toMachine stopped i r).mono
    (price_le _ _ _ _ _ _ _) |>.halts (by simp [compile,enter])

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.Replay
#print axioms BitTape.Replay.run
#print axioms BitTape.Replay.halts
