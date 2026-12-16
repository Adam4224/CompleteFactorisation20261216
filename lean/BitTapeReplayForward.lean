module

public import BitTapeReplayPorts

@[expose] public section

/-! Evaluate a right-associated replay with a left-to-right running
sum. Only addition is reassociated. The current Krylov vector advances
in the same order as the indexed source. -/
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


noncomputable def forward : PolyTape k → Table m (Code k) → Table m (Code k) →
    Table m (Code k) × Table m (Code k)
  | [], x, z => (x,z)
  | a::p, x, z => forward p (advance (seedWord s) fw bw d e x).1
      (combine (seedWord s) a x z)

theorem forward_value (p : PolyTape k) (x z : Table m (Code k)) (i : Fin m) :
    (forward s fw bw d e p x z).2.get i =
      (replay (seedWord s) fw bw d e p x).1.get i + z.get i := by
  induction p generalizing x z with
  | nil => simp [forward,replay]
  | cons a p ih =>
    rw [forward,ih,replay]
    simp only [combine,BitSparseIndexed.get_tabulate]
    ac_rfl

theorem forward_zero (w : ℕ) (p : PolyTape k) (x : Table m (Code k)) :
    vector w (forward s fw bw d e p x (zero m k)).2 =
      vector w (replay (seedWord s) fw bw d e p x).1 := by
  have h : (forward s fw bw d e p x (zero m k)).2.get =
      (replay (seedWord s) fw bw d e p x).1.get := by
    funext i
    rw [forward_value,zero,BitSparseIndexed.get_tabulate,add_zero]
  unfold vector BitSparseIndexed.keyed
  rw [h]


theorem one (hm : m≤2^w) (hn : n≤2^w) (a : Code k) (x z : Table m (Code k)) (r : L) :
    let u := Advance.prepared s fw bw d e w
    Runs step next (store u (vector w x) (vector w z) (mask s a++r))
      endStep (store u (vector w (advance (seedWord s) fw bw d e x).1)
        (vector w (combine (seedWord s) a x z)) r)
      (tick (weight fw) (weight bw) m n w k) := by
  intro u
  let z' := vector w (combine (seedWord s) a x z)
  have add := (Add.run s a w x z r).wire addPort (setup u [] [])
  have adv := (Advance.run s fw bw d e hm hn x).wire advPort (store u [] z' r)
  rw [add_store,add_store] at add
  unfold u at adv
  rw [adv_store,adv_store] at adv
  exact add.follow (addPort.stopped Add.stopped) adv


theorem forward_run (hm : m≤2^w) (hn : n≤2^w) (p : PolyTape k)
    (x z : Table m (Code k)) :
    let u := Advance.prepared s fw bw d e w
    let final := forward s fw bw d e p x z
    Runs loop While.start (store u (vector w x) (vector w z) (coeffs s p))
      While.done (store u (vector w final.1) (vector w final.2) [])
      (p.length*(tick (weight fw) (weight bw) m n w k+2)+1) := by
  intro u
  induction p generalizing x z with
  | nil =>
    simp only [forward,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact While.exit (P:=step) (q:=next) (r:=endStep) (i:=none)
      (m:=store u (vector w x) (vector w z) []) rfl
  | cons a p ih =>
    have step := one s fw bw d e hm hn a x z (coeffs s p)
    have nonempty : store u (vector w x) (vector w z) (mask s a++coeffs s p) none≠[] := by
      intro h
      change mask s a++coeffs s p=[] at h
      have len := congrArg List.length h
      rw [List.length_append,mask_length,List.length_nil] at len
      omega
    have first := While.once nonempty step_stopped step
    have rest := ih (advance (seedWord s) fw bw d e x).1 (combine (seedWord s) a x z)
    rw [List.length_cons,Nat.succ_mul p.length]
    exact (first.trans rest).mono (by omega)

end BitTape.Replay
#print axioms BitTape.Replay.forward_zero
#print axioms BitTape.Replay.forward_run
