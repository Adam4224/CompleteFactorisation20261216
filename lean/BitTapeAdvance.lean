module

public import BitTapeAdvancePorts
public import BitTapeHalf

@[expose] public section

/-! One fixed controller for a scaled pair of sparse products on
prepared tapes. It overwrites its input vector, preserves both supports
and both diagonals, and empties every temporary tape. -/
namespace BitTape.Advance
open SparseSolverField (Seed)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseBitField (seedWord)
open BitSparseIndexed (advance scale multiply)
open BitTape.Pass (edgeTape vector zeroRows weight)
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 512
set_option maxRecDepth 22000
variable {m n k w : ℕ}
variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (d : Table m (Code k)) (e : Table n (Code k))

noncomputable def prepared (w : ℕ) : Prepared :=
  ⟨edgeTape w fw,zeroRows w k m,Half.diagonal s d,
   edgeTape w bw,zeroRows w k n,Half.diagonal s e⟩

def fee (fwSize bwSize m n w k : ℕ) :=
  Half.price bwSize n m w k+1+Half.price fwSize m n w k

theorem fee_le (u v m n w k : ℕ) :
    fee u v m n w k ≤ 101*(u+v+m+n+1)*(w+k+3)^2 := by
  unfold fee Half.price
  ring_nf
  omega

theorem run (hm : m≤2^w) (hn : n≤2^w) (x : Table m (Code k)) :
    let p := prepared s fw bw d e w
    Runs rule start (setup p (vector w x)) done
      (setup p (vector w (advance (seedWord s) fw bw d e x).1))
      (fee (weight fw) (weight bw) m n w k) :=
  follow (prepared s fw bw d e w) _ (vector w (scale (seedWord s) e (multiply bw x).1)) _
    (Half.run s bw e x hn hm) (Half.run s fw d _ hm hn)

theorem halts (hm : m≤2^w) (hn : n≤2^w) (x : Table m (Code k)) (p : ℕ) (r : Stream) :
    let a := prepared s fw bw d e w
    (compile rule done).Halts r (enter start (setup a (vector w x)) p)
      (enter done (setup a (vector w (advance (seedWord s) fw bw d e x).1)) p)
      (202*(weight fw+weight bw+m+n+1)*(w+k+3)^2) := by
  intro a
  have h := (run s fw bw d e hm hn x).mono (fee_le _ _ _ _ _ _)
  have result := h.halts stopped p r
  rwa [← Nat.mul_assoc,← Nat.mul_assoc] at result

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.Advance
#print axioms BitTape.Advance.halts
#print axioms BitTape.Advance.finite
