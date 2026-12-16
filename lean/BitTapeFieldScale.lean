module

public import BitTapeFieldScaleMove

@[expose] public section

/-! Physical scaling of a stream of polynomial coefficients. Each iteration
is local to the current word and its operand. Both inputs are restored. -/
namespace BitTape.FieldScale
open BitTape.Field (word poly literal)
open SparseRecoveryCodec (Code PolyTape)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
set_option maxRecDepth 18000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4200000
variable {k : ℕ}

theorem walk (field : Seed k) (x : Code k) (ys : PolyTape k) (r z : L) :
    let f := seedWord field
    Runs loop Replay.While.start (frame (literal f) (word x) (poly ys) r z)
      Replay.While.done (frame (literal f) (word x) [] ((poly ys).reverse++r)
        ((poly (SparseRecoveryCodec.scale f x ys)).reverse++z)) (ys.length*unitPrice k+1) := by
  induction ys generalizing r z with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Replay.While.exit rfl
  | cons y ys ih =>
    have h := (once field x y (poly ys) r z).trans
      (ih ((word y).reverse++r) ((word (SparseSequentialBits.prod (seedWord field) x y)).reverse++z))
    dsimp only
    simp only [poly,SparseRecoveryCodec.scale,List.map_cons,List.flatMap_cons,List.reverse_append,
      List.append_assoc,List.length_cons,Nat.succ_mul ys.length]
    exact h.mono (by omega)

theorem priced (k n : ℕ) :
    n*unitPrice k+1+1+(n*(k+1)+1+(n*(k+1)+1)) ≤ price k n := by
  unfold unitPrice FieldMul.price price
  nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le (k*k),Nat.zero_le (k*k*k),
    Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le (n*k*k*k)]

theorem run (field : Seed k) (x : Code k) (ys : PolyTape k) :
    let f := seedWord field
    Runs rule start (setup (literal f) (word x) (poly ys) [])
      done (setup (literal f) (word x) (poly ys) (poly (SparseRecoveryCodec.scale f x ys)))
      (price k ys.length) := by
  let f := seedWord field
  let z := poly (SparseRecoveryCodec.scale f x ys)
  have h := walk field x ys [] []
  dsimp only at h
  rw [List.append_nil,List.append_nil] at h
  have a := restore (literal f) (word x) [] (poly ys).reverse z.reverse
  have b := unwind (literal f) (word x) (poly ys) z.reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Field.poly_length] at a b
  have nz : z.length=ys.length*(k+1) := by simp [z,SparseRecoveryCodec.scale]
  rw [nz] at b
  exact (h.follow (Replay.While.stopped _ _ _ _) (a.trans b)).mono (priced _ _)

theorem halts (s : Seed k) (x : Code k) (ys : PolyTape k) (p : ℕ) (r : Stream) :
    let f := seedWord s
    (compile rule done).Halts r
      (enter start (setup (literal f) (word x) (poly ys) []) p)
      (enter done (setup (literal f) (word x) (poly ys) (poly (SparseRecoveryCodec.scale f x ys))) p)
      (2*price k ys.length) :=
  (run s x ys).halts stopped p r

end BitTape.FieldScale
#print axioms BitTape.FieldScale.halts
