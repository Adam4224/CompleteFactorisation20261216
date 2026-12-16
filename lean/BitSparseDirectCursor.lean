module

public import BitSparseCoreMounted
public import ReachedNativePublicReader

@[expose] public section

/-! Astra 6.2. The public sparse continuation has a direct stopped cursor.
The fair tree remains available for the probability law. The cursor reads
one reached prefix and gives the same result and suffix on every word. -/
namespace BitSparseDirectCursor

open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open NativeMixedLedger NativeObservedArchive LiteralReachedArchive
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000

def solve {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (p : Outcome N W) (bits : List Bool) :
    Option (ReachedPublicCursor.Public N s×List Bool) :=
  let width := ReachedNativePublicReader.quota F pack rows j p
  match KalaiExactCoin.readWord width bits with
  | none => none
  | some (front,tail) =>
    some ((BitSparseCoreMounted.afterPivot F pack rows j (KalaiExactCoin.encode width front) p).1,tail)

/-- In particular, an incomplete prefix is the same reader exhaustion,
and a returned proper divisor bypasses the sparse packet altogether. -/
theorem solve_value {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (p : Outcome N W) (bits : List Bool) :
    solve F pack rows j p bits=(ReachedNativePublicReader.solve F pack rows j p).read bits := by
  simp only [solve,ReachedNativePublicReader.solve,ReachedActualSparseWidth.readPrefix,
    execute_bind,FairKalaiIndex.word_read,BitSparseCoreMounted.afterPivot_value]
  cases KalaiExactCoin.readWord (ReachedNativePublicReader.quota F pack rows j p) bits with
  | none => rfl
  | some result => cases result; rfl

theorem solve_length {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (p : Outcome N W) {bits tail : List Bool}
    {answer : ReachedPublicCursor.Public N s} (done : solve F pack rows j p bits=some (answer,tail)) :
    tail.length+ReachedNativePublicReader.quota F pack rows j p=bits.length := by
  unfold solve at done
  dsimp only at done
  split at done
  · contradiction
  · rename_i _front remaining read
    have tailEq : remaining=tail := congrArg Prod.snd (Option.some.inj done)
    rw [←tailEq]
    exact KalaiExactCoin.read_word_length read

theorem failed {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool) :
    solve F pack rows j .failed bits=some (.failed,bits) := rfl

theorem factor {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool) (d : ℕ)
    (proper : 1<d ∧ d<N ∧ d∣N) : solve F pack rows j (.factor d proper) bits=some (.factor d proper,bits) := rfl

def leaves {A : Type*} : Reader A→ℕ
  | .done _ => 1
  | .draw l r => leaves l+leaves r

theorem leaves_bind_one {A B : Type*} (r : Reader A) (k : A→Reader B)
    (single : ∀a,leaves (k a)=1) : leaves (r.bind k)=leaves r := by
  induction r with
  | done a => exact single a
  | draw l r hl hr => simp only [Reader.bind,leaves,hl,hr]

theorem word_leaves (w : ℕ) : leaves (FairKalaiIndex.word w)=2^w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have first : leaves ((FairKalaiIndex.word w).bind (fun a=>.done (false,a)))=2^w :=
      (leaves_bind_one (FairKalaiIndex.word w) (fun a=>.done (false,a)) (fun _=>rfl)).trans ih
    have second : leaves ((FairKalaiIndex.word w).bind (fun a=>.done (true,a)))=2^w :=
      (leaves_bind_one (FairKalaiIndex.word w) (fun a=>.done (true,a)) (fun _=>rfl)).trans ih
    exact (congrArg₂ (· + ·) first second).trans (by rw [pow_succ,Nat.mul_two])

theorem prefix_leaves (w : ℕ) : leaves (ReachedActualSparseWidth.readPrefix w)=2^w :=
  (leaves_bind_one (FairKalaiIndex.word w) (fun a=>.done (KalaiExactCoin.encode w a)) (fun _=>rfl)).trans (word_leaves w)

theorem depth_bind_zero {A B : Type*} (r : Reader A) (k : A→Reader B)
    (zero : ∀a,(k a).depth=0) : (r.bind k).depth=r.depth := by
  induction r with
  | done a => exact zero a
  | draw l r hl hr => simp only [Reader.bind,Reader.depth,hl,hr]

theorem word_depth (w : ℕ) : (FairKalaiIndex.word w).depth=w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have first : ((FairKalaiIndex.word w).bind (fun a=>.done (false,a))).depth=w :=
      (depth_bind_zero (FairKalaiIndex.word w) (fun a=>.done (false,a)) (fun _=>rfl)).trans ih
    have second : ((FairKalaiIndex.word w).bind (fun a=>.done (true,a))).depth=w :=
      (depth_bind_zero (FairKalaiIndex.word w) (fun a=>.done (true,a)) (fun _=>rfl)).trans ih
    exact congrArg Nat.succ ((congrArg₂ max first second).trans (max_self w))

theorem prefix_depth (w : ℕ) : (ReachedActualSparseWidth.readPrefix w).depth=w :=
  (depth_bind_zero (FairKalaiIndex.word w) (fun a=>.done (KalaiExactCoin.encode w a)) (fun _=>rfl)).trans (word_depth w)

end BitSparseDirectCursor
set_option linter.hashCommand false in
#print axioms BitSparseDirectCursor.solve_value
set_option linter.hashCommand false in
#print axioms BitSparseDirectCursor.prefix_leaves
set_option linter.hashCommand false in
#print axioms BitSparseDirectCursor.solve_length
set_option linter.hashCommand false in
#print axioms BitSparseDirectCursor.prefix_depth
