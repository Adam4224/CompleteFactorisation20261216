module

public import BitTapeScaleMathPass

@[expose] public section

/-! A full scan. Fuel comes from the current scalar itself. The delimiter
of an empty row produces one empty block, and no shift is attempted. -/
namespace BitTape.Column
open BitTape.ScaleMath (taps columnBlocks columns emitColumns emit_columns shiftBits)
open BitTape.ScaleRun (maskRow masks)
open BitTape.Sparse (encode length_encode)
open SparseBitPolynomial (Word)
open SparseSequentialBits (Tape)
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {k : ℕ}

theorem shift_length (ms u : List Bool) (len : ms.length = u.length) :
    (shiftBits ms u).length = u.length := by
  unfold shiftBits
  cases rev : u.reverse with
  | nil => simp [List.reverse_eq_nil_iff.mp rev]
  | cons r t =>
    have l : u.length=t.length+1 := by simpa using congrArg List.length rev
    simp [l,len]

theorem loop (ms u : List Bool) (len : ms.length = u.length) (p : ℕ) (le : p≤u.length)
    (s a z : L) :
    Run .test (bank s (bits ms) a [] (bits u) [] (tally p) z [])
        .start (bank s (bits ms) a [] [] [] []
          ((masks (emitColumns ms p u)).reverse++z) [])
        (p*(3*u.length+4)+u.length+2) := by
  induction p generalizing u z with
  | zero =>
    have t : Run .test (bank s (bits ms) a [] (bits u) [] (tally 0) z [])
        .erase (bank s (bits ms) a [] (bits u) [] [] (.mark::z) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact (t.trans (erase s (bits ms) a (bits u) (.mark::z))).mono (by simp [bits]; omega)
  | succ p ih =>
    have one := one_column ms u len (by omega) s a z p
    have eq := shift_length ms u len
    have r := ih (shiftBits ms u) (len.trans eq.symm) (by omega) ((maskRow u).reverse++z)
    rw [eq] at r
    rw [emitColumns,ScaleRun.masks_cons,List.reverse_append,List.append_assoc]
    exact (one.trans r).mono (by rw [Nat.succ_mul p]; omega)

def perScalar (k : ℕ) := 2*k+2+(k*(3*k+4)+k+2)

theorem one_scalar (field : Seed k) (x : Code k) (s a z : L) :
    let f := seedWord field
    Run .start (bank (maskRow (encode x)++s) (modulus k f) a [] [] [] [] z [])
        .start (bank s (modulus k f) ((maskRow (encode x)).reverse++a) [] [] [] []
          ((masks (columns f x)).reverse++z) []) (perScalar k) := by
  let f := seedWord field
  have t := begin_row (encode x) s (modulus k f) a z
  rw [length_encode] at t
  have h := loop (taps k f) (encode x) (by simp) k (by simp) s ((maskRow (encode x)).reverse++a) z
  rw [length_encode] at h
  dsimp only [f] at h
  rw [emit_columns] at h
  exact t.trans h

def serialized (f : Word) (d : Tape k) := (columnBlocks f d).flatMap masks

theorem many (field : Seed k) (d : Tape k) (a z : L) :
    let f := seedWord field
    Run .start (bank (source d) (modulus k f) a [] [] [] [] z [])
        .start (bank [] (modulus k f) ((source d).reverse++a) [] [] [] []
          ((serialized f d).reverse++z) []) (d.length*perScalar k) := by
  induction d generalizing a z with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .refl _ _
  | cons x d ih =>
    have h := one_scalar field x.2 (source d) a z
    have r := h.trans (ih ((maskRow (encode x.2)).reverse++a)
      ((masks (columns (seedWord field) x.2)).reverse++z))
    simp only [source,serialized,columnBlocks,List.map_cons,List.flatMap_cons,List.reverse_append,
      List.append_assoc,List.length_cons,Nat.succ_mul]
    exact r.mono (by omega)

theorem length_source (d : Tape k) : (source d).length = d.length * (k+1) := by
  induction d with
  | nil => simp [source]
  | cons x d ih =>
    change (maskRow (encode x.2) ++ source d).length = _
    rw [List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [maskRow,bits,Nat.add_comm]

theorem width_block (ms : List (List Bool)) (w : ∀ m∈ms, m.length=k) :
    (masks ms).length = ms.length * (k+1) + 1 := by
  induction ms with
  | nil => simp [masks]
  | cons m ms ih =>
    have b : (maskRow m).length = k+1 := by simp [maskRow,bits,w m List.mem_cons_self]
    rw [ScaleRun.masks_cons,List.length_append,b,ih (fun x h=>w x (List.mem_cons_of_mem _ h)),
      List.length_cons,Nat.succ_mul]
    omega

theorem length_serialized (f : Word) (d : Tape k) :
    (serialized f d).length = d.length * (k*(k+1)+1) := by
  induction d with
  | nil => simp [serialized,columnBlocks]
  | cons x d ih =>
    change (masks (columns f x.2) ++ serialized f d).length = _
    rw [List.length_append,width_block _ (ScaleMath.columns_width f x.2),
      ScaleMath.columns_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem length_modulus (k : ℕ) (f : Word) : (modulus k f).length=k := by
  simp [modulus,bits]

theorem run (field : Seed k) (d : Tape k) :
    let f := seedWord field
    Run .start (setup (source d) (modulus k f) [])
        .done (setup (source d) (modulus k f) (serialized f d)) (cost k d.length) := by
  have h := many field d [] []
  dsimp only at h
  rw [List.append_nil,List.append_nil] at h
  have q := h.trans (finish (source d) (modulus k (seedWord field)) (serialized (seedWord field) d))
  refine q.mono ?_
  rw [length_source,length_serialized]
  unfold perScalar cost
  nlinarith only [Nat.zero_le d.length,Nat.zero_le k,Nat.zero_le (d.length*k),
    Nat.zero_le (d.length*k*k), Nat.zero_le (k*k)]

end BitTape.Column
#print axioms BitTape.Column.run
