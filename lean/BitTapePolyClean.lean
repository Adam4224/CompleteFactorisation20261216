module

public import BitTapePolyTurn

@[expose] public section

namespace BitTape.PolyTimes
open SparseRecoveryCodec (Code PolyTape plus times scale)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

namespace Turn

theorem clearC (q c a b y : L) :
    Runs rule .clearC (bank q c a b y []) .clearA (bank q [] a b y []) (c.length+1) := by
  induction c with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d c ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans ih).mono (by omega)

theorem clearA (q a b y : L) :
    Runs rule .clearA (bank q [] a b y []) .clearB (bank q [] [] b y []) (a.length+1) := by
  induction a with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d a ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans ih).mono (by omega)

theorem clearB (q b y : L) :
    Runs rule .clearB (bank q [] [] b y []) .save (bank q [] [] [] y []) (b.length+1) := by
  induction b with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d b ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans ih).mono (by omega)

theorem save (q y t : L) :
    Runs rule .save (bank q [] [] [] y t) .restore (bank q [] [] [] [] (y.reverse++t))
      (y.length+1) := by
  induction y generalizing t with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d y ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans (ih (d::t))).mono (by omega)

theorem restore (q a t : L) :
    Runs rule .restore (bank q [] a [] [] t) .done (setup q [] (t.reverse++a) [] [])
      (t.length+1) := by
  induction t generalizing a with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans (ih (d::a))).mono (by omega)

theorem clean (q c a b y : L) :
    Runs rule .clearC (setup q c a b y) .done (setup q [] y [] [])
      (c.length+a.length+b.length+2*y.length+5) := by
  have h := save q y []
  have g := restore q [] y.reverse
  rw [List.append_nil] at h
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  exact ((clearC q c a b y).trans ((clearA q a b y).trans
    ((clearB q b y).trans (h.trans g)))).mono (by omega)

end Turn
end BitTape.PolyTimes
#print axioms BitTape.PolyTimes.Turn.clean
