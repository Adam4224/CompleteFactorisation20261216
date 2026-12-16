module

public import BitTapeCompare
public import BitTapeModBranch

@[expose] public section

/-! Compare two equal-width binary streams and consume both. This
leaves exactly one Boolean digit for the next finite branch. -/
namespace BitTape.Compare.Equal

inductive Stack where
  | x | y | flag
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.x,.y,.flag}
  complete i := by cases i <;> simp

inductive PC where
  | scan (ok : Bool)
  | done
  deriving Fintype, DecidableEq

def store (x y f : List Cell) : Store Stack Cell
  | .x => x
  | .y => y
  | .flag => f

def rule : Rule Stack Cell PC
  | .scan ok,v =>
    match v .x,v .y with
    | some (.bit a),some (.bit b) =>
      (.scan (ok && decide (a=b)), fun | .x | .y => .pop | .flag => .stay)
    | none,none => (.done,fun | .flag => .push (.bit ok) | _ => .stay)
    | _,_ => (.done,fun | .flag => .push (.bit false) | _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

theorem runs (x y : List Bool) (fit : x.length=y.length) (ok : Bool) :
    Runs rule (.scan ok) (store (bits x) (bits y) []) .done (store [] [] [.bit (ok && decide (x=y))])
      (x.length+1) := by
  induction x generalizing y ok with
  | nil =>
    have hy := List.length_eq_zero_iff.mp fit.symm
    subst y
    cases ok <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons a x ih =>
    cases y with
    | nil => simp at fit
    | cons b y =>
      have step : Runs rule (.scan ok) (store (bits (a :: x)) (bits (b :: y)) [])
          (.scan (ok && decide (a=b))) (store (bits x) (bits y) []) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have more := ih y (by simpa using fit) (ok && decide (a=b))
      have d : decide (a=b ∧ x=y) = (decide (a=b) && decide (x=y)) := by
        by_cases h : a=b <;> by_cases g : x=y <;> simp [h,g]
      simpa only [List.cons.injEq,d,Bool.and_assoc,List.length_cons,Nat.add_assoc,Nat.add_left_comm 1] using step.trans more

end BitTape.Compare.Equal
