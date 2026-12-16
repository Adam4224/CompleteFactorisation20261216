module

public import BitTapeModInvMath
public import BitTapePickInitOne

@[expose] public section

/-! A retained width scan initializes a unit and zero on distinct tapes. -/
namespace BitTape.Mod.Inv.Seed
open BitTape.Pick.Scalar (num)

inductive Stack where
  | modulus | back | one | zero
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.modulus,.back,.one,.zero}
  complete i := by cases i <;> simp

inductive PC where
  | scan (first : Bool)
  | rewind
  | done
  deriving Fintype, DecidableEq

def store (n r u v : List Cell) : Store Stack Cell
  | .modulus => n
  | .back => r
  | .one => u
  | .zero => v

def save (c : Cell) (first : Bool) : Stack → Cmd Cell
  | .modulus => .pop
  | .back => .push c
  | .one => if first then .stay else .push (.bit false)
  | .zero => .push (.bit false)

def rule : Rule Stack Cell PC
  | .scan first,v =>
    match v .modulus with
    | some c => (.scan false,save c first)
    | none => (.rewind,fun i => if i = .one then .push (.bit true) else .stay)
  | .rewind,v =>
    match v .back with
    | some c => (.rewind,fun
      | .modulus => .push c
      | .back => .pop
      | _ => .stay)
    | none => (.done,fun _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

theorem scan (n r u v : List Cell) :
    Runs rule (.scan false) (store n r u v) .rewind
      (store [] (n.reverse ++ r) (.bit true :: (List.replicate n.length (.bit false) ++ u))
        (List.replicate n.length (.bit false) ++ v)) (n.length+1) := by
  induction n generalizing r u v with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c n ih =>
    have one : Runs rule (.scan false) (store (c :: n) r u v) (.scan false)
        (store n (c :: r) (.bit false :: u) (.bit false :: v)) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,List.replicate_succ',Nat.add_left_comm 1] using
      one.trans (ih (c :: r) (.bit false :: u) (.bit false :: v))

private theorem rewind (n r u v : List Cell) :
    Runs rule .rewind (store n r u v) .done (store (r.reverse ++ n) [] u v) (r.length+1) := by
  induction r generalizing n with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c r ih =>
    have one : Runs rule .rewind (store n (c :: r) u v) .rewind (store (c :: n) r u v) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: n))

def price (w : ℕ) := 2*w+2

theorem runs (n : ℕ) {w : ℕ} (pos : 0<w) :
    Runs rule (.scan true) (store (num w n) [] [] []) .done
      (store (num w n) [] (num w 1) (num w 0)) (price w) := by
  cases w with
  | zero => simp at pos
  | succ w =>
    let c := Cell.bit (decide (n%2=1))
    let ns := bits (BitXHeap.encode w (n/2))
    have len : ns.length=w := by simp [ns]
    have eq : num (w+1) n=c :: ns := by rw [num,Update.low_eq,BitXHeap.encode]; rfl
    have eo : num (w+1) 1=.bit true :: List.replicate w (.bit false) := by
      rw [num,Update.low_eq,BitXHeap.encode,show 1/2=0 by rfl,Verify.encode_zero]
      simp [bits]
    have ez : num (w+1) 0=List.replicate w (.bit false) ++ [.bit false] := by
      rw [num,Update.low_eq,Verify.encode_zero,List.replicate_succ']
      simp [bits]
    have a : Runs rule (.scan true) (store (c :: ns) [] [] []) (.scan false) (store ns [c] [] [.bit false]) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    have b := scan ns [c] [] [.bit false]
    rw [len,List.append_nil] at b
    have d := rewind [] (ns.reverse ++ [c]) (num (w+1) 1) (num (w+1) 0)
    rw [List.append_nil,←List.reverse_cons,List.reverse_reverse,List.reverse_cons,eo,ez] at d

    rw [eq,eo,ez]
    exact ((a.trans b).trans d).mono (by simp only [price,List.length_append,List.length_reverse,List.length_singleton,len]; omega)

end BitTape.Mod.Inv.Seed
