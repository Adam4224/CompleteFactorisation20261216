module

public import BitTapeFieldCore

@[expose] public section

/-! Binary polynomial addition. Records of the same field width
align under a lockstep scan until one polynomial ends. The remaining
input is copied unchanged, including all end markers. -/
namespace BitTape.PolyPlus
set_option autoImplicit false
set_option maxRecDepth 8192
open SparseRecoveryCodec (Code PolyTape plus)
open BitTape.Field (word poly)
variable {k : ℕ}


abbrev L := List Cell

inductive Stack where
  | left | right | dst | oldLeft | oldRight | buffer
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.left,.right,.dst,.oldLeft,.oldRight,.buffer},by intro i; cases i <;> simp⟩

def bank {α : Type} (x y d a b o : α) : Stack → α
  | .left => x
  | .right => y
  | .dst => d
  | .oldLeft => a
  | .oldRight => b
  | .buffer => o

def setup (x y d : L) : Store Stack Cell := bank x y d [] [] []

inductive PC where
  | scan | backLeft | backRight | emit | stop
  deriving DecidableEq, Repr

instance : Fintype PC :=
  ⟨{.scan,.backLeft,.backRight,.emit,.stop},by intro i; cases i <;> simp⟩

def start := PC.scan
def done := PC.stop
def idle : Stack → Cmd Cell := fun _=>.stay

def combine : Cell → Cell → Cell
  | .bit x,.bit y => .bit (x ^^ y)
  | _,_ => .last

def rule : Rule Stack Cell PC
  | .scan,h =>
    match h .left,h .right with
    | some x,some y =>
      (.scan,bank .pop .pop .stay (.push x) (.push y) (.push (combine x y)))
    | some x,none => (.scan,bank .pop .stay .stay (.push x) .stay (.push x))
    | none,some y => (.scan,bank .stay .pop .stay .stay (.push y) (.push y))
    | none,none => (.backLeft,idle)
  | .backLeft,h =>
    match h .oldLeft with
    | some x => (.backLeft,bank (.push x) .stay .stay .pop .stay .stay)
    | none => (.backRight,idle)
  | .backRight,h =>
    match h .oldRight with
    | some y => (.backRight,bank .stay (.push y) .stay .stay .pop .stay)
    | none => (.emit,idle)
  | .emit,h =>
    match h .buffer with
    | some d => (.emit,bank .stay .stay (.push d) .stay .stay .pop)
    | none => (.stop,idle)
  | .stop,_ => (.stop,idle)

theorem stopped : Stopped rule done := fun _=>rfl

def blend : L → L → L
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys => combine x y::blend xs ys

theorem blend_len (x y : L) : (blend x y).length ≤ x.length+y.length := by
  induction x generalizing y with
  | nil => simp [blend]
  | cons c x ih =>
    cases y with
    | nil => simp [blend]
    | cons e y =>
      have h := ih y
      rw [blend,List.length_cons,List.length_cons,List.length_cons]
      omega

theorem blend_bits {u v : List Bool} (len : u.length=v.length) (x y : L) :
    blend (ScaleRun.maskRow u++x) (ScaleRun.maskRow v++y) =
      ScaleRun.maskRow (List.zipWith Bool.xor u v) ++ blend x y := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => simp at len
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      simp only [ScaleRun.mask_cons,List.cons_append,blend,List.zipWith_cons_cons,
        ih (Nat.succ.inj len)]
      rfl

theorem blend_poly (a b : PolyTape k) : blend (poly a) (poly b) = poly (plus a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons u a ih =>
    cases b with
    | nil =>
      change blend (word u++poly a) [] = _
      cases h : word u++poly a <;> simp [plus,show poly (u::a) = word u++poly a from rfl,h,blend]
    | cons v b =>
      change blend (word u++poly a) (word v++poly b) = word (u+v)++poly (plus a b)
      rw [word,word,word,blend_bits ((Sparse.length_encode u).trans (Sparse.length_encode v).symm),
        ←Sparse.encode_add,ih]

end BitTape.PolyPlus
#print axioms BitTape.PolyPlus.blend_poly
