module

public import BitTapeGcd

@[expose] public section

/-! Classify a padded gcd without losing either the gcd or the modulus. -/
namespace BitTape.Order.Guard.Classify
open BitXHeap (encode value)
open BitTape.Pick.Scalar (num)

inductive Stack where
  | g | n | unit | proper | backG | backN
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.g,.n,.unit,.proper,.backG,.backN}
  complete i := by cases i <;> simp

inductive PC where
  | scan (first unit equal : Bool)
  | rewind
  | done
  deriving Fintype, DecidableEq

def store (g n u p rg rn : List Cell) : Store Stack Cell
  | .g => g
  | .n => n
  | .unit => u
  | .proper => p
  | .backG => rg
  | .backN => rn

def rule : Rule Stack Cell PC
  | .scan first unit equal,v =>
    match v .g,v .n with
    | some (.bit a),some (.bit b) =>
      (.scan false (unit && decide (a=first)) (equal && decide (a=b)), fun
        | .g | .n => .pop
        | .backG => .push (.bit a)
        | .backN => .push (.bit b)
        | _ => .stay)
    | _,_ => (.rewind,fun
      | .unit => .push (.bit unit)
      | .proper => .push (.bit (!unit && !equal))
      | _ => .stay)
  | .rewind,v =>
    match v .backG,v .backN with
    | some a,some b => (.rewind,fun
      | .g => .push a
      | .n => .push b
      | .backG | .backN => .pop
      | _ => .stay)
    | _,_ => (.done,fun _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def expected (first : Bool) : Nat -> List Bool
  | 0 => []
  | w+1 => first :: expected false w

private theorem expectation (f : Bool) (w : Nat) : expected f w = encode w f.toNat := by
  induction w generalizing f with
  | zero => rfl
  | succ w ih => cases f <;> simp [expected,encode,ih]

def marks (f u e : Bool) (x y : List Bool) : Bool × Bool :=
  (u && decide (x=expected f x.length),e && decide (x=y))

private theorem decide_pair (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by
  by_cases h : p <;> by_cases k : q <;> simp [h,k]

theorem scan (x y : List Bool) (len : x.length=y.length) (f u e : Bool) (rg rn : List Cell) :
    Runs rule (.scan f u e) (store (bits x) (bits y) [] [] rg rn) .rewind
      (store [] [] [.bit (marks f u e x y).1] [.bit (!(marks f u e x y).1 && !(marks f u e x y).2)]
        ((bits x).reverse++rg) ((bits y).reverse++rn)) (x.length+1) := by
  induction x generalizing y f u e rg rn with
  | nil =>
    have z : y=[] := List.length_eq_zero_iff.mp len.symm
    subst y
    cases f <;> cases u <;> cases e <;> exact Runs.one rfl (fun i=>by cases i <;> rfl)
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have h : Runs rule (.scan f u e) (store (bits (a::x)) (bits (b::y)) [] [] rg rn)
          (.scan false (u && decide (a=f)) (e && decide (a=b)))
          (store (bits x) (bits y) [] [] (.bit a::rg) (.bit b::rn)) 1 :=
        Runs.one rfl (fun i=>by cases i <;> rfl)
      have t := ih y (by simpa using len) false (u && decide (a=f)) (e && decide (a=b)) (.bit a::rg) (.bit b::rn)
      simpa only [marks,List.length_cons,expected,List.cons.injEq,decide_pair,Bool.and_assoc,
        bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_left_comm 1]
        using h.trans t

private theorem rewind (rg rn x y u p : List Cell) (len : rg.length=rn.length) :
    Runs rule .rewind (store x y u p rg rn) .done
      (store (rg.reverse++x) (rn.reverse++y) u p [] []) (rg.length+1) := by
  induction rg generalizing rn x y with
  | nil =>
    have z : rn=[] := List.length_eq_zero_iff.mp len.symm
    subst rn
    exact Runs.one rfl (fun i=>by cases i <;> rfl)
  | cons a rg ih =>
    cases rn with
    | nil => simp at len
    | cons b rn =>
      have h : Runs rule .rewind (store x y u p (a::rg) (b::rn)) .rewind (store (a::x) (b::y) u p rg rn) 1 :=
        Runs.one rfl (fun i=>by cases i <;> rfl)
      simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_left_comm 1]
        using h.trans (ih rn (a::x) (b::y) (by simpa using len))

def price (w : Nat) := 2*w+2

theorem runs {w g N : Nat} (hg : g<2^w) (hN : N<2^w) (one : 1<2^w) :
    Runs rule (.scan true true true) (store (num w g) (num w N) [] [] [] []) .done
      (store (num w g) (num w N) [.bit (decide (g=1))] [.bit (decide (g≠1 ∧ g≠N))] [] []) (price w) := by
  let x := encode w g
  let y := encode w N
  have eq (a b : Nat) (ha : a<2^w) (hb : b<2^w) : (encode w a=encode w b) ↔ a=b := by
    constructor
    · intro h
      simpa only [BitXHeap.value_encode ha,BitXHeap.value_encode hb] using congrArg value h
    · rintro rfl; rfl
  have j : (marks true true true x y).1 = decide (g=1) := by
    simp only [marks,Bool.true_and,x,BitXHeap.encode_length,expectation,Bool.toNat_true,eq g 1 hg one]
  have k : (marks true true true x y).2 = decide (g=N) := by simp [marks,x,y,eq g N hg hN]
  have tags : (!decide (g=1) && !decide (g=N)) = decide (g≠1 ∧ g≠N) := by
    by_cases h : g=1 <;> by_cases e : g=N <;> simp [h,e]
  have h := scan x y (by simp [x,y]) true true true [] []
  simp only [j,k,tags,List.append_nil] at h
  have t := rewind (bits x).reverse (bits y).reverse [] [] [.bit (decide (g=1))] [.bit (decide (g≠1 ∧ g≠N))]
    (by simp [bits,x,y])
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,Verify.bits_length] at t
  simpa only [num,Mod.Update.low_eq,x,y,BitXHeap.encode_length,price] using (h.trans t).mono (by simp only [x,BitXHeap.encode_length]; omega)

end BitTape.Order.Guard.Classify
