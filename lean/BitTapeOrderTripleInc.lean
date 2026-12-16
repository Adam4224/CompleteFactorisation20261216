module

public import BitTapeOrderSeedBank
public import BitTapeZeroBits
public import BitTapeModUpdate

@[expose] public section

/-! One fixed-width low-first counter. The active marker is replaced
only if increment did not overflow and the trial output is blank. -/
namespace BitTape.Order.Triples.Counter
open BitXHeap (encode value)
open BitTape.Order.Stream (L word record)

def carryOut (xs : List Bool) (c : Bool) := c && xs.all id

theorem bump_len (x : List Bool) (c : Bool) : (Zero.bump c x).length=x.length := by
  induction x generalizing c <;> simp [Zero.bump, *]

theorem bump_value (x : List Bool) (c : Bool) :
    value (Zero.bump c x)+2^x.length*(carryOut x c).toNat=value x+c.toNat := by
  induction x generalizing c with
  | nil => cases c <;> rfl
  | cons b x ih =>
    have h := ih (b && c)
    have bit : (b != c).toNat+2*(b && c).toNat=b.toNat+c.toNat := by cases b <;> cases c <;> decide
    have carry : carryOut (b :: x) c=carryOut x (b && c) := by
      simp [carryOut,Bool.and_assoc,Bool.and_left_comm]
    rw [carry]
    simp only [Zero.bump,List.length_cons,pow_succ,value]
    linear_combination 2*h+bit

def counter (d i : ℕ) : L := bits (low i d)

@[simp] theorem counter_length (d i : ℕ) : (counter d i).length=d := by simp [counter,low]

theorem carry_counter {d i : ℕ} (fit : i<2^d) :
    carryOut (low i d) true = decide (2 ^ d ≤ i + 1) := by
  let x := low i d
  have len : x.length=d := by simp [x,low]
  have v : value x=i := by rw [show x=low i d from rfl,Mod.Update.low_eq,BitXHeap.value_encode fit]
  have e := bump_value x true
  rw [len,v] at e
  have bc := BitXHeap.value_bound (Zero.bump true x)
  rw [bump_len,len] at bc
  change carryOut x true = _
  cases h : carryOut x true
  · simp only [h,Bool.toNat_false,Bool.toNat_true,mul_zero,add_zero] at e
    exact (decide_eq_false (by omega : ¬ (2 ^ d ≤ i + 1))).symm
  · simp only [h,Bool.toNat_true,mul_one] at e
    exact (decide_eq_true (by omega : 2 ^ d ≤ i + 1)).symm

theorem digits_encode (d i : ℕ) :
    (encode d i).map (fun b : Bool => (b.toNat:ℤ)) = PublicSquareSeedCounter.digits d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [encode,PublicSquareSeedCounter.digits,List.map_cons,ih]
    congr 1
    by_cases h : i%2=1
    · simp [h]
    · have z : i%2=0 := by omega
      simp [z]

namespace Inc

inductive Stack where
  | raw | back | active | result
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.raw,.back,.active,.result}
  complete i := by cases i <;> simp

inductive PC where
  | start
  | add (carry : Bool)
  | rewind (carry : Bool)
  | done
  deriving Fintype, DecidableEq

def store (x t a o : L) : Store Stack Cell
  | .raw => x
  | .back => t
  | .active => a
  | .result => o

def active (room : Bool) (o : L) : L := if room && o.isEmpty then [.mark] else []

def rule : Rule Stack Cell PC
  | .start,_ => (.add true,fun i=>if i=.active then .pop else .stay)
  | .add c,v =>
    match v .raw with
    | some (.bit b) => (.add (b && c),fun | .raw => .pop | .back => .push (.bit (b != c)) | _ => .stay)
    | _ => (.rewind c,fun _=>.stay)
  | .rewind c,v =>
    match v .back with
    | some b => (.rewind c,fun | .back => .pop | .raw => .push b | _ => .stay)
    | none => (.done,fun i=>if i=.active && (!c && (v .result).isNone) then .push .mark else .stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _ => rfl

private theorem scan (x : List Bool) (t o : L) (c : Bool) :
    Runs rule (.add c) (store (bits x) t [] o) (.rewind (carryOut x c))
      (store [] ((bits (Zero.bump c x)).reverse++t) [] o) (x.length+1) := by
  induction x generalizing t c with
  | nil => cases c <;> exact Runs.one rfl (fun _=>rfl)
  | cons b x ih =>
    have step : Runs rule (.add c) (store (bits (b::x)) t [] o) (.add (b&&c))
        (store (bits x) (.bit (b != c)::t) [] o) 1 := Runs.one rfl (fun i=>by cases i <;> rfl)
    have carry : carryOut (b::x) c=carryOut x (b&&c) := by simp [carryOut,Bool.and_assoc,Bool.and_left_comm]
    simpa [Zero.bump,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1,carry] using
      step.trans (ih (.bit (b != c)::t) (b&&c))

private theorem rewind (x t o : L) (c : Bool) :
    Runs rule (.rewind c) (store x t [] o) .done (store (t.reverse++x) [] (active (!c) o) o)
      (t.length+1) := by
  induction t generalizing x with
  | nil => cases c <;> cases o <;> exact Runs.one rfl (fun i=>by cases i <;> rfl)
  | cons b t ih =>
    have step : Runs rule (.rewind c) (store x (b::t) [] o) (.rewind c) (store (b::x) t [] o) 1 :=
      Runs.one rfl (fun i=>by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using step.trans (ih (b::x))

def price (d : ℕ) : ℕ := 2*d+3

theorem runs {d i : ℕ} (fit : i<2^d) (o : L) :
    Runs rule .start (store (counter d i) [] [.mark] o) .done
      (store (counter d (i+1)) [] (active (decide (i+1<2^d)) o) o) (price d) := by
  have z : Runs rule .start (store (counter d i) [] [.mark] o) (.add true)
      (store (counter d i) [] [] o) 1 := Runs.one rfl (fun i=>by cases i <;> rfl)
  have s := scan (low i d) [] o true
  simp only [List.append_nil] at s
  have t := rewind [] (bits (Zero.bump true (low i d))).reverse o (carryOut (low i d) true)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at t
  have room : (!(carryOut (low i d) true))=decide (i+1<2^d) := by
    rw [carry_counter fit]
    by_cases h : i+1<2^d
    · simp [h,not_le.mpr h]
    · simp [h,Nat.le_of_not_gt h]
  rw [room] at t
  have all := (z.trans s).trans t
  have b : Zero.bump true (low i d)=low (i+1) d := Zero.bump_low i d true
  rw [b] at all
  change Runs rule .start (store (counter d i) [] [.mark] o) .done
    (store (counter d (i+1)) [] (active (decide (i+1<2^d)) o) o) _
  simp only [Rect.bits_length,low,digits_length] at all
  exact all.mono (by unfold price; omega)

end Inc
end BitTape.Order.Triples.Counter
#print axioms BitTape.Order.Triples.Counter.Inc.runs
