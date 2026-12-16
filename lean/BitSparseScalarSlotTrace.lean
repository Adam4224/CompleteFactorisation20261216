module

public import BitSparseCorePrice

@[expose] public section

/-! Astra 6.2. Evaluating and counting the linked-list routines used inside
the materialized resident field words. A slot carries a bounded number of
binary coefficient actions. Address and counter bit prices are separate. -/
namespace BitSparseScalarSlotTrace

open SparseBitPolynomial (Word)
open BitSparseCorePrice (Packed unpack pack unpackWordVisits)
set_option autoImplicit false
set_option maxHeartbeats 4200000

abbrev Run (A : Type) := A × ℕ

def getRun : ℕ → Word → Run (ZMod 2)
  | _,[] => (0,1)
  | 0,x::_ => (x,1)
  | i+1,_::xs =>
    let t := getRun i xs
    (t.1,t.2+1)

theorem get_run (i : ℕ) (a : Word) :
    getRun i a=(a.getD i 0,min (i+1) (a.length+1)) := by
  induction a generalizing i with
  | nil => simp [getRun,List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [getRun,List.getD]
    | succ i => simp [getRun,ih,List.getD_cons_succ,Nat.succ_min_succ]

def addRun : Word → Word → Run Word
  | [],b => (b,0)
  | a,[] => (a,0)
  | x::a,y::b =>
    let t := addRun a b
    ((x+y)::t.1,t.2+1)

theorem add_run (a b : Word) : addRun a b=(SparseBitPolynomial.add a b,min a.length b.length) := by
  induction a generalizing b with
  | nil => simp [addRun,SparseBitPolynomial.add]
  | cons x xs ih =>
    cases b with
    | nil => simp [addRun,SparseBitPolynomial.add]
    | cons y ys => simp [addRun,ih,SparseBitPolynomial.add,Nat.succ_min_succ]

def scaleRun (x : ZMod 2) : Word → Run Word
  | [] => ([],0)
  | a::as =>
    let t := scaleRun x as
    ((x*a)::t.1,t.2+1)

theorem scale_run (x : ZMod 2) (a : Word) : scaleRun x a=(SparseBitPolynomial.scale x a,a.length) := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [scaleRun,ih,SparseBitPolynomial.scale]

def mulRun (b : Word) : Word → Run Word
  | [] => ([],1)
  | x::a =>
    let tail := mulRun b a
    let scaled := scaleRun x b
    let joined := addRun scaled.1 (0::tail.1)
    (joined.1,tail.2+scaled.2+joined.2+2)

theorem mul_value (b a : Word) : (mulRun b a).1=SparseBitPolynomial.mul a b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [mulRun,scale_run,add_run,Prod.fst,ih,SparseBitPolynomial.mul]

theorem mul_slots (b a : Word) : (mulRun b a).2≤SparseBitCharges.mulSlots b a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [mulRun,scale_run,add_run,Prod.fst,Prod.snd,SparseBitCharges.mulSlots,
      SparseBitPolynomial.scale,List.length_map]
    omega

def shiftRun (a : Word) : ℕ→Run Word
  | 0 => (a,0)
  | j+1 =>
    let t := shiftRun a j
    (0::t.1,t.2+2)

theorem shift_run (a : Word) (j : ℕ) : shiftRun a j=(SparseBitPolynomial.shift j a,2*j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [shiftRun,ih,SparseBitPolynomial.shift,List.replicate_succ,Nat.mul_succ]

def cancelRun (f : Word) (w j : ℕ) (a : Word) : Run Word :=
  let x := getRun (w+j) a
  let y := scaleRun x.1 f
  let z := shiftRun y.1 j
  let out := addRun a z.1
  (out.1,1+x.2+y.2+z.2+out.2)

theorem cancel_value (f : Word) (w j : ℕ) (a : Word) :
    (cancelRun f w j a).1=SparseBitPolynomial.cancel f w j a := by
  simp only [cancelRun,get_run,scale_run,shift_run,add_run,Prod.fst,SparseBitPolynomial.cancel]

theorem cancel_slots (f : Word) (w j : ℕ) (a : Word) :
    (cancelRun f w j a).2≤SparseBitCharges.cancelSlots f w j a := by
  simp only [cancelRun,get_run,scale_run,shift_run,add_run,Prod.fst,Prod.snd,SparseBitCharges.cancelSlots]
  have index := Nat.min_le_left (w+j+1) (a.length+1)
  have add := Nat.min_le_left a.length
    (SparseBitPolynomial.shift j (SparseBitPolynomial.scale (a.getD (w+j) 0) f)).length
  omega

def takeRun : ℕ → Word → Run Word
  | 0,_ => ([],0)
  | _+1,[] => ([],0)
  | i+1,x::xs =>
    let out := takeRun i xs
    (x::out.1,out.2+1)

theorem take_run (i : ℕ) (a : Word) : takeRun i a=(a.take i,min i a.length) := by
  induction i generalizing a with
  | zero => simp [takeRun]
  | succ i ih => cases a <;> simp [takeRun,ih,Nat.succ_min_succ]

def reduceRun (f : Word) (w : ℕ) : ℕ → Word → Run Word
  | 0,a =>
    let out := takeRun w a
    (out.1,out.2+1)
  | i+1,a =>
    let step := cancelRun f w i a
    let out := reduceRun f w i step.1
    (out.1,step.2+out.2)

theorem reduce_value (f : Word) (w i : ℕ) (a : Word) :
    (reduceRun f w i a).1=SparseBitPolynomial.reduce f w i a := by
  induction i generalizing a with
  | zero => simp only [reduceRun,take_run,Prod.fst,SparseBitPolynomial.reduce]
  | succ i ih => simp only [reduceRun,Prod.fst,ih,cancel_value,SparseBitPolynomial.reduce]

theorem reduce_slots (f : Word) (w i : ℕ) (a : Word) :
    (reduceRun f w i a).2≤SparseBitCharges.reduceSlots f w i a := by
  induction i generalizing a with
  | zero => simpa only [reduceRun,take_run,Prod.snd,SparseBitCharges.reduceSlots] using
      Nat.add_le_add_right (Nat.min_le_right w a.length) 1
  | succ i ih =>
    simp only [reduceRun,Prod.snd,SparseBitCharges.reduceSlots]
    exact Nat.add_le_add (cancel_slots f w i a) (by simpa only [cancel_value] using ih (cancelRun f w i a).1)

def mulModRun (f : Word) (w : ℕ) (a b : Word) : Run Word :=
  let z := mulRun b a
  let length := z.1.length
  let r := reduceRun f w (length-w) z.1
  (r.1,z.2+(length+1)+r.2)

theorem mul_mod_value (f : Word) (w : ℕ) (a b : Word) :
    (mulModRun f w a b).1=SparseBitPolynomial.mulMod f w a b := by
  simp only [mulModRun,Prod.fst,reduce_value,mul_value,SparseBitPolynomial.mulMod]

theorem mul_mod_slots (f : Word) (w : ℕ) (a b : Word) (hf : f.length≤w+1)
    (ha : a.length≤w) (hb : b.length≤w) : (mulModRun f w a b).2≤40*(w+1)^2 := by
  let z := SparseBitPolynomial.mul a b
  have length : z.length≤2*w := (SparseBitPolynomial.length_mul a b).trans (by omega)
  have payload := SparseBitCharges.mulMod_slots f w a b hf ha hb
  change SparseBitCharges.mulSlots b a+SparseBitCharges.reduceSlots f w (z.length-w) z≤_ at payload
  have measured := Nat.add_le_add (mul_slots b a) (reduce_slots f w (z.length-w) z)
  simp only [mulModRun,Prod.snd,mul_value]
  change (mulRun b a).2+(z.length+1)+(reduceRun f w (z.length-w) z).2≤_
  nlinarith only [length,payload,measured,Nat.zero_le w,Nat.zero_le (w*w)]

def powerRun (f : Word) (w : ℕ) (a : Word) : ℕ→Run Word
  | 0 => ([1],1)
  | i+1 =>
    let p := powerRun f w a i
    let square := mulModRun f w p.1 p.1
    let out := mulModRun f w square.1 a
    (out.1,p.2+square.2+out.2)

theorem power_value (f : Word) (w : ℕ) (a : Word) (i : ℕ) :
    (powerRun f w a i).1=SparseBitField.power f w a i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [powerRun,Prod.fst,mul_mod_value,ih,SparseBitField.power]

theorem power_slots (f : Word) (w : ℕ) (a : Word) (i : ℕ) (wp : 0<w)
    (hf : f.length≤w+1) (ha : a.length≤w) : (powerRun f w a i).2≤1+i*(80*(w+1)^2) := by
  induction i with
  | zero => simp [powerRun]
  | succ i ih =>
    let p := (powerRun f w a i).1
    let s := (mulModRun f w p p).1
    have hp : p.length≤w := (congrArg List.length (power_value f w a i)).le.trans
      (SparseBitField.power_length f w wp a i)
    have hs : s.length≤w := (congrArg List.length (mul_mod_value f w p p)).le.trans
      (SparseBitPolynomial.mulMod_length _ _ _ _)
    have first := mul_mod_slots f w p p hf hp hp
    have second := mul_mod_slots f w s a hf hs ha
    change (powerRun f w a i).2+(mulModRun f w p p).2+(mulModRun f w s a).2≤_
    rw [Nat.succ_mul]
    linarith only [ih,first,second]

def isZeroRun : Word→Run Bool
  | [] => (true,1)
  | x::xs => if x=0 then
      let p := isZeroRun xs
      (p.1,1+p.2)
    else (false,1)

theorem is_zero_value (a : Word) : (isZeroRun a).1=SparseBitField.isZero a := by
  induction a with
  | nil => rfl
  | cons x xs ih => by_cases h : x=0 <;> simp [isZeroRun,SparseBitField.isZero,h,ih]

theorem is_zero_slots (a : Word) : (isZeroRun a).2≤a.length+1 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=0
    · simp [isZeroRun,h]; omega
    · simp [isZeroRun,h]

def inverseRun (f : Word) (w : ℕ) (a : Word) : Run Word :=
  let z := isZeroRun a
  if z.1 then ([],z.2) else
    let square := mulModRun f w a a
    let out := powerRun f w square.1 (w-1)
    (out.1,z.2+square.2+out.2)

theorem inverse_value (f : Word) (w : ℕ) (a : Word) :
    (inverseRun f w a).1=SparseBitField.inverse f w a := by
  by_cases h : SparseBitField.isZero a=true <;>
    simp [inverseRun,SparseBitField.inverse,is_zero_value,h,power_value,mul_mod_value]

theorem inverse_slots (f : Word) (w : ℕ) (a : Word) (wp : 0<w)
    (hf : f.length≤w+1) (ha : a.length≤w) : (inverseRun f w a).2≤83*(w+1)^3 := by
  have z := is_zero_slots a
  unfold inverseRun
  dsimp only
  split
  · nlinarith only [z,ha,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]
  · have first := mul_mod_slots f w a a hf ha ha
    have len : (mulModRun f w a a).1.length≤w := by
      rw [mul_mod_value]
      exact SparseBitPolynomial.mulMod_length _ _ _ _
    have second := (power_slots f w (mulModRun f w a a).1 (w-1) wp hf len).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right (80*(w+1)^2) (Nat.sub_le w 1)) 1)
    nlinarith only [z,ha,first,second,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

open scoped BigOperators

/-- Gather a linked-list result into the resident coefficient array.
The logical gather slots count each actual `getD` loop, before counting the
outer `Array.ofFn` traversal and its writes. -/
def gather (w : ℕ) (a : Word) : Run (Packed w) :=
  (BitSparseIndexed.tabulate (fun i=>(getRun i.val a).1),∑ i : Fin w,(getRun i.val a).2)

theorem gather_run (w : ℕ) (a : Word) :
    gather w a=(pack (SparseBitField.toBlock a),unpackWordVisits w a) := by
  simp only [gather,get_run,Prod.fst,Prod.snd,pack,SparseBitField.toBlock,unpackWordVisits]
  rfl

def packedProductRun {w : ℕ} (f : Word) (a b : Packed w) : Run (Packed w) :=
  let out := mulModRun f w (SparseBitField.ofBlock (unpack a)) (SparseBitField.ofBlock (unpack b))
  let saved := gather w out.1
  (saved.1,out.2+saved.2+8*(w+1))

def packedInverseRun {w : ℕ} (f : Word) (a : Packed w) : Run (Packed w) :=
  let out := inverseRun f w (SparseBitField.ofBlock (unpack a))
  let saved := gather w out.1
  (saved.1,out.2+saved.2+8*(w+1))

theorem packed_product {w : ℕ} (f : Word) (a b : Packed w) (hf : f.length≤w+1) :
    (packedProductRun f a b).1=BitSparseCorePrice.product f a b ∧
    (packedProductRun f a b).2≤50*(w+1)^2 := by
  simp only [packedProductRun,gather_run,Prod.fst,Prod.snd,mul_mod_value,BitSparseCorePrice.product,eq_self,true_and]
  have main := mul_mod_slots f w (SparseBitField.ofBlock (unpack a)) (SparseBitField.ofBlock (unpack b)) hf
    (by simp [SparseBitField.ofBlock]) (by simp [SparseBitField.ofBlock])
  have copy := BitSparseCorePrice.unpack_word_visits w
    (SparseBitPolynomial.mulMod f w (SparseBitField.ofBlock (unpack a)) (SparseBitField.ofBlock (unpack b)))
  nlinarith only [main,copy,Nat.zero_le w,Nat.zero_le (w*w)]

theorem packed_inverse {w : ℕ} (f : Word) (a : Packed w) (wp : 0<w) (hf : f.length≤w+1) :
    (packedInverseRun f a).1=BitSparseCorePrice.invert f a ∧
    (packedInverseRun f a).2≤92*(w+1)^3 := by
  simp only [packedInverseRun,gather_run,Prod.fst,Prod.snd,inverse_value,BitSparseCorePrice.invert,eq_self,true_and]
  have main := inverse_slots f w (SparseBitField.ofBlock (unpack a)) wp hf (by simp [SparseBitField.ofBlock])
  have copy := BitSparseCorePrice.unpack_word_visits w (SparseBitField.inverse f w (SparseBitField.ofBlock (unpack a)))
  nlinarith only [main,copy,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

/-- The primitive read model prices an emitted address trace directly.
The resident storage limit must supply the local address bound. -/
theorem finite_trace_price (addresses : List ℕ) (A slots : ℕ)
    (bounded : ∀a∈addresses,a<2^A) (count : addresses.length≤slots) :
    BitEpochCostPrimitive.readPrice addresses≤BitSparseCorePrice.bitPrice A slots :=
  (BitEpochCostPrimitive.read_price addresses A bounded).trans (by
    simpa only [BitSparseCorePrice.bitPrice,Nat.mul_comm] using Nat.mul_le_mul_right (A+1) count)

end BitSparseScalarSlotTrace
set_option linter.hashCommand false in
#print axioms BitSparseScalarSlotTrace.packed_product
set_option linter.hashCommand false in
#print axioms BitSparseScalarSlotTrace.packed_inverse
set_option linter.hashCommand false in
#print axioms BitSparseScalarSlotTrace.finite_trace_price
