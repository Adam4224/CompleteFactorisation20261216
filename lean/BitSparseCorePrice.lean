module

public import BitSparsePrimitives
public import BitSparseCost
public import BitEpochCostPrimitive

@[expose] public section

/-! Astra 6.2. The resident sparse solver needs materialized field words.
A `Code` used in the correctness proof may otherwise be a closure whose
evaluation cost has no bound in terms of its width. Each store below writes
the coefficient array before it can be read by a later operation. -/
namespace BitSparseCorePrice
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code PolyTape)
open SparseBitPolynomial (Word mul mulMod mulMod_length)
open SparseBitField (ofBlock toBlock power inverse isZero)
open BitSparseIndexed (tabulate get_tabulate)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

abbrev Packed (w : ℕ) := Table w (ZMod 2)

def pack {w : ℕ} (a : Code w) : Packed w := tabulate a

abbrev unpack {w : ℕ} (a : Packed w) : Code w := a.get

@[simp] theorem unpack_pack {w : ℕ} (a : Code w) : unpack (pack a)=a := by
  funext i
  exact get_tabulate a i

def add {w : ℕ} (a b : Packed w) : Packed w := pack (unpack a+unpack b)

def product {w : ℕ} (f : Word) (a b : Packed w) : Packed w :=
  pack (toBlock (mulMod f w (ofBlock (unpack a)) (ofBlock (unpack b))))

def invert {w : ℕ} (f : Word) (a : Packed w) : Packed w :=
  pack (toBlock (inverse f w (ofBlock (unpack a))))

@[simp] theorem unpack_add {w : ℕ} (a b : Packed w) : unpack (add a b)=unpack a+unpack b :=
  unpack_pack _

@[simp] theorem unpack_product {w : ℕ} (f : Word) (a b : Packed w) :
    unpack (product f a b)=SparseSequentialBits.prod f (unpack a) (unpack b) := unpack_pack _

@[simp] theorem unpack_invert {w : ℕ} (f : Word) (a : Packed w) :
    unpack (invert f a)=SparseRecoveryCodec.inverseCode f (unpack a) := unpack_pack _

/-- `toBlock` uses `List.getD` separately at each index. Its physical
read bound includes traversed list cells, including a missing entry. -/
def unpackWordVisits (w : ℕ) (a : Word) : ℕ :=
  ∑ i : Fin w,min (i.val+1) (a.length+1)

theorem unpack_word_visits (w : ℕ) (a : Word) : unpackWordVisits w a≤w*(w+1) := by
  unfold unpackWordVisits
  calc
    _ ≤ ∑ _i : Fin w,(w+1) := Finset.sum_le_sum
      (fun (i : Fin w) _=>(Nat.min_le_left _ _).trans (Nat.add_le_add_right i.isLt.le 1))
    _ = _ := by simp

def multiplyPayload (f : Word) (w : ℕ) (a b : Word) : ℕ :=
  let z := mul a b
  SparseBitCharges.mulSlots b a+SparseBitCharges.reduceSlots f w (z.length-w) z

theorem multiply_payload (f : Word) (w : ℕ) (a b : Word) (hf : f.length≤w+1)
    (ha : a.length≤w) (hb : b.length≤w) : multiplyPayload f w a b≤40*(w+1)^2 :=
  BitSparsePrimitives.product_slots f a b w hf ha hb

def powerPayload (f : Word) (w : ℕ) (square : Word) : ℕ→ℕ
  | 0 => 0
  | i+1 =>
    let p := power f w square i
    powerPayload f w square i+multiplyPayload f w p p+multiplyPayload f w (mulMod f w p p) square

theorem power_payload (f : Word) (w : ℕ) (square : Word) (i : ℕ) (wp : 0<w)
    (hf : f.length≤w+1) (hs : square.length≤w) : powerPayload f w square i≤ i*(80*(w+1)^2) := by
  induction i with
  | zero => simp [powerPayload]
  | succ i ih =>
    let p := power f w square i
    have hp : p.length≤w := SparseBitField.power_length f w wp square i
    have h1 := multiply_payload f w p p hf hp hp
    have h2 := multiply_payload f w (mulMod f w p p) square hf (mulMod_length _ _ _ _) hs
    change powerPayload f w square i+multiplyPayload f w p p+multiplyPayload f w (mulMod f w p p) square≤_
    rw [Nat.succ_mul]
    linarith only [ih,h1,h2]

def inversePayload (f : Word) (w : ℕ) (a : Word) : ℕ :=
  a.length+1+(if isZero a then 0 else
    multiplyPayload f w a a+powerPayload f w (mulMod f w a a) (w-1))

theorem inverse_payload (f : Word) (w : ℕ) (a : Word) (wp : 0<w)
    (hf : f.length≤w+1) (ha : a.length≤w) : inversePayload f w a≤82*(w+1)^3 := by
  unfold inversePayload
  split
  · nlinarith only [ha,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]
  · have p := multiply_payload f w a a hf ha ha
    have s := power_payload f w (mulMod f w a a) (w-1) wp hf (mulMod_length _ _ _ _)
    have bound := s.trans (Nat.mul_le_mul_right (80*(w+1)^2) (Nat.sub_le _ _))
    nlinarith only [ha,p,bound,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

/-- Include the resident reads, result writes and the explicit linked-list
conversion in addition to the coefficient routine. -/
def productSlots {w : ℕ} (f : Word) (a b : Packed w) : ℕ :=
  let x := ofBlock (unpack a)
  let y := ofBlock (unpack b)
  multiplyPayload f w x y+unpackWordVisits w (mulMod f w x y)+8*(w+1)

def inverseSlots {w : ℕ} (f : Word) (a : Packed w) : ℕ :=
  let x := ofBlock (unpack a)
  inversePayload f w x+unpackWordVisits w (inverse f w x)+8*(w+1)

theorem product_slots {w : ℕ} (f : Word) (a b : Packed w) (hf : f.length≤w+1) :
    productSlots f a b≤50*(w+1)^2 := by
  unfold productSlots
  dsimp only
  have main := multiply_payload f w (ofBlock (unpack a)) (ofBlock (unpack b)) hf
    (by simp [ofBlock]) (by simp [ofBlock])
  have copy := unpack_word_visits w (mulMod f w (ofBlock (unpack a)) (ofBlock (unpack b)))
  nlinarith only [main,copy,Nat.zero_le w,Nat.zero_le (w*w)]

theorem inverse_slots {w : ℕ} (f : Word) (a : Packed w) (wp : 0<w) (hf : f.length≤w+1) :
    inverseSlots f a≤92*(w+1)^3 := by
  unfold inverseSlots
  dsimp only
  have main := inverse_payload f w (ofBlock (unpack a)) wp hf (by simp [ofBlock])
  have copy := unpack_word_visits w (inverse f w (ofBlock (unpack a)))
  nlinarith only [main,copy,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

/-- `lowWords` constructs both lists before appending. Appending the one
coefficient scans and copies the entire old word, and the outer list
append scans the left list once. -/
def lowWordSlots : ℕ→ℕ
  | 0 => 2
  | n+1 => lowWordSlots n+(SparseBitSeed.lowWords n).length*(8*(n+2))

theorem low_word_slots (n : ℕ) : lowWordSlots n≤2^n*(8*(n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have old := ih.trans (Nat.mul_le_mul_left (2^n) (by omega : 8*(n+1)≤8*(n+2)))
    calc
      _ = lowWordSlots n+2^n*(8*(n+2)) := by rw [lowWordSlots,SparseBitSeed.lowWords_length]
      _ ≤ 2^n*(8*(n+2))+2^n*(8*(n+2)) := Nat.add_le_add_right old _
      _ = _ := by rw [pow_succ]; ring

def seedSlots (w : ℕ) : ℕ :=
  lowWordSlots w+(SparseBitSeed.candidates w).length*(4*(w+1)+1)+
    BitSparsePrimitives.searchSlots w (SparseBitSeed.candidates w)+1

theorem seed_slots (m : ℕ) (mp : 0<m) :
    seedSlots (SparseSolverField.width m)≤128*m^2*(640*(SparseSolverField.width m+1)^4) := by
  let w := SparseSolverField.width m
  let n := (SparseBitSeed.candidates w).length
  have l : lowWordSlots w≤n*(8*(w+1)) := by simpa only [n,SparseBitSeed.candidate_length] using low_word_slots w
  have s : BitSparsePrimitives.searchSlots w (SparseBitSeed.candidates w)≤n*(600*(w+1)^4) :=
    BitSparsePrimitives.search_slots _ _ (fun _ h=>h)
  have one : 1≤n := by
    simp only [n,SparseBitSeed.candidate_length]
    exact Nat.one_le_pow _ _ (by decide)
  have le1 : 1≤(w+1)^4 := Nat.one_le_pow _ _ (by omega)
  have leW : w+1≤(w+1)^4 := by
    exact Nat.le_self_pow (by decide : 4≠0) (w+1)
  have price : 8*(w+1)+(4*(w+1)+1)+600*(w+1)^4+1≤640*(w+1)^4 := by omega
  have cap : n≤128*m^2 := (SparseBitCharges.candidate_slots m mp).le
  calc
    _ ≤ n*(8*(w+1))+n*(4*(w+1)+1)+n*(600*(w+1)^4)+n :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right l _) s) one
    _ = n*(8*(w+1)+(4*(w+1)+1)+600*(w+1)^4+1) := by ring
    _ ≤ 128*m^2*(640*(w+1)^4) := Nat.mul_le_mul cap price

section Vectors

abbrev Vector (n w : ℕ) := Table n (Packed w)

def decodeVector {n w : ℕ} (x : Vector n w) : Table n (Code w) := tabulate (fun i=>unpack (x.get i))

@[simp] theorem decode_get {n w : ℕ} (x : Vector n w) (i : Fin n) :
    (decodeVector x).get i=unpack (x.get i) := get_tabulate _ _

def row {n w : ℕ} (v : Vector n w) : List (Fin n)→Packed w×ℕ
  | [] => (pack 0,0)
  | i::is =>
    let rest := row v is
    (add (v.get i) rest.1,rest.2+1)

theorem row_decode {n w : ℕ} (v : Vector n w) (is : List (Fin n)) :
    (unpack (row v is).1,(row v is).2)=BitSparseIndexed.row (decodeVector v) is := by
  induction is with
  | nil => simp [row,BitSparseIndexed.row]
  | cons i is ih =>
    have val := congrArg Prod.fst ih
    have counts := congrArg Prod.snd ih
    dsimp only at val counts
    simp only [row,BitSparseIndexed.row,unpack_add,decode_get,val,counts]

def applyMatrix {m n w : ℕ} (support : Table m (List (Fin n))) (v : Vector n w) : Vector m w×ℕ :=
  let done := tabulate (fun i=>row v (support.get i))
  (tabulate (fun i=>(done.get i).1),((List.finRange m).map (fun i=>(done.get i).2)).sum)

theorem apply_decode {m n w : ℕ} (support : Table m (List (Fin n))) (v : Vector n w) :
    (decodeVector (applyMatrix support v).1,(applyMatrix support v).2)=
      BitSparseIndexed.multiply support (decodeVector v) := by
  simp only [applyMatrix,BitSparseIndexed.multiply,decodeVector,get_tabulate]
  apply Prod.ext
  · apply congrArg tabulate
    funext i
    exact congrArg Prod.fst (row_decode v (support.get i))
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact congrArg Prod.snd (row_decode v (support.get i))

def diagonal {n w : ℕ} (f : Word) (a b : Vector n w) : Vector n w :=
  tabulate (fun i=>product f (a.get i) (b.get i))

theorem diagonal_decode {n w : ℕ} (f : Word) (a b : Vector n w) :
    decodeVector (diagonal f a b)=BitSparseIndexed.scale f (decodeVector a) (decodeVector b) := by
  simp only [decodeVector,diagonal,BitSparseIndexed.scale,get_tabulate,unpack_product]

def advance {m c w : ℕ} (f : Word) (forward : Table m (List (Fin c)))
    (backward : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (x : Vector m w) :
    Vector m w×(ℕ×ℕ) :=
  let a := applyMatrix backward x
  let b := applyMatrix forward (diagonal f e a.1)
  (diagonal f d b.1,(a.2+b.2,m+c))

theorem advance_decode {m c w : ℕ} (f : Word) (forward : Table m (List (Fin c)))
    (backward : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (x : Vector m w) :
    (decodeVector (advance f forward backward d e x).1,(advance f forward backward d e x).2)=
      BitSparseIndexed.advance f forward backward (decodeVector d) (decodeVector e) (decodeVector x) := by
  unfold advance BitSparseIndexed.advance
  dsimp only
  let b := applyMatrix backward x
  let a := applyMatrix forward (diagonal f e b.1)
  have b1 : decodeVector b.1=(BitSparseIndexed.multiply backward (decodeVector x)).1 :=
    congrArg Prod.fst (apply_decode backward x)
  have b2 : b.2=(BitSparseIndexed.multiply backward (decodeVector x)).2 :=
    congrArg Prod.snd (apply_decode backward x)
  have a1 : decodeVector a.1=(BitSparseIndexed.multiply forward (decodeVector (diagonal f e b.1))).1 :=
    congrArg Prod.fst (apply_decode forward (diagonal f e b.1))
  have a2 : a.2=(BitSparseIndexed.multiply forward (decodeVector (diagonal f e b.1))).2 :=
    congrArg Prod.snd (apply_decode forward (diagonal f e b.1))
  change (decodeVector (diagonal f d a.1),(b.2+a.2,m+c))=_
  simp only [diagonal_decode,a1,a2,b1,b2]

def sum {w : ℕ} : List (Packed w)→Packed w
  | [] => pack 0
  | a::tail => add a (sum tail)

theorem sum_decode {w : ℕ} (a : List (Packed w)) : unpack (sum a)=(a.map unpack).sum := by
  induction a with
  | nil => simp [sum]
  | cons a tail ih => simp [sum,ih]

def dot {m w : ℕ} (f : Word) (a b : Vector m w) : Packed w :=
  sum ((List.finRange m).map (fun i=>product f (a.get i) (b.get i)))

theorem dot_decode {m w : ℕ} (f : Word) (a b : Vector m w) :
    unpack (dot f a b)=BitSparseIndexed.dot f (decodeVector a) (decodeVector b) := by
  rw [dot,sum_decode,BitSparseIndexed.dot,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,unpack_product,decode_get]

def observe {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) (u : Vector m w) : ℕ→Vector m w→List (Packed w)×ℕ
  | 0,_ => ([],0)
  | n+1,x =>
    let after := observe f fw bw d e u n (advance f fw bw d e x).1
    (dot f u x::after.1,after.2+1)

theorem observe_decode {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) (u : Vector m w) (n : ℕ) (x : Vector m w) :
    ((observe f fw bw d e u n x).1.map unpack,(observe f fw bw d e u n x).2)=
      BitSparseIndexed.observe f fw bw (decodeVector d) (decodeVector e) (decodeVector u) n (decodeVector x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have eq := ih (advance f fw bw d e x).1
    have a := congrArg Prod.fst (advance_decode f fw bw d e x)
    have val := congrArg Prod.fst eq
    have count := congrArg Prod.snd eq
    dsimp only at val count a
    simp only [observe,BitSparseIndexed.observe,List.map_cons,dot_decode,val,count,a]

def combine {m w : ℕ} (f : Word) (a : Packed w) (x z : Vector m w) : Vector m w :=
  tabulate (fun i=>add (product f a (x.get i)) (z.get i))

theorem combine_decode {m w : ℕ} (f : Word) (a : Packed w) (x z : Vector m w) :
    decodeVector (combine f a x z)=BitSparseIndexed.combine f (unpack a) (decodeVector x) (decodeVector z) := by
  simp only [decodeVector,combine,BitSparseIndexed.combine,get_tabulate,unpack_add,unpack_product]

def replay {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) : List (Packed w)→Vector m w→Vector m w×ℕ
  | [],_ => (tabulate (fun _=>pack 0),0)
  | a::tail,x =>
    let after := replay f fw bw d e tail (advance f fw bw d e x).1
    (combine f a x after.1,after.2+1)

theorem replay_decode {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) (p : List (Packed w)) (x : Vector m w) :
    (decodeVector (replay f fw bw d e p x).1,(replay f fw bw d e p x).2)=
      BitSparseIndexed.replay f fw bw (decodeVector d) (decodeVector e) (p.map unpack) (decodeVector x) := by
  induction p generalizing x with
  | nil => simp only [replay,BitSparseIndexed.replay,List.map_nil,decodeVector,get_tabulate,unpack_pack]
  | cons a p ih =>
    have eq := ih (advance f fw bw d e x).1
    have adv := congrArg Prod.fst (advance_decode f fw bw d e x)
    have val := congrArg Prod.fst eq
    have count := congrArg Prod.snd eq
    dsimp only at val count adv
    simp only [replay,BitSparseIndexed.replay,List.map_cons,combine_decode,val,count,adv]

end Vectors

namespace Recovery

abbrev Tape (w : ℕ) := List (Packed w)
abbrev decode {w : ℕ} (a : Tape w) : PolyTape w := a.map unpack

def plus {w : ℕ} : Tape w→Tape w→Tape w
  | [],b => b
  | a,[] => a
  | x::a,y::b => add x y::plus a b

theorem plus_decode {w : ℕ} (a b : Tape w) :
    decode (plus a b)=SparseRecoveryCodec.plus (decode a) (decode b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons a tail ih =>
    cases b with
    | nil => rfl
    | cons b other => simp only [plus,List.map_cons,unpack_add,ih,SparseRecoveryCodec.plus]

def scale {w : ℕ} (f : Word) (x : Packed w) (a : Tape w) : Tape w := a.map (product f x)

theorem scale_decode {w : ℕ} (f : Word) (x : Packed w) (a : Tape w) :
    decode (scale f x a)=SparseRecoveryCodec.scale f (unpack x) (decode a) := by
  simp only [scale,SparseRecoveryCodec.scale,List.map_map,Function.comp_def,unpack_product]

def times {w : ℕ} (f : Word) : Tape w→Tape w→Tape w
  | [],_ => []
  | a::tail,b => plus (scale f a b) (pack 0::times f tail b)

theorem times_decode {w : ℕ} (f : Word) (a b : Tape w) :
    decode (times f a b)=SparseRecoveryCodec.times f (decode a) (decode b) := by
  induction a with
  | nil => rfl
  | cons a tail ih =>
    simp only [times,plus_decode,scale_decode,List.map_cons,unpack_pack,ih,SparseRecoveryCodec.times]

def shift {w : ℕ} (j : ℕ) (a : Tape w) : Tape w := List.replicate j (pack 0)++a

theorem shift_decode {w : ℕ} (j : ℕ) (a : Tape w) :
    decode (shift j a)=SparseRecoveryCodec.shift j (decode a) := by
  simp only [shift,List.map_append,List.map_replicate,unpack_pack,SparseRecoveryCodec.shift]

def degree? {w : ℕ} : Tape w→Option ℕ
  | [] => none
  | a::tail => match degree? tail with
    | some d => some (d+1)
    | none => if SparseRecoveryCodec.isZeroCode (unpack a) then none else some 0

theorem degree_decode {w : ℕ} (a : Tape w) : degree? a=SparseRecoveryCodec.degree? (decode a) := by
  induction a with
  | nil => rfl
  | cons a tail ih => simp only [degree?,List.map_cons,SparseRecoveryCodec.degree?,ih]; rfl

def natDegree {w : ℕ} (a : Tape w) : ℕ := (degree? a).getD 0

theorem natDegree_decode {w : ℕ} (a : Tape w) :
    natDegree a=SparseRecoveryCodec.natDegree (decode a) := by rw [natDegree,SparseRecoveryCodec.natDegree,degree_decode]

private theorem take_decode {w : ℕ} (n : ℕ) (a : Tape w) : decode (a.take n)=(decode a).take n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => cases a <;> simp [List.take,ih]

private theorem getD_decode {w : ℕ} (a : Tape w) (i : ℕ) :
    unpack (a.getD i (pack 0))=(decode a).getD i 0 := by
  induction a generalizing i with
  | nil => cases i <;> simp [List.getD]
  | cons a tail ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem tail_decode {w : ℕ} (a : Tape w) : decode a.tail=(decode a).tail := by cases a <;> rfl

def shape {w : ℕ} (a : Tape w) : Bool :=
  SparseRecoveryCodec.isZeroCode (unpack (a.getD 0 (pack 0))) &&
    !SparseRecoveryCodec.isZeroCode (unpack (a.tail.getD 0 (pack 0)))

theorem shape_decode {w : ℕ} (a : Tape w) : shape a=SparseSequentialEvaluation.shape (decode a) := by
  simp only [shape,SparseSequentialEvaluation.shape,getD_decode,tail_decode]

def trim {w : ℕ} (a : Tape w) : Tape w :=
  match degree? a with
  | none => []
  | some d => a.take (d+1)

theorem trim_decode {w : ℕ} (a : Tape w) : decode (trim a)=SparseRecoveryEuclid.trim (decode a) := by
  cases h : degree? a with
  | none => simp only [trim,h,SparseRecoveryEuclid.trim,(degree_decode a).symm.trans h,List.map_nil]
  | some d => simp only [trim,h,SparseRecoveryEuclid.trim,(degree_decode a).symm.trans h,take_decode]

def eliminate {w : ℕ} (f : Word) (d j : ℕ) (b : Tape w) (inv : Packed w) (a : Tape w) : Packed w×Tape w :=
  let c := product f (a.getD (d+j) (pack 0)) inv
  (c,plus a (shift j (scale f c b)))

theorem eliminate_decode {w : ℕ} (f : Word) (d j : ℕ) (b : Tape w) (inv : Packed w) (a : Tape w) :
    (unpack (eliminate f d j b inv a).1,decode (eliminate f d j b inv a).2)=
      SparseRecoveryDivision.eliminate f d j (decode b) (unpack inv) (decode a) := by
  simp only [eliminate,SparseRecoveryDivision.eliminate,unpack_product,getD_decode,plus_decode,scale_decode,shift_decode]

def loop {w : ℕ} (f : Word) (d : ℕ) (b : Tape w) (inv : Packed w) : ℕ→Tape w→Tape w×Tape w
  | 0,a => ([],a.take d)
  | i+1,a =>
    let next := eliminate f d i b inv a
    let rest := loop f d b inv i next.2
    (rest.1++[next.1],rest.2)

theorem loop_decode {w : ℕ} (f : Word) (d : ℕ) (b : Tape w) (inv : Packed w) (i : ℕ) (a : Tape w) :
    (decode (loop f d b inv i a).1,decode (loop f d b inv i a).2)=
      SparseRecoveryDivision.loop f d (decode b) (unpack inv) i (decode a) := by
  induction i generalizing a with
  | zero => simp only [loop,SparseRecoveryDivision.loop,List.map_nil,take_decode]
  | succ i ih =>
    have step := eliminate_decode f d i b inv a
    have tail := ih (eliminate f d i b inv a).2
    simp only [loop,SparseRecoveryDivision.loop,List.map_append,List.map_cons,List.map_nil]
    have a1 := congrArg Prod.fst step
    have a2 := congrArg Prod.snd step
    have t1 := congrArg Prod.fst tail
    have t2 := congrArg Prod.snd tail
    dsimp only at a1 a2 t1 t2 ⊢
    simp only [a1,a2,t1,t2]

def steps {w : ℕ} (a : Tape w) (d : ℕ) : ℕ :=
  match degree? a with
  | none => 0
  | some e => e+1-d

theorem steps_decode {w : ℕ} (a : Tape w) (d : ℕ) : steps a d=SparseRecoveryDivision.steps (decode a) d := by
  rw [steps,SparseRecoveryDivision.steps,degree_decode]; rfl

def divide {w : ℕ} (f : Word) (a b : Tape w) : Tape w×Tape w :=
  match degree? b with
  | none => ([],a)
  | some d =>
    let trimmed := b.take (d+1)
    loop f d trimmed (invert f (trimmed.getD d (pack 0))) (steps a d) a

theorem divide_decode {w : ℕ} (f : Word) (a b : Tape w) :
    (decode (divide f a b).1,decode (divide f a b).2)=SparseRecoveryDivision.divide f (decode a) (decode b) := by
  cases h : degree? b with
  | none => simp only [divide,h,SparseRecoveryDivision.divide,(degree_decode b).symm.trans h,List.map_nil]
  | some d =>
    simp only [divide,h,SparseRecoveryDivision.divide,(degree_decode b).symm.trans h,
      loop_decode,take_decode,unpack_invert,getD_decode,steps_decode]

structure Row (w : ℕ) where
  rem : Tape w
  num : Tape w
  den : Tape w

def decodeRow {w : ℕ} (a : Row w) : SparseRecoveryEuclid.Row w := ⟨decode a.rem,decode a.num,decode a.den⟩

def update {w : ℕ} (f : Word) (a b : Row w) : Row w :=
  let result := divide f a.rem b.rem
  ⟨trim result.2,trim (plus a.num (times f result.1 b.num)),trim (plus a.den (times f result.1 b.den))⟩

theorem update_decode {w : ℕ} (f : Word) (a b : Row w) :
    decodeRow (update f a b)=SparseRecoveryEuclid.update f (decodeRow a) (decodeRow b) := by
  have q := congrArg Prod.fst (divide_decode f a.rem b.rem)
  have r := congrArg Prod.snd (divide_decode f a.rem b.rem)
  dsimp only at q r
  simp only [decodeRow,update,SparseRecoveryEuclid.update,trim_decode,plus_decode,times_decode,q,r]

def run {w : ℕ} (f : Word) (m : ℕ) : ℕ→Row w→Row w→Option (Row w)
  | 0,_,y => if natDegree y.rem<m then some y else none
  | fuel+1,x,y => if natDegree y.rem<m then some y else run f m fuel y (update f x y)

theorem run_decode {w : ℕ} (f : Word) (m fuel : ℕ) (x y : Row w) :
    (run f m fuel x y).map decodeRow=SparseRecoveryEuclid.run f m fuel (decodeRow x) (decodeRow y) := by
  induction fuel generalizing x y with
  | zero =>
    simp only [run,SparseRecoveryEuclid.run,natDegree_decode,decodeRow]
    by_cases small : SparseRecoveryCodec.natDegree (decode y.rem) < m <;> simp [small,decodeRow]
  | succ fuel ih =>
    simp only [run,SparseRecoveryEuclid.run,natDegree_decode]
    change (if SparseRecoveryCodec.natDegree (decode y.rem)<m then some y else
      run f m fuel y (update f x y)).map decodeRow =
      (if SparseRecoveryCodec.natDegree (decode y.rem)<m then some (decodeRow y) else _)
    split
    · rfl
    · rw [ih,update_decode]

def first (w m : ℕ) : Row w :=
  ⟨shift (2*m) [pack (SparseRecoveryCodec.oneCode w)],[pack (SparseRecoveryCodec.oneCode w)],[]⟩

def second {w : ℕ} (a : Tape w) : Row w := ⟨a,[],[pack (SparseRecoveryCodec.oneCode w)]⟩

theorem first_decode (w m : ℕ) : decodeRow (first w m)=SparseRecoveryEuclid.first w m := by
  simp only [decodeRow,first,SparseRecoveryEuclid.first,shift_decode,List.map_cons,List.map_nil,unpack_pack]

theorem second_decode {w : ℕ} (a : Tape w) : decodeRow (second a)=SparseRecoveryEuclid.second (decode a) := by
  simp only [decodeRow,second,SparseRecoveryEuclid.second,List.map_cons,List.map_nil,unpack_pack]

def normalize {w : ℕ} (f : Word) (a : Tape w) : Tape w :=
  scale f (invert f (a.getD (natDegree a) (pack 0))) a

theorem normalize_decode {w : ℕ} (f : Word) (a : Tape w) :
    decode (normalize f a)=SparseRecoveryEuclid.normalize f (decode a) := by
  simp only [normalize,SparseRecoveryEuclid.normalize,scale_decode,unpack_invert,getD_decode,natDegree_decode]

def recover {w : ℕ} (f : Word) (m : ℕ) (reads : Tape w) : Option (Tape w) :=
  (run f m (2*m) (first w m) (second reads.reverse)).map (fun row=>normalize f row.den)

theorem recover_decode {w : ℕ} (f : Word) (m : ℕ) (reads : Tape w) :
    (recover f m reads).map decode=SparseRecoveryEuclid.recover f m (decode reads) := by
  unfold recover SparseRecoveryEuclid.recover
  rw [←List.map_reverse,←second_decode,←first_decode,←run_decode]
  simp only [Option.map_map,Function.comp_def,normalize_decode,decodeRow]

def plusCalls {w : ℕ} : Tape w→Tape w→ℕ
  | [],_ => 0
  | _,[] => 0
  | _::a,_::b => plusCalls a b+1

theorem plus_calls {w : ℕ} (a b : Tape w) : plusCalls a b=min a.length b.length := by
  induction a generalizing b with
  | nil => simp [plusCalls]
  | cons a tail ih =>
    cases b with
    | nil => simp [plusCalls]
    | cons b other => simp only [plusCalls,List.length_cons,ih,Nat.succ_min_succ]

theorem plus_length {w : ℕ} (a b : Tape w) : (plus a b).length=max a.length b.length := by
  induction a generalizing b with
  | nil => simp [plus]
  | cons a tail ih =>
    cases b with
    | nil => simp [plus]
    | cons b other => simp only [plus,List.length_cons,ih,Nat.succ_max_succ]

def timesAdds {w : ℕ} (f : Word) : Tape w→Tape w→ℕ
  | [],_ => 0
  | x::xs,y => plusCalls (scale f x y) (pack 0::times f xs y)+timesAdds f xs y

theorem times_adds {w : ℕ} (f : Word) (x y : Tape w) : timesAdds f x y≤x.length*y.length := by
  induction x with
  | nil => simp [timesAdds]
  | cons a tail ih =>
    have overlap : plusCalls (scale f a y) (pack 0::times f tail y)≤y.length := by
      rw [plus_calls,scale,List.length_map]
      exact Nat.min_le_left _ _
    rw [timesAdds,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm (tail.length*y.length)]
    exact Nat.add_le_add overlap ih

theorem times_length {w : ℕ} (f : Word) (x y : Tape w) : (times f x y).length≤x.length+y.length := by
  have h := BitSparseRecovery.times_length f (decode x) (decode y)
  rw [←times_decode,List.length_map,List.length_map,List.length_map] at h
  exact h

theorem degree_small {w d : ℕ} (a : Tape w) (h : degree? a=some d) : d<a.length := by
  induction a generalizing d with
  | nil => cases h
  | cons a tail ih =>
    unfold degree? at h
    cases e : degree? tail with
    | none =>
      simp only [e] at h
      split at h
      · contradiction
      · have eq : 0=d := Option.some.inj h
        rw [←eq,List.length_cons]
        exact Nat.succ_pos _
    | some r =>
      have eq : r+1=d := by simpa only [e,Option.some.injEq] using h
      exact eq ▸ Nat.succ_lt_succ (ih e)

def eliminateAdds {w : ℕ} (f : Word) (d j : ℕ) (b : Tape w) (inv : Packed w) (a : Tape w) : ℕ :=
  let c := product f (a.getD (d+j) (pack 0)) inv
  plusCalls a (shift j (scale f c b))

theorem eliminate_width {w d j W : ℕ} (f : Word) (b : Tape w) (inv : Packed w) (a : Tape w)
    (ha : a.length≤W) (hb : b.length≤d+1) (room : d+j+1≤W) :
    (eliminate f d j b inv a).2.length≤W := by
  simp only [eliminate,plus_length,shift,List.length_append,List.length_replicate,scale,List.length_map,max_le_iff]
  exact ⟨ha,by omega⟩

def loopAdds {w : ℕ} (f : Word) (d : ℕ) (b : Tape w) (inv : Packed w) : ℕ→Tape w→ℕ
  | 0,_ => 0
  | i+1,a => eliminateAdds f d i b inv a+loopAdds f d b inv i (eliminate f d i b inv a).2

theorem loop_adds {w d W : ℕ} (f : Word) (b : Tape w) (inv : Packed w) (i : ℕ) (a : Tape w)
    (hb : b.length≤d+1) (ha : a.length≤W) (room : d+i≤W) :
    loopAdds f d b inv i a≤ i*W := by
  induction i generalizing a with
  | zero => simp [loopAdds]
  | succ i ih =>
    have width := eliminate_width f b inv a ha hb room
    have first : eliminateAdds f d i b inv a≤W := by
      unfold eliminateAdds
      rw [plus_calls]
      exact (Nat.min_le_left _ _).trans ha
    have rest := ih _ width (by omega)
    simpa only [loopAdds,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add first rest

theorem quotient_length {w : ℕ} (f : Word) (d : ℕ) (b : Tape w) (inv : Packed w) (i : ℕ) (a : Tape w) :
    (loop f d b inv i a).1.length=i := by
  have h := congrArg (fun x : PolyTape w×PolyTape w=>x.1.length) (loop_decode f d b inv i a)
  simpa only [List.length_map,SparseRecoveryDivision.quotient_length] using h

def divideAdds {w : ℕ} (f : Word) (a b : Tape w) : ℕ :=
  match degree? b with
  | none => 0
  | some d =>
    let trimmed := b.take (d+1)
    loopAdds f d trimmed (invert f (trimmed.getD d (pack 0))) (steps a d) a

theorem divide_adds {w W : ℕ} (f : Word) (a b : Tape w) (ha : a.length≤W) (hb : b.length≤W) :
    divideAdds f a b≤steps a (natDegree b)*W := by
  unfold divideAdds natDegree
  cases e : degree? b with
  | none => simp [e]
  | some d =>
    simp only [Option.getD_some]
    have dSmall := degree_small b e
    have room : d+steps a d≤W := by
      unfold steps
      cases hit : degree? a with
      | none => simpa only [Nat.add_zero] using dSmall.le.trans hb
      | some j =>
        have size := degree_small a hit
        change d+(j+1-d)≤W
        omega
    exact loop_adds f _ _ _ a (by simp [List.length_take]) ha room

theorem divide_quotient_le {w : ℕ} (f : Word) (a b : Tape w) :
    (divide f a b).1.length≤steps a (natDegree b) := by
  unfold divide natDegree
  cases e : degree? b with
  | none => simp [e]
  | some d => simp only [Option.getD_some,quotient_length,le_rfl]

def updateAdds {w : ℕ} (f : Word) (x y : Row w) : ℕ :=
  let q := (divide f x.rem y.rem).1
  divideAdds f x.rem y.rem+timesAdds f q y.num+timesAdds f q y.den+
    plusCalls x.num (times f q y.num)+plusCalls x.den (times f q y.den)

theorem update_adds {w W : ℕ} (f : Word) (x y : Row w)
    (hx : BitSparseRecovery.fits W W (decodeRow x)) (hy : BitSparseRecovery.fits W W (decodeRow y)) :
    updateAdds f x y≤steps x.rem (natDegree y.rem)*(3*W)+2*W := by
  have xb : x.rem.length≤W ∧ x.num.length≤W ∧ x.den.length≤W := by
    simpa only [BitSparseRecovery.fits,decodeRow,List.length_map] using hx
  have yb : y.rem.length≤W ∧ y.num.length≤W ∧ y.den.length≤W := by
    simpa only [BitSparseRecovery.fits,decodeRow,List.length_map] using hy
  let q := (divide f x.rem y.rem).1
  let shifts := steps x.rem (natDegree y.rem)
  have ql : q.length≤shifts := divide_quotient_le f x.rem y.rem
  have up := divide_adds f x.rem y.rem xb.1 yb.1
  have prodN : timesAdds f q y.num≤shifts*W := (times_adds f q y.num).trans (Nat.mul_le_mul ql yb.2.1)
  have prodD : timesAdds f q y.den≤shifts*W := (times_adds f q y.den).trans (Nat.mul_le_mul ql yb.2.2)
  have leftN : plusCalls x.num (times f q y.num)≤W := by rw [plus_calls]; exact (Nat.min_le_left _ _).trans xb.2.1
  have leftD : plusCalls x.den (times f q y.den)≤W := by rw [plus_calls]; exact (Nat.min_le_left _ _).trans xb.2.2
  change divideAdds f x.rem y.rem+timesAdds f q y.num+timesAdds f q y.den+
    plusCalls x.num (times f q y.num)+plusCalls x.den (times f q y.den)≤shifts*(3*W)+2*W
  change divideAdds f x.rem y.rem≤shifts*W at up
  nlinarith only [up,prodN,prodD,leftN,leftD]

def reached {w : ℕ} (f : Word) (m : ℕ) : ℕ→Row w→Row w→List (Row w)
  | 0,x,y => [x,y]
  | fuel+1,x,y => if natDegree y.rem<m then [x,y] else x::reached f m fuel y (update f x y)

theorem reached_decode {w : ℕ} (f : Word) (m fuel : ℕ) (x y : Row w) :
    (reached f m fuel x y).map decodeRow=BitSparseRecovery.reachedRows f m fuel (decodeRow x) (decodeRow y) := by
  induction fuel generalizing x y with
  | zero => rfl
  | succ fuel ih =>
    simp only [reached,BitSparseRecovery.reachedRows,natDegree_decode]
    change (if SparseRecoveryCodec.natDegree (decode y.rem)<m then [x,y] else
      x::reached f m fuel y (update f x y)).map decodeRow = _
    by_cases h : SparseRecoveryCodec.natDegree (decode y.rem)<m
    · have old : SparseRecoveryCodec.natDegree (decodeRow y).rem<m := h
      simp only [if_pos h,if_pos old,List.map_cons,List.map_nil]
    · have old : ¬SparseRecoveryCodec.natDegree (decodeRow y).rem<m := h
      simp only [if_neg h,if_neg old,List.map_cons,ih,update_decode]

def shiftLog {w : ℕ} (f : Word) (m : ℕ) : ℕ→Row w→Row w→List ℕ
  | 0,_,_ => []
  | fuel+1,x,y => if natDegree y.rem<m then [] else
      steps x.rem (natDegree y.rem)::shiftLog f m fuel y (update f x y)

theorem shiftLog_decode {w : ℕ} (f : Word) (m fuel : ℕ) (x y : Row w) :
    shiftLog f m fuel x y=SparseRecoveryTrace.shifts f m fuel (decodeRow x) (decodeRow y) := by
  induction fuel generalizing x y with
  | zero => rfl
  | succ fuel ih =>
    simp only [shiftLog,SparseRecoveryTrace.shifts,natDegree_decode,steps_decode,ih,update_decode]
    rfl

def additionCount {w : ℕ} (f : Word) (m : ℕ) : ℕ→Row w→Row w→ℕ
  | 0,_,_ => 0
  | fuel+1,x,y => if natDegree y.rem<m then 0 else updateAdds f x y+additionCount f m fuel y (update f x y)

private theorem reached_first {w : ℕ} (f : Word) (m fuel : ℕ) (x y : Row w) : x∈reached f m fuel x y := by
  cases fuel with
  | zero => exact List.mem_cons_self
  | succ fuel => unfold reached; split <;> exact List.mem_cons_self

theorem additions_le {w W : ℕ} (f : Word) (m fuel : ℕ) (x y : Row w)
    (fit : ∀z∈reached f m fuel x y,BitSparseRecovery.fits W W (decodeRow z)) :
    additionCount f m fuel x y≤(shiftLog f m fuel x y).sum*(3*W)+fuel*(2*W) := by
  induction fuel generalizing x y with
  | zero => simp only [additionCount,shiftLog,List.sum_nil,zero_mul,zero_add,le_rfl]
  | succ fuel ih =>
    by_cases h : natDegree y.rem<m
    · simp only [additionCount,shiftLog,if_pos h,List.sum_nil,zero_mul,zero_add,Nat.zero_le]
    · let z := update f x y
      have xf := fit x (reached_first f m (fuel+1) x y)
      have inside : ∀p∈reached f m fuel y z,BitSparseRecovery.fits W W (decodeRow p) := by
        intro p hp
        apply fit p
        rw [reached,if_neg h]
        exact List.mem_cons_of_mem _ hp
      have yf := inside y (reached_first f m fuel y z)
      have first := update_adds f x y xf yf
      have rest := ih y z inside
      rw [additionCount,if_neg h]
      calc
        _ ≤ (steps x.rem (natDegree y.rem)*(3*W)+2*W)+
            ((shiftLog f m fuel y z).sum*(3*W)+fuel*(2*W)) := Nat.add_le_add first rest
        _ = _ := by simp only [shiftLog,if_neg h,List.sum_cons,z]; ring

theorem actual_additions {w : ℕ} (s : SparseSolverField.Seed w) (wp : 0<w) (m : ℕ) (mp : 0<m)
    (reads : Tape w) (len : reads.length=2*m) :
    let f := SparseBitField.seedWord s
    let x := first w m
    let y := second reads.reverse
    additionCount f m (2*m) x y≤(2*m)*(5*(2*m+1)) := by
  intro f x y
  have readLen : (decode reads).length=2*m := by simpa only [List.length_map] using len
  have frame := BitSparseRecovery.actual_frame s wp m mp (decode reads) readLen
  have fx : decodeRow x=SparseRecoveryEuclid.first w m := first_decode w m
  have fy : decodeRow y=SparseRecoveryEuclid.second (decode reads).reverse := by
    dsimp only [y]
    rw [second_decode,show decode reads.reverse=(decode reads).reverse from List.map_reverse]
  have fits (z : Row w) (hz : z∈reached f m (2*m) x y) :
      BitSparseRecovery.fits (2*m+1) (2*m+1) (decodeRow z) := by
    apply frame.2
    rw [←fx,←fy,←reached_decode]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  have charges : (shiftLog f m (2*m) x y).sum≤2*m := by
    rw [shiftLog_decode,fx,fy]
    exact frame.1
  have amount := additions_le f m (2*m) x y fits
  apply amount.trans
  calc
    _ ≤ (2*m)*(3*(2*m+1))+(2*m)*(2*(2*m+1)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ charges) _
    _ = _ := by ring

end Recovery

section Trial
open BitSparseIndexed (keyed)
open SparseSequentialTrial (zeroField zeroBinary)
open SparseRecoveryCodec (isZeroCode)

def check {m c w : ℕ} (bw : Table c (List (Fin m))) (i : Fin m) (z : Vector m w) :
    Option (List (ℕ×ZMod 2))×ℕ :=
  if zeroField (keyed (decodeVector (applyMatrix bw z).1)) && !isZeroCode (unpack (z.get i)) then
    match (List.finRange w).find? (fun j=>decide (unpack (z.get i) j=1)) with
    | none => (none,1)
    | some j =>
      let x := tabulate (fun a=>unpack (z.get a) j)
      (if x.get i=1 ∧ zeroBinary (keyed (BitSparseIndexed.multiply bw x).1)=true then some (keyed x) else none,2)
  else (none,1)

theorem check_decode {m c w : ℕ} (bw : Table c (List (Fin m))) (i : Fin m) (z : Vector m w) :
    check bw i z=BitSparseCost.check bw i (decodeVector z) := by
  have h := congrArg Prod.fst (apply_decode bw z)
  change decodeVector (applyMatrix bw z).1=(BitSparseIndexed.multiply bw (decodeVector z)).1 at h
  simp only [check,BitSparseCost.check,h,decode_get]; rfl

def trial {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (i : Fin m) (d : Vector m w) (e : Vector c w) (v u : Vector m w) : BitSparseCost.Run :=
  let reads := observe f fw bw d e u (2*m) v
  match Recovery.recover f m reads.1 with
  | none => ⟨none,reads.2,0,0⟩
  | some p =>
    if Recovery.shape p then
      let z := replay f fw bw d e (Recovery.trim p.tail) v
      let ans := check bw i z.1
      ⟨ans.1,reads.2,z.2,ans.2⟩
    else ⟨none,reads.2,0,0⟩

theorem trial_decode {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (i : Fin m) (d : Vector m w) (e : Vector c w) (v u : Vector m w) :
    trial f fw bw i d e v u=BitSparseCost.trial f fw bw i (decodeVector d) (decodeVector e) (decodeVector v) (decodeVector u) := by
  let reads := observe f fw bw d e u (2*m) v
  let old := BitSparseIndexed.observe f fw bw (decodeVector d) (decodeVector e) (decodeVector u) (2*m) (decodeVector v)
  have obs := observe_decode f fw bw d e u (2*m) v
  have count : (observe f fw bw d e u (2*m) v).2=
      (BitSparseIndexed.observe f fw bw (decodeVector d) (decodeVector e) (decodeVector u) (2*m) (decodeVector v)).2 :=
    congrArg Prod.snd obs
  have values : Recovery.decode reads.1=old.1 := congrArg Prod.fst obs
  have recValue := Recovery.recover_decode f m reads.1
  rw [values] at recValue
  unfold trial BitSparseCost.trial
  change (match Recovery.recover f m reads.1 with
    | none => BitSparseCost.Run.mk none reads.2 0 0
    | some p => _) = (match SparseRecoveryEuclid.recover f m old.1 with
    | none => BitSparseCost.Run.mk none old.2 0 0
    | some p => _)
  rw [←recValue]
  cases Recovery.recover f m reads.1 with
  | none =>
    simp only [Option.map]
    exact congrArg (fun n=>BitSparseCost.Run.mk none n 0 0) count
  | some p =>
    simp only [Option.map,Recovery.shape_decode,count]
    split
    · let eval := replay f fw bw d e (Recovery.trim p.tail) v
      let oldEval := BitSparseIndexed.replay f fw bw (decodeVector d) (decodeVector e)
        (SparseRecoveryEuclid.trim (Recovery.decode p).tail) (decodeVector v)
      have poly : (Recovery.trim p.tail).map unpack=SparseRecoveryEuclid.trim (Recovery.decode p).tail :=
        (Recovery.trim_decode p.tail).trans (congrArg SparseRecoveryEuclid.trim (Recovery.tail_decode p))
      have same : (decodeVector eval.1,eval.2)=oldEval := by
        have eq := replay_decode f fw bw d e (Recovery.trim p.tail) v
        rw [poly] at eq
        exact eq
      have v1 : decodeVector eval.1=oldEval.1 := congrArg Prod.fst same
      have v2 : eval.2=oldEval.2 := congrArg Prod.snd same
      change BitSparseCost.Run.mk (check bw i eval.1).1 old.2 eval.2 (check bw i eval.1).2 =
        BitSparseCost.Run.mk (BitSparseCost.check bw i oldEval.1).1 old.2 oldEval.2 (BitSparseCost.check bw i oldEval.1).2
      rw [check_decode,v1,v2]
    · rfl

end Trial

section Price
open SparseSolverField (Seed width)
open SparseBitField (seedWord)

/-- One iteration has two sparse products, two diagonal scales, and either
an observation or a replay update. A validation uses at most this same
allowance. `S` is the sum of both support lengths. -/
def vectorBill (m c S w passes : ℕ) : ℕ :=
  passes*((S+m)*(8*(w+1))+(2*m+c)*(50*(w+1)^2)+(S+8*(m+c+1))*(16*(w+1)))

/-- In addition to the arithmetic calls, a division shift examines at most
three buffers of width `W`, including the quotient prefix copied by append.
Each reached update and terminal test has a constant number of scans of
buffers of width at most `2*W`, including the untrimmed cofactor products. -/
def recoveryBill (m w shifts adds muls inverses : ℕ) : ℕ :=
  let W := 2*m+1
  adds*(8*(w+1))+muls*(50*(w+1)^2)+inverses*(92*(w+1)^3)+
    (2*m+shifts+2)*W*(64*(w+1))

def transferSlots (m c j w : ℕ) : ℕ := 2*(j+(3*m+c)*w+1)

/-- Reference counts are evaluated on the same packed transcript. The
counter definitions are for accounting and do not require a second sparse
solve in the application returning the dependency. -/
def residentSlots {m c : ℕ} (f : Word) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (i : Fin m)
    (d : Vector m (width m)) (e : Vector c (width m)) (v u : Vector m (width m)) (j : ℕ) : ℕ :=
  let w := width m
  let S := (SparseSequentialProducts.edges fw.get).length+(SparseSequentialProducts.edges bw.get).length
  let r := trial f fw bw i d e v u
  let reads := (observe f fw bw d e u (2*m) v).1
  let x := Recovery.first w m
  let y := Recovery.second reads.reverse
  let oldX := SparseRecoveryEuclid.first w m
  let oldY := SparseRecoveryEuclid.second (Recovery.decode reads).reverse
  vectorBill m c S w (r.observations+r.replayed+r.validations)+
    recoveryBill m w (Recovery.shiftLog f m (2*m) x y).sum (Recovery.additionCount f m (2*m) x y)
      (BitSparseRecovery.recoveryMuls f m (2*m) oldX oldY) (BitSparseRecovery.recoveryInverses f m (2*m) oldX oldY)+
    seedSlots w+transferSlots m c j w

def printedSlots (m c S j w : ℕ) : ℕ :=
  let W := 2*m+1
  vectorBill m c S w (3*m+2)+
    recoveryBill m w (2*m) (2*m*(5*W)) (2*m*(3*W+1)+W) (2*m+1)+
    128*m^2*(640*(w+1)^4)+transferSlots m c j w

theorem resident_slots {m c : ℕ} (s : Seed (width m)) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (i : Fin m)
    (d : Vector m (width m)) (e : Vector c (width m)) (v u : Vector m (width m)) (j : ℕ) :
    residentSlots (seedWord s) fw bw i d e v u j≤printedSlots m c
      ((SparseSequentialProducts.edges fw.get).length+(SparseSequentialProducts.edges bw.get).length) j (width m) := by
  let w := width m
  let f := seedWord s
  let S := (SparseSequentialProducts.edges fw.get).length+(SparseSequentialProducts.edges bw.get).length
  let r := trial f fw bw i d e v u
  let reads := (observe f fw bw d e u (2*m) v).1
  let x := Recovery.first w m
  let y := Recovery.second reads.reverse
  let oldX := SparseRecoveryEuclid.first w m
  let oldY := SparseRecoveryEuclid.second (Recovery.decode reads).reverse
  have mp : 0<m := Nat.zero_lt_of_lt i.isLt
  have wp : 0<w := SparseSolverField.width_pos mp
  have old := BitSparseCost.trial_counts s wp fw bw i (decodeVector d) (decodeVector e) (decodeVector v) (decodeVector u)
  have counts : r.observations=2*m ∧ r.replayed≤m ∧ r.validations≤2 := by
    change (trial f fw bw i d e v u).observations=2*m ∧ (trial f fw bw i d e v u).replayed≤m ∧
      (trial f fw bw i d e v u).validations≤2
    rw [trial_decode]
    exact old
  have passes : r.observations+r.replayed+r.validations≤3*m+2 := by
    obtain ⟨observation,replays,validations⟩ := counts
    omega
  have semantic : Recovery.decode reads =
      (BitSparseIndexed.observe f fw bw (decodeVector d) (decodeVector e) (decodeVector u) (2*m) (decodeVector v)).1 :=
    congrArg Prod.fst (observe_decode f fw bw d e u (2*m) v)
  have readLen : (Recovery.decode reads).length=2*m := by
    rw [semantic]
    exact (BitSparseIndexed.observe_visits f fw bw (decodeVector d) (decodeVector e) (decodeVector u) (decodeVector v) (2*m)).1
  have packedLen : reads.length=2*m := by simpa only [List.length_map] using readLen
  have addCap : Recovery.additionCount f m (2*m) x y≤2*m*(5*(2*m+1)) :=
    Recovery.actual_additions s wp m mp reads packedLen
  have arithmetic : BitSparseRecovery.recoveryMuls f m (2*m) oldX oldY≤2*m*(3*(2*m+1)+1)+(2*m+1) ∧
      BitSparseRecovery.recoveryInverses f m (2*m) oldX oldY≤2*m+1 :=
    BitSparseRecovery.actual_operations s wp m mp (Recovery.decode reads) readLen
  have fx : Recovery.decodeRow x=oldX := Recovery.first_decode w m
  have fy : Recovery.decodeRow y=oldY := by
    dsimp only [y,oldY]
    rw [Recovery.second_decode,show Recovery.decode reads.reverse=(Recovery.decode reads).reverse from List.map_reverse]
  have qCap : (Recovery.shiftLog f m (2*m) x y).sum≤2*m := by
    rw [Recovery.shiftLog_decode,fx,fy]
    exact (BitSparseRecovery.actual_frame s wp m mp (Recovery.decode reads) readLen).1
  have vectors : vectorBill m c S w (r.observations+r.replayed+r.validations)≤vectorBill m c S w (3*m+2) :=
    Nat.mul_le_mul_right _ passes
  have recovery : recoveryBill m w (Recovery.shiftLog f m (2*m) x y).sum (Recovery.additionCount f m (2*m) x y)
      (BitSparseRecovery.recoveryMuls f m (2*m) oldX oldY) (BitSparseRecovery.recoveryInverses f m (2*m) oldX oldY)≤
      recoveryBill m w (2*m) (2*m*(5*(2*m+1))) (2*m*(3*(2*m+1)+1)+(2*m+1)) (2*m+1) := by
    unfold recoveryBill
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ addCap) (Nat.mul_le_mul_right _ arithmetic.1))
        (Nat.mul_le_mul_right _ arithmetic.2))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_left qCap _) _)))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add vectors recovery) (seed_slots m mp)) _

theorem printed_slots_upper (m c S j w : ℕ) :
    printedSlots m c S j w≤(640*(w+1)^4)*BitSparseCost.printedCharge m c S j := by
  let K := (w+1)^4
  let W := 2*m+1
  have first : w+1≤K := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<w+1) (by decide : 1≤4)
  have second : (w+1)^2≤K := Nat.pow_le_pow_right (by omega) (by decide : 2≤4)
  have third : (w+1)^3≤K := Nat.pow_le_pow_right (by omega) (by decide : 3≤4)
  have one : 1≤K := (Nat.succ_pos w).trans_le first
  have vectors : vectorBill m c S w (3*m+2)≤(640*K)*((3*m+2)*(S+4*(m+c+1))) := by
    let base := (S+m)*(8*(w+1))+(2*m+c)*(50*(w+1)^2)+(S+8*(m+c+1))*(16*(w+1))
    have bv : base≤(S+m)*(8*K)+(2*m+c)*(50*K)+(S+8*(m+c+1))*(16*K) :=
      Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ first))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ second)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ first))
    have lin : (S+m)*8+(2*m+c)*50+(S+8*(m+c+1))*16≤640*(S+4*(m+c+1)) := by omega
    change (3*m+2)*base≤_
    calc
      _ ≤ (3*m+2)*((S+m)*(8*K)+(2*m+c)*(50*K)+(S+8*(m+c+1))*(16*K)) := Nat.mul_le_mul_left _ bv
      _ = (3*m+2)*(((S+m)*8+(2*m+c)*50+(S+8*(m+c+1))*16)*K) := by ring
      _ ≤ (3*m+2)*((640*(S+4*(m+c+1)))*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lin)
      _ = _ := by ring
  have recovery : recoveryBill m w (2*m) (2*m*(5*W)) (2*m*(3*W+1)+W) (2*m+1)≤
      (640*K)*((4*m+2)*(12*(2*m+1))) := by
    have b : (2*m*(5*W))*8+(2*m*(3*W+1)+W)*50+W*92+(4*m+2)*W*64≤
        640*((4*m+2)*(12*(2*m+1))) := by dsimp only [W]; nlinarith only [Nat.zero_le m,Nat.zero_le (m*m)]
    have room : recoveryBill m w (2*m) (2*m*(5*W)) (2*m*(3*W+1)+W) (2*m+1)≤
        (2*m*(5*W))*(8*K)+(2*m*(3*W+1)+W)*(50*K)+W*(92*K)+(4*m+2)*W*(64*K) := by
      unfold recoveryBill
      change _+((2*m+2*m+2)*W)*(64*(w+1))≤_
      rw [show 2*m+2*m+2=4*m+2 by omega]
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ first))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ second)))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ third)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ first))
    calc
      _ ≤ _ := room
      _ = ((2*m*(5*W))*8+(2*m*(3*W+1)+W)*50+W*92+(4*m+2)*W*64)*K := by ring
      _ ≤ (640*((4*m+2)*(12*(2*m+1))))*K := Nat.mul_le_mul_right _ b
      _ = _ := by ring
  have transfer : transferSlots m c j w≤(640*K)*(3*m+c+j+1) := by
    have wle : w≤K := (Nat.le_add_right _ _).trans first
    have send : j+(3*m+c)*w+1≤j*K+(3*m+c)*K+K :=
      Nat.add_le_add (Nat.add_le_add (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left j one)
        (Nat.mul_le_mul_left _ wle)) one
    calc
      _ ≤ 2*(j*K+(3*m+c)*K+K) := Nat.mul_le_mul_left _ send
      _ = 2*(K*(3*m+c+j+1)) := by ring
      _ ≤ 640*(K*(3*m+c+j+1)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  unfold printedSlots BitSparseCost.printedCharge
  change _+128*m^2*(640*K)+_≤_
  calc
    _ ≤ (640*K)*((3*m+2)*(S+4*(m+c+1)))+(640*K)*((4*m+2)*(12*(2*m+1)))+
        128*m^2*(640*K)+(640*K)*(3*m+c+j+1) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add vectors recovery) _) transfer
    _ = _ := by dsimp only [K]; ring

/-- Bit-addressed resident storage. Each slot's constant-count bit actions,
address decoding and loop-counter traffic are charged at width `A`. -/
def bitPrice (A slots : ℕ) : ℕ := (A+1)*slots

theorem resident_polynomial {m c : ℕ} (s : Seed (width m)) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (i : Fin m)
    (d : Vector m (width m)) (e : Vector c (width m)) (v u : Vector m (width m)) (j A : ℕ)
    (columns : c≤m) :
    let S := (SparseSequentialProducts.edges fw.get).length+(SparseSequentialProducts.edges bw.get).length
    bitPrice A (residentSlots (seedWord s) fw bw i d e v u j)≤
      (A+1)*(327680*(width m+1)^4)*(m*S+m^2+j+1) := by
  intro S
  have outer := resident_slots s fw bw i d e v u j
  have word := printed_slots_upper m c S j (width m)
  have printed := BitSparseCost.printed_simplify (S:=S) (j:=j) (Nat.zero_lt_of_lt i.isLt) columns
  unfold bitPrice
  calc
    _ ≤ (A+1)*(640*(width m+1)^4)*BitSparseCost.printedCharge m c S j := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (A+1) (outer.trans word)
    _ ≤ (A+1)*(640*(width m+1)^4)*(512*(m*S+m^2+j+1)) := Nat.mul_le_mul_left _ printed
    _ = _ := by ring

end Price

end BitSparseCorePrice
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.product_slots
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.inverse_slots
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.observe_decode
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.replay_decode
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.Recovery.recover_decode
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.trial_decode
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.resident_slots
set_option linter.hashCommand false in
#print axioms BitSparseCorePrice.resident_polynomial
