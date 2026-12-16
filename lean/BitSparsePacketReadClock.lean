module

public import LiteralSparsePacket
public import BitEpochCostPrimitive

@[expose] public section

/-! Astra 6.2. Charge the bits actually traversed in the literal sparse
packet, including an incomplete word, while returning the same result and
unused suffix as the reached parser. -/
namespace BitSparsePacketReadClock

open LiteralLatePivotPhase (Packet)
open SparseSequentialBits (Tape)
set_option autoImplicit false
set_option maxHeartbeats 3800000

abbrev Read (A : Type) := Option (A×List Bool)×ℕ

def finish {A : Type} (a : A) (bits : List Bool) : Read A := (some (a,bits),0)

def bind {A B : Type} (u : Read A) (k : A→List Bool→Read B) : Read B :=
  match u.1 with
  | none => (none,u.2)
  | some (a,tail) =>
    let v := k a tail
    (v.1,u.2+v.2)

theorem bind_value {A B : Type} (u : Read A) (k : A→List Bool→Read B) :
    (bind u k).1=u.1.bind (fun p=>(k p.1 p.2).1) := by
  unfold bind
  cases u.1 with
  | none => rfl
  | some p => cases p; rfl

theorem bind_slots {A B : Type} (u : Read A) (k : A→List Bool→Read B) (bound : ℕ)
    (after : ∀a tail,(k a tail).2≤bound) : (bind u k).2≤u.2+bound := by
  unfold bind
  split
  · exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (after _ _) _

def exactSuffix {A : Type} (u : Read A) (bits : List Bool) : Prop :=
  match u.1 with
  | none => u.2=bits.length
  | some (_,tail) => u.2+tail.length=bits.length

theorem finish_suffix {A : Type} (a : A) (bits : List Bool) : exactSuffix (finish a bits) bits := by
  simp only [finish,exactSuffix,Nat.zero_add]

theorem bind_suffix {A B : Type} (u : Read A) (k : A→List Bool→Read B) (bits : List Bool)
    (first : exactSuffix u bits) (after : ∀a tail,exactSuffix (k a tail) tail) : exactSuffix (bind u k) bits := by
  cases read : u.1 with
  | none => simpa only [bind,exactSuffix,read] using first
  | some p =>
    obtain ⟨a,tail⟩ := p
    have length : u.2+tail.length=bits.length := by simpa only [exactSuffix,read] using first
    have later := after a tail
    cases second : (k a tail).1 with
    | none =>
      simp only [bind,exactSuffix,read,second] at later ⊢
      omega
    | some q =>
      obtain ⟨b,remainder⟩ := q
      simp only [bind,exactSuffix,read,second] at later ⊢
      omega

def word : (w : ℕ)→List Bool→Read (KalaiExactCoin.Word w)
  | 0,bits => finish () bits
  | _+1,[] => (none,0)
  | w+1,b::tail =>
    let x := word w tail
    (x.1.map (fun p=>((b,p.1),p.2)),x.2+1)

theorem word_value (w : ℕ) (bits : List Bool) : (word w bits).1=KalaiExactCoin.readWord w bits := by
  induction w generalizing bits with
  | zero => rfl
  | succ w ih =>
    cases bits with
    | nil => rfl
    | cons b tail =>
      simp only [word,KalaiExactCoin.readWord,ih]

theorem word_slots (w : ℕ) (bits : List Bool) : (word w bits).2≤w := by
  induction w generalizing bits with
  | zero => exact le_rfl
  | succ w ih =>
    cases bits with
    | nil => exact Nat.zero_le _
    | cons b tail => exact Nat.add_le_add_right (ih tail) 1

theorem word_suffix (w : ℕ) (bits : List Bool) : exactSuffix (word w bits) bits := by
  induction w generalizing bits with
  | zero => exact finish_suffix _ _
  | succ w ih =>
    cases bits with
    | nil => rfl
    | cons b tail =>
      have short := ih tail
      cases read : (word w tail).1 with
      | none =>
        simp only [word,exactSuffix,read,Option.map,List.length_cons] at short ⊢
        omega
      | some p =>
        obtain ⟨a,bs⟩ := p
        simp only [word,exactSuffix,read,Option.map,List.length_cons] at short ⊢
        omega

def vector (w : ℕ) : ℕ→ℕ→List Bool→Read (Tape w)
  | 0,_,bits => finish [] bits
  | n+1,i,bits => bind (word w bits) (fun a tail=>
    bind (vector w n (i+1) tail) (fun xs rest=>finish ((i,LiteralSparsePacket.readCode w a)::xs) rest))

theorem vector_value (w n i : ℕ) (bits : List Bool) :
    (vector w n i bits).1=LiteralSparsePacket.readVec w i n bits := by
  induction n generalizing i bits with
  | zero => rfl
  | succ n ih =>
    simp only [vector,bind_value,word_value,LiteralSparsePacket.readVec]
    cases KalaiExactCoin.readWord w bits with
    | none => rfl
    | some p =>
      obtain ⟨a,tail⟩ := p
      simp only [Option.bind_some,Prod.fst,Prod.snd,ih]
      cases LiteralSparsePacket.readVec w (i+1) n tail <;> rfl

theorem vector_slots (w n i : ℕ) (bits : List Bool) : (vector w n i bits).2≤n*w := by
  induction n generalizing i bits with
  | zero => simp [vector,finish]
  | succ n ih =>
    have later (a : KalaiExactCoin.Word w) (tail : List Bool) :
        (bind (vector w n (i+1) tail) (fun xs rest=>finish ((i,LiteralSparsePacket.readCode w a)::xs) rest)).2≤n*w := by
      have branch := bind_slots (vector w n (i+1) tail)
        (fun xs rest=>finish ((i,LiteralSparsePacket.readCode w a)::xs) rest) 0 (fun _ _=>by simp [finish])
      exact branch.trans (by simpa only [Nat.add_zero] using ih (i+1) tail)
    have bound := (bind_slots (word w bits) _ (n*w) later).trans (Nat.add_le_add_right (word_slots w bits) (n*w))
    simpa only [vector,Nat.succ_mul,Nat.add_comm] using bound

theorem vector_suffix (w n i : ℕ) (bits : List Bool) : exactSuffix (vector w n i bits) bits := by
  induction n generalizing i bits with
  | zero => exact finish_suffix _ _
  | succ n ih =>
    exact bind_suffix _ _ _ (word_suffix w bits) (fun _ tail=>
      bind_suffix _ _ _ (ih (i+1) tail) (fun _ _=>finish_suffix _ _))

def packet (j m c w : ℕ) (bits : List Bool) : Read (Packet w) :=
  bind (word j bits) (fun mark a=>bind (vector w m 0 a) (fun d b=>bind (vector w c 0 b) (fun e v=>
    bind (vector w m 0 v) (fun x u=>bind (vector w m 0 u) (fun y tail=>
      finish ⟨KalaiExactCoin.value j mark,d,e,x,y⟩ tail)))))

theorem packet_value (j m c w : ℕ) (bits : List Bool) :
    (packet j m c w bits).1=LiteralSparsePacket.read j m c w bits := by
  simp only [packet,bind_value,word_value,vector_value,LiteralSparsePacket.read]
  cases KalaiExactCoin.readWord j bits with
  | none => rfl
  | some a =>
    obtain ⟨mark,a⟩ := a
    simp only [Option.bind_some,Prod.fst,Prod.snd]
    cases LiteralSparsePacket.readVec w 0 m a with
    | none => rfl
    | some b =>
      obtain ⟨d,b⟩ := b
      simp only [Option.bind_some,Prod.fst,Prod.snd]
      cases LiteralSparsePacket.readVec w 0 c b with
      | none => rfl
      | some v =>
        obtain ⟨e,v⟩ := v
        simp only [Option.bind_some,Prod.fst,Prod.snd]
        cases LiteralSparsePacket.readVec w 0 m v with
        | none => rfl
        | some u =>
          obtain ⟨x,u⟩ := u
          simp only [Option.bind_some,Prod.fst,Prod.snd]
          cases LiteralSparsePacket.readVec w 0 m u with
          | none => rfl
          | some result => cases result; rfl

theorem packet_suffix (j m c w : ℕ) (bits : List Bool) : exactSuffix (packet j m c w bits) bits :=
  bind_suffix _ _ _ (word_suffix j bits) (fun _ a=>bind_suffix _ _ _ (vector_suffix w m 0 a)
    (fun _ b=>bind_suffix _ _ _ (vector_suffix w c 0 b) (fun _ v=>bind_suffix _ _ _ (vector_suffix w m 0 v)
      (fun _ u=>bind_suffix _ _ _ (vector_suffix w m 0 u) (fun _ _=>finish_suffix _ _)))))

private theorem bind_budget {A B : Type} (u : Read A) (k : A→List Bool→Read B) (first next : ℕ)
    (start : u.2≤first) (after : ∀a tail,(k a tail).2≤next) : (bind u k).2≤first+next :=
  (bind_slots u k next after).trans (Nat.add_le_add_right start next)

theorem packet_slots (j m c w : ℕ) (bits : List Bool) : (packet j m c w bits).2≤j+(3*m+c)*w := by
  have count : (packet j m c w bits).2≤j+(m*w+(c*w+(m*w+(m*w+0)))) :=
    bind_budget _ _ j _ (word_slots j bits) (fun _ a=>bind_budget _ _ (m*w) _ (vector_slots w m 0 a)
      (fun _ b=>bind_budget _ _ (c*w) _ (vector_slots w c 0 b) (fun _ v=>bind_budget _ _ (m*w) _ (vector_slots w m 0 v)
        (fun _ u=>bind_budget _ _ (m*w) 0 (vector_slots w m 0 u) (fun _ _=>le_rfl)))))
  rwa [show j+(m*w+(c*w+(m*w+(m*w+0))))=j+(3*m+c)*w by ring] at count

end BitSparsePacketReadClock

namespace BitSparseResidentAddress

set_option autoImplicit false

/-- Number of address bits for a finite reserve of slots and a coefficient
or handle of at most that width in each slot. `j` and `w` are the mark and
scalar operand widths. -/
def width (slots j w : ℕ) : ℕ := 2*(slots.size+j+w)+2

theorem operand_width (slots j w : ℕ) : j≤width slots j w ∧ w≤width slots j w := by
  unfold width
  omega

private theorem linear_le_power (k : ℕ) : 2*k+3≤2^(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ+2=(k+2)+1 by omega,pow_succ]
    omega

theorem reserve (slots j w : ℕ) : slots*(width slots j w+1)<2^(width slots j w) := by
  let b := slots.size+j+w
  have small : slots<2^b := (Nat.lt_size_self slots).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp only [b]; omega))
  change slots*(2*b+3)<2^(2*b+2)
  calc
    _ < 2^b*(2*b+3) := Nat.mul_lt_mul_of_pos_right small (by omega)
    _ ≤ 2^b*2^(b+2) := Nat.mul_le_mul_left _ (linear_le_power b)
    _ = _ := by rw [←pow_add,show b+(b+2)=2*b+2 by omega]

def address {slots : ℕ} (A : ℕ) (i : Fin slots) (digit : Fin (A+1)) : ℕ := i.val*(A+1)+digit.val

theorem interval {slots : ℕ} (A : ℕ) (i : Fin slots) (digit : Fin (A+1)) :
    i.val*(A+1)≤address A i digit ∧ address A i digit<(i.val+1)*(A+1) := by
  unfold address
  rw [Nat.add_mul,Nat.one_mul]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left digit.isLt _⟩

theorem address_fit {slots j w : ℕ} (i : Fin slots) (digit : Fin (width slots j w+1)) :
    address (width slots j w) i digit<2^(width slots j w) :=
  ((interval _ i digit).2.trans_le (Nat.mul_le_mul_right _ i.isLt)).trans (reserve slots j w)

theorem address_injective (slots A : ℕ) :
    Function.Injective (fun x : Fin slots×Fin (A+1)=>address A x.1 x.2) := by
  intro x y same
  obtain ⟨i,a⟩ := x
  obtain ⟨k,b⟩ := y
  have ltAddress {i k : Fin slots} {a b : Fin (A+1)} (h : i.val<k.val) : address A i a<address A k b :=
    ((interval _ i a).2.trans_le (Nat.mul_le_mul_right _ h)).trans_le (interval _ k b).1
  have ik : i.val=k.val := (lt_trichotomy i.val k.val).resolve_left
    (fun h=>(Nat.ne_of_lt (ltAddress (a:=a) (b:=b) h)) same) |>.resolve_right
      (fun h=>(Nat.ne_of_lt (ltAddress (a:=b) (b:=a) h)) same.symm)
  have eq : i=k := Fin.ext ik
  subst k
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel same))

/-- Charge only the reached operations. The address of any bit in a
resident slot has the proved width. -/
theorem trace_price {slots j w : ℕ} (trace : List (Fin slots×Fin (width slots j w+1))) :
    BitEpochCostPrimitive.readPrice (trace.map (fun p=>address (width slots j w) p.1 p.2))≤
      trace.length*(width slots j w+1) := by
  rw [←List.length_map (f:=fun p : Fin slots×Fin (width slots j w+1)=>address (width slots j w) p.1 p.2)]
  apply BitEpochCostPrimitive.read_price
  intro a mem
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  exact address_fit p.1 p.2

end BitSparseResidentAddress

set_option linter.hashCommand false in
#print axioms BitSparsePacketReadClock.packet_value
set_option linter.hashCommand false in
#print axioms BitSparsePacketReadClock.packet_suffix
set_option linter.hashCommand false in
#print axioms BitSparsePacketReadClock.packet_slots
set_option linter.hashCommand false in
#print axioms BitSparseResidentAddress.address_injective
set_option linter.hashCommand false in
#print axioms BitSparseResidentAddress.trace_price
