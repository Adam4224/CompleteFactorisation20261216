module

public import BitTapeDrawBlock
public import BitTapeFieldCore
public import LiteralSparsePacket

@[expose] public section

/-! Produce a stream of field words from unary length and width. The
width is reused, the length restored, and the generated bits are
rewound once to low-degree-first order. -/
namespace BitTape.Packet
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open BitTape.Field (word poly)
open LiteralSparsePacket (writeVec writeCode)

abbrev L := List Cell
def tally (n : ℕ) : L := List.replicate n .mark

theorem write_encode {k : ℕ} (a : Code k) :
    KalaiExactCoin.encode k (writeCode k a) = Sparse.encode a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq (z : ZMod 2) : decide (z=1)=decide (z≠0) := by revert z; decide
    rw [writeCode,KalaiExactCoin.encode,ih,eq]
    unfold Sparse.encode
    rw [List.ofFn_succ (f:=fun i => decide (a i ≠ 0))]
    rfl

theorem write_cons {k n : ℕ} (v : Fin (n+1) → Code k) :
    writeVec v = Sparse.encode (v 0) ++ writeVec (v ∘ Fin.succ) := by
  unfold writeVec
  rw [List.ofFn_succ,List.flatten_cons,write_encode]
  rfl

namespace Vec
inductive Stack where
  | len | width | out | tmp | save | mirror
  deriving DecidableEq
inductive PC where
  | next | draw | rewind | restore | emit | done
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.len,.width,.out,.tmp,.save,.mirror},by intro i; cases i <;> simp⟩
instance : Fintype PC :=
  ⟨{.next,.draw,.rewind,.restore,.emit,.done},by intro i; cases i <;> simp⟩

def st (n k : ℕ) (o t : L) (s m : ℕ) : Store Stack Cell
  | .len => tally n
  | .width => tally k
  | .out => o
  | .tmp => t
  | .save => tally s
  | .mirror => tally m

def rule : Draw.Rule Stack Cell PC
  | .next,h =>
    match h .len with
    | none => Draw.idle .restore
    | some _ => Draw.pureStep .draw fun
      | .len => .pop
      | .mirror => .push .mark
      | _ => .stay
  | .draw,h =>
    match h .width with
    | none => Draw.pureStep .rewind fun
      | .tmp => .push .last
      | _ => .stay
    | some _ => (true, fun b => (.draw,fun
      | .width => .pop
      | .save => .push .mark
      | .tmp => .push (.bit b)
      | _ => .stay))
  | .rewind,h =>
    match h .save with
    | none => Draw.idle .next
    | some _ => Draw.pureStep .rewind fun
      | .save => .pop
      | .width => .push .mark
      | _ => .stay
  | .restore,h =>
    match h .mirror with
    | none => Draw.idle .emit
    | some _ => Draw.pureStep .restore fun
      | .mirror => .pop
      | .len => .push .mark
      | _ => .stay
  | .emit,h =>
    match h .tmp with
    | none => Draw.idle .done
    | some z => Draw.pureStep .emit fun
      | .tmp => .pop
      | .out => .push z
      | _ => .stay
  | .done,_ => Draw.idle .done

theorem stopped : Draw.Stopped rule .done := fun _ => rfl

abbrev Run := Draw.Runs rule

theorem draw (n m : ℕ) (bs : List Bool) (t : L) (s : ℕ) :
    Run .draw (st n bs.length [] t s m)
      .rewind (st n 0 [] ((ScaleRun.maskRow bs).reverse++t) (s+bs.length) m)
      bs (bs.length+1) := by
  induction bs generalizing s t with
  | nil => exact .one false rfl rfl (by intro i; cases i <;> rfl)
  | cons b bs ih =>
    have h : Run .draw (st n (bs.length+1) [] t s m)
        .draw (st n bs.length [] (.bit b::t) (s+1) m) [b] 1 :=
      .one b rfl rfl (by intro i;cases i <;> rfl)
    simpa [ScaleRun.maskRow,bits,Nat.add_comm 1,Nat.add_assoc,Nat.add_right_comm s 1]
      using h.trans (ih (.bit b::t) (s+1))

theorem rewind (n k m : ℕ) (t : L) (s : ℕ) :
    Run .rewind (st n k [] t s m) .next (st n (k+s) [] t 0 m) [] (s+1) := by
  induction s generalizing k with
  | zero => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | succ s ih =>
    have h : Run .rewind (st n k [] t (s+1) m) .rewind (st n (k+1) [] t s m) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    rw [show k+(s+1)=k+1+s by omega]
    exact (h.trans (ih (k+1))).mono (by omega)

theorem restore (n k m : ℕ) (t : L) :
    Run .restore (st n k [] t 0 m) .emit (st (n+m) k [] t 0 0) [] (m+1) := by
  induction m generalizing n with
  | zero => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | succ m ih =>
    have h : Run .restore (st n k [] t 0 (m+1)) .restore (st (n+1) k [] t 0 m) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    rw [show n+(m+1)=n+1+m by omega]
    exact (h.trans (ih (n+1))).mono (by omega)

theorem emit (n k : ℕ) (t o : L) :
    Run .emit (st n k o t 0 0) .done (st n k (t.reverse++o) [] 0 0) [] (t.length+1) := by
  induction t generalizing o with
  | nil => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons z t ih =>
    have h : Run .emit (st n k o (z::t) 0 0) .emit (st n k (z::o) t 0 0) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (z::o))).mono (by omega)

theorem walk {n k : ℕ} (v : Fin n → Code k) (t : L) (m : ℕ) :
    Run .next (st n k [] t 0 m)
      .restore (st 0 k [] ((poly (List.ofFn v)).reverse++t) 0 (m+n))
      (writeVec v) (n*(2*k+3)+1) := by
  induction n generalizing m t with
  | zero =>
    rw [Nat.zero_mul]
    exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | succ n ih =>
    have h : Run .next (st (n+1) k [] t 0 m) .draw (st n k [] t 0 (m+1)) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    let z := (word (v 0)).reverse++t
    have d := draw n (m+1) (Sparse.encode (v 0)) t 0
    rw [Sparse.length_encode,Nat.zero_add] at d
    have r := rewind n 0 (m+1) z k
    rw [Nat.zero_add] at r
    have a := ((h.trans d).trans r).trans (ih (v ∘ Fin.succ) z (m+1))
    simp only [List.nil_append,List.append_nil] at a
    rw [write_cons,List.ofFn_succ,show m+(n+1)=m+1+n by omega,Nat.succ_mul n]
    simp only [poly,List.flatMap_cons,List.reverse_append,List.append_assoc]
    apply a.mono
    omega

def price (n k : ℕ) := n*(3*k+5)+3

theorem run {n k : ℕ} (v : Fin n → Code k) :
    Run .next (st n k [] [] 0 0) .done (st n k (poly (List.ofFn v)) [] 0 0)
      (writeVec v) (price n k) := by
  have a := walk v [] 0
  rw [Nat.zero_add,List.append_nil] at a
  have b := restore 0 k n (poly (List.ofFn v)).reverse
  rw [Nat.zero_add] at b
  have c := emit n k (poly (List.ofFn v)).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,Field.poly_length,List.length_ofFn] at c
  have h := (a.trans b).trans c
  simp only [List.append_nil] at h
  apply h.mono
  unfold price
  exact le_of_eq (by ring)

end Vec
end BitTape.Packet
#print axioms BitTape.Packet.Vec.run
