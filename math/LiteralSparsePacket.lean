module

public import LiteralLatePivotPhase

@[expose] public section

/-! Astra 6.2. Read the genuine fair sparse-solver block once from a
left-to-right bit stream. Indices are generated from the occupied row
and column counts and never looked up in the virtual coin space. -/
namespace LiteralSparsePacket
open KalaiExactCoin SparseSolverField SparseSequentialProducts
open LiteralLatePivotPhase (Packet)
open NativeMixedLedger NativeObservedArchive NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate
open scoped Classical
set_option maxHeartbeats 6700000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 8192

def writeCode : (k : ℕ)→Seed.Bits k→Word k
  | 0,_ => ()
  | k+1,s => (decide (s 0=1),writeCode k (s ∘ Fin.succ))

def readCode : (k : ℕ)→Word k→Seed.Bits k
  | 0,_ => Fin.elim0
  | k+1,(b,tail) => Fin.cases (if b then 1 else 0) (readCode k tail)

private theorem restore (b : ZMod 2) : (if decide (b=1) then (1:ZMod 2) else 0)=b := by
  have alternatives : b=0 ∨ b=1 := by
    fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases alternatives with rfl | rfl <;> simp

theorem read_code (k : ℕ) (s : Seed.Bits k) : readCode k (writeCode k s)=s := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact restore (s 0)
    · change (readCode k (writeCode k (s ∘ Fin.succ))) j=s j.succ
      rw [ih]
      rfl

theorem write_code (k : ℕ) (s : Word k) : writeCode k (readCode k s)=s := by
  induction k with
  | zero => cases s; rfl
  | succ k ih =>
    obtain ⟨b,x⟩ := s
    have eq : readCode (k+1) (b,x) ∘ Fin.succ=readCode k x := by funext j; rfl
    change (decide (readCode (k+1) (b,x) 0=1),writeCode k (readCode (k+1) (b,x) ∘ Fin.succ))=(b,x)
    rw [eq,ih]
    cases b <;> simp [readCode]

theorem encode_length (k : ℕ) (w : Word k) : (KalaiExactCoin.encode k w).length=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_,w⟩ := w
    simp only [KalaiExactCoin.encode,List.length_cons,ih]

theorem coords_ofFn {V : Type*} {n : ℕ} (v : Fin n→V) :
    coordinates v=List.ofFn (fun j=>(j.val,v j)) := by
  unfold coordinates
  rw [←List.ofFn_id,List.map_ofFn]
  rfl

def writeVec {n k : ℕ} (v : Fin n→Seed.Bits k) : List Bool :=
  (List.ofFn (fun i=>KalaiExactCoin.encode k (writeCode k (v i)))).flatten

def readVec (w : ℕ) : ℕ→ℕ→List Bool→Option (SparseSequentialBits.Tape w×List Bool)
  | _,0,s => some ([],s)
  | i,n+1,s =>
    match readWord w s with
    | none => none
    | some (a,t) =>
      match readVec w (i+1) n t with
      | none => none
      | some (v,tail) => some ((i,readCode w a)::v,tail)

theorem read_vec {w n : ℕ} (v : Fin n→Seed.Bits w) (start : ℕ) (tail : List Bool) :
    readVec w start n (writeVec v++tail)=
      some (List.ofFn (fun i : Fin n=>(start+i.val,v i)),tail) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    let v' (i : Fin n) := v i.succ
    have e : writeVec v=KalaiExactCoin.encode w (writeCode w (v 0))++writeVec v' := by
      unfold writeVec
      rw [List.ofFn_succ,List.flatten_cons]
    rw [e,List.append_assoc,readVec,read_word_encode]
    dsimp only
    rw [ih v']
    dsimp only
    rw [List.ofFn_succ,read_code]
    simp only [Fin.val_zero,Nat.add_zero]
    have same : List.ofFn (fun i : Fin n=>(start+1+i.val,v' i))=
        List.ofFn (fun i : Fin n=>(start+i.succ.val,v i.succ)) := by
      apply congrArg List.ofFn
      funext j
      exact Prod.ext (by simp only [Fin.val_succ]; omega) rfl
    rw [same]

theorem write_vec_length {w n : ℕ} (v : Fin n→Seed.Bits w) : (writeVec v).length=n*w := by
  induction n with
  | zero => simp [writeVec]
  | succ n ih =>
    unfold writeVec
    rw [List.ofFn_succ,List.flatten_cons,List.length_append]
    rw [encode_length,show ((List.ofFn (fun i : Fin n=>
      KalaiExactCoin.encode w (writeCode w (v i.succ)))).flatten).length=n*w from ih (v ∘ Fin.succ)]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]

def packet {j r c w : ℕ} (t : Word j×Seed.Tape w (Fin r) (Fin c)) : Packet w :=
  ⟨value j t.1,coordinates t.2.1.1,coordinates t.2.1.2,coordinates t.2.2.1,coordinates t.2.2.2⟩

def write {j r c w : ℕ} (t : Word j×Seed.Tape w (Fin r) (Fin c)) : List Bool :=
  KalaiExactCoin.encode j t.1++writeVec t.2.1.1++writeVec t.2.1.2++writeVec t.2.2.1++writeVec t.2.2.2

def read (j r c w : ℕ) (bs : List Bool) : Option (Packet w×List Bool) :=
  match readWord j bs with
  | none => none
  | some (mark,a) =>
    match readVec w 0 r a with
    | none => none
    | some (left,b) =>
      match readVec w 0 c b with
      | none => none
      | some (right,v) =>
        match readVec w 0 r v with
        | none => none
        | some (vector,u) =>
          match readVec w 0 r u with
          | none => none
          | some (test,tail) => some (⟨value j mark,left,right,vector,test⟩,tail)

theorem roundtrip {j r c w : ℕ} (t : Word j×Seed.Tape w (Fin r) (Fin c)) (tail : List Bool) :
    read j r c w (write t++tail)=some (packet t,tail) := by
  unfold read write
  simp only [List.append_assoc,read_word_encode,read_vec,Nat.zero_add,packet,coords_ofFn]

theorem write_length {j r c w : ℕ} (t : Word j×Seed.Tape w (Fin r) (Fin c)) :
    (write t).length=j+(3*r+c)*w := by
  simp only [write,List.length_append,encode_length,write_vec_length]
  ring

variable {u v raw s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]

def run {N raw s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (markBits : ℕ) (bits : List Bool) :
    MainInternalChildLoop.Outcome N (LiteralReachedArchive.Payload s)×List Bool :=
  let m := rows.length+pivots.length
  let entries := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)
  let c := (LatePublicSparseErasure.keys (RetainedColumnCodes.code F.probeCount) entries).length
  match read markBits m c (width m) bits with
  | none => (.failed,bits)
  | some (z,tail) => (LiteralPublicPhase.run F pivots z.mark z.left z.right z.vector z.test rows,tail)

theorem onFair (idx : ℕ) (F : Family (u*v) s) (L : Hist u v raw) (w : PivotRows s)
    (G : NativeMixedPrepared.Family.Guards F) (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
    (h : LateCertifiedMatrix.Valid idx F L w)
    (bad : ∀j,F.bad j=NativeProbeParameters.bad (F.proposal j))
    (coin : (LateCertifiedMatrix.native idx F G T use L w h).Tape)
    (out : Output F L)
    (ret : ((LateCertifiedMatrix.native idx F G T use L w h).run coin).output=some out)
    (tail : List Bool) :
    let t := LatePublicSparseTape.fairEquiv idx F L w G T use h coin
    run F w L.retained (Nat.clog 2 (8*LatePrivateColumnBudget.pages F idx)) (write t++tail)=
      (.row (w,LatePublicSparseErasure.selectedPayload (codedData F L w G h.pu h.au h.rows) out),tail) := by
  intro t
  have tableEq : LiteralPublicFlags.flags F (archive L w)=LatePublicSparseErasure.table F L w :=
    LiteralPublicFlags.flags_eq F (archive L w) bad (observedValue L) h.rows
  unfold run
  dsimp only
  have eq : LiteralPublicFlags.flags F (⟨L.retained,w⟩ : Archive raw s)=
      LatePublicSparseErasure.table F L w := tableEq
  rw [eq,show (LatePublicSparseErasure.keys (RetainedColumnCodes.code F.probeCount)
    (LatePublicSparseErasure.table F L w)).length=LatePublicSparseTape.columns F L w from rfl]
  erw [roundtrip t tail]
  dsimp only [packet]
  have result := LiteralPublicPhase.returned idx F L w G T use h bad coin out ret
  dsimp only at result
  exact Prod.ext result rfl

end LiteralSparsePacket
set_option linter.hashCommand false in
#print axioms LiteralSparsePacket.onFair
