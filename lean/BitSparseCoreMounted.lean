module

public import BitSparseCorePrice
public import BitSparsePublic
public import LiteralLateFirstReturn

@[expose] public section

/-! Astra 6.2. The materialized resident solver consumes the actual mark
and four scalar vectors from the reached public packet. The support arrays
are already mounted. An invalid mark or a short word takes the original
failure branch, with the original remaining word. -/
namespace BitSparseCoreMounted

open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (coordinates edges)
open SparseRecoveryCodec (Code)
open SparseSolverField (width)
open BitSparseIndexed (tabulate get_tabulate)
open BitSparseCorePrice (Vector pack unpack decodeVector)
open LiteralLatePivotPhase (Packet)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8500

/-- One copy of the sequence of scalar words, then direct indexing into it.
Each individual scalar is materialized once before entering the solve. -/
def load {w : ℕ} (n : ℕ) (xs : SparseSequentialBits.Tape w) : Vector n w :=
  let source := xs.toArray
  tabulate (fun i=>pack ((source[i.val]?.map Prod.snd).getD 0))

private theorem same_list_get {X : Type*} {a b : List X} (same : a=b)
    (i : ℕ) (ha : i<a.length) (hb : i<b.length) : a.get ⟨i,ha⟩=b.get ⟨i,hb⟩ := by
  cases same
  rfl

private theorem array_list_get {X : Type*} (xs : List X) (i : ℕ) (h : i<xs.length) :
    xs.toArray[i]'(by simpa only [List.size_toArray] using h)=xs.get ⟨i,h⟩ := by
  rw [List.getElem_toArray, List.get_eq_getElem]

theorem load_decode {n w : ℕ} (v : Fin n → Code w) :
    decodeVector (load n (coordinates v))=tabulate v := by
  unfold decodeVector
  apply congrArg tabulate
  funext i
  rw [load,get_tabulate]
  have len : (coordinates v).length=n := by simp [LiteralSparsePacket.coords_ofFn]
  have good : i.val<(coordinates v).length := len.symm ▸ i.isLt
  have inside : i.val<(coordinates v).toArray.size := by simpa only [List.size_toArray] using good
  rw [getElem?_pos (coordinates v).toArray i.val inside,BitSparseCorePrice.unpack_pack]
  change ((coordinates v).toArray[i.val]'inside).2=v i
  rw [array_list_get]
  let f : Fin n → ℕ × Code w := fun k=>(k.val,v k)
  have toFn : i.val<(List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
  have getEq := same_list_get (LiteralSparsePacket.coords_ofFn v) i.val good toFn
  have computed : (List.ofFn f).get ⟨i.val,toFn⟩=(i.val,v i) := by
    rw [List.get_eq_getElem, List.getElem_ofFn] <;> rfl
  exact congrArg Prod.snd (getEq.trans computed)

theorem vector_shape {w n i : ℕ} {bits tail : List Bool} {xs : SparseSequentialBits.Tape w}
    (done : LiteralSparsePacket.readVec w i n bits=some (xs,tail)) :
    ∃ v : Fin n→KalaiExactCoin.Word w,xs=List.ofFn (fun j=>(i+j.val,LiteralSparsePacket.readCode w (v j))) := by
  induction n generalizing i bits tail xs with
  | zero =>
    have eq : ([],bits)=(xs,tail) := Option.some.inj (by simpa only [LiteralSparsePacket.readVec] using done)
    exact ⟨Fin.elim0,(congrArg Prod.fst eq).symm⟩
  | succ n ih =>
    cases head : KalaiExactCoin.readWord w bits with
    | none => simp [LiteralSparsePacket.readVec,head] at done
    | some ret =>
      obtain ⟨a,rest⟩ := ret
      cases body : LiteralSparsePacket.readVec w (i+1) n rest with
      | none => simp [LiteralSparsePacket.readVec,head,body] at done
      | some ret =>
        obtain ⟨ys,bs⟩ := ret
        obtain ⟨v,hv⟩ := ih body
        have eq : ((i,LiteralSparsePacket.readCode w a)::ys,bs)=(xs,tail) :=
          Option.some.inj (by simpa only [LiteralSparsePacket.readVec,head,body] using done)
        have hx : (i,LiteralSparsePacket.readCode w a)::ys=xs := congrArg Prod.fst eq
        refine ⟨Fin.cases a v,?_⟩
        rw [←hx,hv,List.ofFn_succ]
        simp only [Fin.val_zero,Nat.add_zero,Fin.cases_zero,Fin.val_succ,Fin.cases_succ]
        congr 1
        apply congrArg List.ofFn
        funext z
        exact Prod.ext (by omega) rfl

theorem packet_words {j m c w : ℕ} {bits tail : List Bool} {p : Packet w}
    (done : LiteralSparsePacket.read j m c w bits=some (p,tail)) :
    ∃ (d : Fin m→KalaiExactCoin.Word w) (e : Fin c→KalaiExactCoin.Word w) (v u : Fin m→KalaiExactCoin.Word w),
      p.left=coordinates (fun i=>LiteralSparsePacket.readCode w (d i)) ∧
      p.right=coordinates (fun i=>LiteralSparsePacket.readCode w (e i)) ∧
      p.vector=coordinates (fun i=>LiteralSparsePacket.readCode w (v i)) ∧
      p.test=coordinates (fun i=>LiteralSparsePacket.readCode w (u i)) := by
  unfold LiteralSparsePacket.read at done
  split at done
  · contradiction
  · split at done
    · contradiction
    · rename_i hd
      split at done
      · contradiction
      · rename_i he
        split at done
        · contradiction
        · rename_i hv
          split at done
          · contradiction
          · rename_i hu
            simp only [Option.some.injEq,Prod.mk.injEq] at done
            obtain ⟨rfl,rfl⟩ := done
            obtain ⟨d,hd'⟩ := vector_shape hd
            obtain ⟨e,he'⟩ := vector_shape he
            obtain ⟨v,hv'⟩ := vector_shape hv
            obtain ⟨u,hu'⟩ := vector_shape hu
            exact ⟨d,e,v,u,by simpa [LiteralSparsePacket.coords_ofFn] using hd',
              by simpa [LiteralSparsePacket.coords_ofFn] using he',by simpa [LiteralSparsePacket.coords_ofFn] using hv',
              by simpa [LiteralSparsePacket.coords_ofFn] using hu'⟩

theorem packet_shape {j m c w : ℕ} {bits tail : List Bool} {p : Packet w}
    (done : LiteralSparsePacket.read j m c w bits=some (p,tail)) :
    ∃ (d : Fin m → Code w) (e : Fin c → Code w) (v u : Fin m → Code w),
      p.left=coordinates d ∧ p.right=coordinates e ∧ p.vector=coordinates v ∧ p.test=coordinates u := by
  obtain ⟨d,e,v,u,hd,he,hv,hu⟩ := packet_words done
  exact ⟨_,_,_,_,hd,he,hv,hu⟩

/-- The actual `readCode` constructor carries one link per coefficient.
This evaluation walks only the links up to the requested index. -/
def coordinateRun : (w : ℕ)→KalaiExactCoin.Word w→Fin w→ZMod 2×ℕ
  | 0,_,i => i.elim0
  | w+1,(b,tail),i => Fin.cases (if b then 1 else 0,1) (fun j=>
    let x := coordinateRun w tail j
    (x.1,x.2+1)) i

theorem coordinate_run (w : ℕ) (a : KalaiExactCoin.Word w) (i : Fin w) :
    coordinateRun w a i=(LiteralSparsePacket.readCode w a i,i.val+1) := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    obtain ⟨b,tail⟩ := a
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simp only [coordinateRun,Fin.cases_succ,ih,LiteralSparsePacket.readCode,Fin.val_succ]

theorem coordinate_slots (w : ℕ) (a : KalaiExactCoin.Word w) :
    (∑ i : Fin w,(coordinateRun w a i).2)≤w*w := by
  calc
    _ ≤ ∑ _i : Fin w,w := Finset.sum_le_sum (fun i _=>by
      rw [coordinate_run]
      exact i.isLt)
    _ = _ := by simp

def field (m : ℕ) : Option SparseBitPolynomial.Word :=
  SparseBitSeed.search (width m) (SparseBitSeed.candidates (width m))

def solvePacket {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (p : Packet (width m)) : Option (List (ℕ×ZMod 2)) :=
  if h : p.mark<m then
    (field m).bind fun f=>(BitSparseCorePrice.trial f fw bw ⟨p.mark,h⟩
      (load m p.left) (load c p.right) (load m p.vector) (load m p.test)).reply
  else none

def run {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (bits : List Bool) : Option (List (ℕ×ZMod 2))×List Bool :=
  match LiteralSparsePacket.read j m c (width m) bits with
  | none => (none,bits)
  | some (p,tail) => (solvePacket fw bw p,tail)

theorem full_prefix {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (bits : List Bool) (room : j+(3*m+c)*(width m)≤bits.length) :
    (run fw bw j bits).2.length+(j+(3*m+c)*(width m))=bits.length := by
  obtain ⟨p,tail,done,count⟩ := BitSparsePublic.packet_total j m c (width m) bits room
  simpa only [run,done] using count

theorem packet_value {X : Type*} (code : X→ℕ) (table : List (List X)) (m : ℕ)
    (p : Packet (width m))
    (d v u : Fin m → Code (width m)) (e : Fin (LatePublicSparseErasure.keys code table).length → Code (width m))
    (hd : p.left=coordinates d) (he : p.right=coordinates e)
    (hv : p.vector=coordinates v) (hu : p.test=coordinates u) :
    let rs := LatePublicSparseErasure.supports code table m
    solvePacket (tabulate rs) (columns rs) p=
      LiteralNumericReplay.raw code table m p.mark p.left p.right p.vector p.test := by
  intro rs
  rw [hd,he,hv,hu,←BitSparsePublic.raw_value code table m p.mark d v u e]
  unfold solvePacket BitSparsePublic.run
  by_cases h : p.mark<m
  · rw [dif_pos h,dif_pos h]
    apply congrArg (Option.bind (field m))
    funext f
    rw [BitSparseCorePrice.trial_decode,hd,he,hv,hu,load_decode,load_decode,load_decode,load_decode]
  · rw [dif_neg h,dif_neg h]

section Archive
open NativeMixedLedger NativeObservedArchive NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate
open MainPrivatePostQuota MainPrivateEpochProbability MainInternalChildLoop

def archive {N raw a : ℕ} (F : Family N a) (pivots : PivotRows a)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool) :
    Outcome N (LiteralReachedArchive.Payload a)×List Bool :=
  let m := rows.length+pivots.length
  let table := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw a)
  let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) table m
  let result := run (tabulate rs) (columns rs) j bits
  ((match result.1 with | none => .failed | some payload => .row (pivots,payload)),result.2)

theorem archive_value {N raw a : ℕ} (F : Family N a) (pivots : PivotRows a)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool) :
    archive F pivots rows j bits=LiteralSparsePacket.run F pivots rows j bits := by
  unfold archive run LiteralSparsePacket.run
  dsimp only
  let m := rows.length+pivots.length
  let table := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw a)
  let c := (LatePublicSparseErasure.keys (RetainedColumnCodes.code F.probeCount) table).length
  let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) table m
  change ((match (match LiteralSparsePacket.read j m c (width m) bits with
      | none => (none,bits) | some (p,tail) => (solvePacket (tabulate rs) (columns rs) p,tail)).1 with
      | none => (MainInternalChildLoop.Outcome.failed : Outcome N (LiteralReachedArchive.Payload a))
      | some payload => .row (pivots,payload)),_) =
      (match LiteralSparsePacket.read j m c (width m) bits with
      | none => (.failed,bits)
      | some (p,tail) => (LiteralPublicPhase.run F pivots p.mark p.left p.right p.vector p.test rows,tail))
  cases returned : LiteralSparsePacket.read j m c (width m) bits with
  | none => rfl
  | some out =>
    obtain ⟨p,tail⟩ := out
    obtain ⟨d,e,v,u,hd,he,hv,hu⟩ := packet_shape returned
    have same := packet_value (RetainedColumnCodes.code F.probeCount) table m p d v u e hd he hv hu
    simp only [Prod.fst,Prod.snd,LiteralPublicPhase.run]
    rw [same]
    rfl

/-- The actual reached phase invokes one sparse packet after its successful
pivot branch. Factor and failed branches leave the input untouched. -/
def afterPivot {N raw a : ℕ} {W : Type*} (F : Family N a) (packRows : W→PivotRows a)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool) (pivots : Outcome N W) :
    Outcome N (Family N a×LiteralReachedArchive.Payload a)×List Bool :=
  match pivots with
  | .failed => (.failed,bits)
  | .factor d hd => (.factor d hd,bits)
  | .row w =>
    match archive F (packRows w) rows j bits with
    | (.failed,tail) => (.failed,tail)
    | (.factor d hd,tail) => (.factor d hd,tail)
    | (.row x,tail) => (.row (F,x),tail)

theorem afterPivot_value {N raw a : ℕ} {W : Type*} (F : Family N a) (packRows : W→PivotRows a)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool) (pivots : Outcome N W) :
    afterPivot F packRows rows j bits pivots=LiteralLateFirstReturn.afterPivot F packRows rows j bits pivots := by
  cases pivots with
  | failed => rfl
  | factor d hd => rfl
  | row w =>
    simp only [afterPivot,LiteralLateFirstReturn.afterPivot,archive_value]
    rfl

end Archive

/-- At most `j+(3*m+c)*w` bit reads and four scalar-vector loads. The
scalar words parsed here have depth `w`. A coordinate descent visits at
most `w` links, so charging all `w` coordinates requires a quadratic
factor. Evaluating the mark by the literal recursive value costs at most
a cubic number of bounded-width elementary operations. The read budget
also covers partial parses. -/
def packetSlots (m c j w : ℕ) : ℕ := 8*((3*m+c)*(w+1)^2+(j+1)^3+1)

def area (m c S j : ℕ) : ℕ := (m+1)*(S+c)+(m+1)^2+j+1

private theorem printed_le (m c S j : ℕ) : BitSparseCost.printedCharge m c S j≤512*area m c S j := by
  unfold BitSparseCost.printedCharge area
  nlinarith only [Nat.zero_le m,Nat.zero_le c,Nat.zero_le S,Nat.zero_le j,
    Nat.zero_le (m*m),Nat.zero_le (m*S),Nat.zero_le (m*c)]

def reachedSlots {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (bits : List Bool) : ℕ :=
  packetSlots m c j (width m)+
  match LiteralSparsePacket.read j m c (width m) bits with
  | none => 0
  | some (p,_) => if h : p.mark<m then
      match field m with
      | none => BitSparseCorePrice.seedSlots (width m)
      | some f => BitSparseCorePrice.residentSlots f fw bw ⟨p.mark,h⟩
          (load m p.left) (load c p.right) (load m p.vector) (load m p.test) j
    else 0

theorem reached_slots {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (bits : List Bool) :
    let S := (edges fw.get).length+(edges bw.get).length
    BitSparseCorePrice.bitPrice A (reachedSlots fw bw j bits)≤
      BitSparseCorePrice.bitPrice A (packetSlots m c j (width m))+
      (A+1)*(327680*(width m+1)^4)*area m c S j := by
  intro S
  unfold reachedSlots BitSparseCorePrice.bitPrice
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  split
  · simp
  · rename_i p _tail _parsed
    split
    · rename_i h
      have mp : 0<m := Nat.zero_lt_of_lt h
      let s := SparseFieldSeedSearch.picked (width m) (SparseSolverField.width_pos mp)
      rw [show field m=some (SparseBitField.seedWord s) from SparseBitSeed.exact_word _ _]
      have actual := BitSparseCorePrice.resident_slots s fw bw ⟨p.mark,h⟩ (load m p.left) (load c p.right)
        (load m p.vector) (load m p.test) j
      have printed := BitSparseCorePrice.printed_slots_upper m c S j (width m)
      calc
        _ ≤ (A+1)*(640*(width m+1)^4)*BitSparseCost.printedCharge m c S j := by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (A+1) (actual.trans printed)
        _ ≤ (A+1)*(640*(width m+1)^4)*(512*area m c S j) := Nat.mul_le_mul_left _ (printed_le m c S j)
        _ = _ := by ring
    · simp

theorem width_size (m : ℕ) : width m≤6+2*m.size := by
  have power : 64*m^2≤2^(6+2*m.size) := by
    calc
      _ ≤ 64*(2^m.size)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self m).le _)
      _ = _ := by rw [pow_add,Nat.mul_comm 2 m.size,pow_mul]; norm_num
  unfold width
  exact (Nat.clog_mono_right 2 power).trans_eq (Nat.clog_pow _ _ (by decide : 1<2))

theorem polylog_price {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (bits : List Bool) (mark : j≤A) (field : width m≤A) :
    let S := (edges fw.get).length+(edges bw.get).length
    BitSparseCorePrice.bitPrice A (reachedSlots fw bw j bits)≤
      (A+1)*(327728*(A+1)^4)*area m c S j := by
  intro S
  let K := (A+1)^4
  let P := area m c S j
  have one : 1≤K := Nat.one_le_pow _ _ (by omega)
  have w2 : (width m+1)^2≤K :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right field 1) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 2≤4))
  have j3 : (j+1)^3≤K :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right mark 1) 3).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 3≤4))
  have w4 : (width m+1)^4≤K := Nat.pow_le_pow_left (Nat.add_le_add_right field 1) 4
  have mm : m≤(m+1)^2 := by nlinarith only [Nat.zero_le m,Nat.zero_le (m*m)]
  have cc : c≤(m+1)*(S+c) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul (show 1≤m+1 by omega) (show c≤S+c by omega)
  have space : 3*m+c+2≤6*P := by dsimp only [P,area]; omega
  have packet : packetSlots m c j (width m)≤48*K*P := by
    unfold packetSlots
    calc
      _ ≤ 8*((3*m+c)*K+K+K) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ w2) j3) one)
      _ = 8*((3*m+c+2)*K) := by ring
      _ ≤ 8*((6*P)*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ space)
      _ = _ := by ring
  have core := reached_slots fw bw j A bits
  change BitSparseCorePrice.bitPrice A (reachedSlots fw bw j bits)≤(A+1)*(327728*K)*P
  calc
    _ ≤ BitSparseCorePrice.bitPrice A (packetSlots m c j (width m))+(A+1)*(327680*(width m+1)^4)*P := core
    _ ≤ (A+1)*(48*K*P)+(A+1)*(327680*K)*P :=
      Nat.add_le_add (Nat.mul_le_mul_left _ packet)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w4)))
    _ = _ := by ring

end BitSparseCoreMounted
set_option linter.hashCommand false in
#print axioms BitSparseCoreMounted.archive_value
set_option linter.hashCommand false in
#print axioms BitSparseCoreMounted.afterPivot_value
set_option linter.hashCommand false in
#print axioms BitSparseCoreMounted.coordinate_run
set_option linter.hashCommand false in
#print axioms BitSparseCoreMounted.coordinate_slots
set_option linter.hashCommand false in
#print axioms BitSparseCoreMounted.full_prefix
set_option linter.hashCommand false in
#print axioms BitSparseCoreMounted.reached_slots
set_option linter.hashCommand false in
#print axioms BitSparseCoreMounted.polylog_price
