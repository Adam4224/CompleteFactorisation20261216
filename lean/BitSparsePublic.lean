module

public import BitSparseCost
public import LiteralNumericReplay

@[expose] public section

/-! Astra 6.2. Pointwise replacement of the original public numerical
solver after archive occurrences have been read and their keys mounted.
This path uses the actual compact supports and their bucket transpose. -/
namespace BitSparsePublic
open BitSparseIndexed BitSparseCost
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (coordinates edges)
open SparseSolverField (Seed width)
open SparseRecoveryCodec (Code isZeroCode)
open SparseBitField (seedWord)
open LatePublicSparseErasure (keys supports)
open scoped BigOperators
set_option maxHeartbeats 9500000

theorem keyed_tabulate {n : ℕ} {V : Type*} (x : Fin n→V) :
    keyed (tabulate x)=coordinates x := by
  unfold keyed
  apply congrArg coordinates
  funext i
  exact get_tabulate x i

theorem edges_tabulate {m c : ℕ} (rows : Fin m→List (Fin c)) :
    edges (tabulate rows).get=edges rows := by
  apply congrArg edges
  funext i
  exact get_tabulate rows i

theorem edges_length_sum {m c : ℕ} (rows : Fin m→List (Fin c)) :
    (edges rows).length=∑ i,(rows i).length := by
  rw [SparseSequentialProducts.edges_length,←List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  rfl

def items {m c : ℕ} (b : Table c (List (Fin m))) : ℕ := ∑ j,(b.get j).length

theorem add_items {m c : ℕ} (i : Fin m) (j : Fin c) (b : Table c (List (Fin m))) :
    items (SparseSupportTranspose.add i j b)=items b+1 := by
  classical
  unfold items
  calc
    _ = ∑ l : Fin c,((b.get l).length+if j=l then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [SparseSupportTranspose.add,SparseSupportTranspose.Table.set_get]
      by_cases e : j=l
      · subst l
        simp
      · simp [e]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem spread_items {m c : ℕ} (i : Fin m) (js : List (Fin c)) (b : Table c (List (Fin m))) :
    items (SparseSupportTranspose.spread i js b)=items b+js.length := by
  induction js with
  | nil => simp [SparseSupportTranspose.spread]
  | cons j js ih =>
    simp only [SparseSupportTranspose.spread,List.foldr_cons,add_items,List.length_cons]
    change items (SparseSupportTranspose.spread i js b)+1=_
    rw [ih,Nat.add_assoc]

theorem bucket_items {m c : ℕ} (rows : Fin m→List (Fin c)) (is : List (Fin m)) :
    items (is.foldr (fun i b=>SparseSupportTranspose.spread i (rows i) b)
      (SparseSupportTranspose.Table.fill c []))=((is.map fun i=>(rows i).length).sum) := by
  induction is with
  | nil => simp [items,SparseSupportTranspose.Table.fill_get]
  | cons i is ih => simp only [List.foldr_cons,spread_items,ih,List.map_cons,List.sum_cons,Nat.add_comm]

/-- Each occurrence is copied once to the opposite orientation, including
duplicate entries on a malformed input. An empty row still owns a slot. -/
theorem oriented_lengths {m c : ℕ} (rows : Fin m→List (Fin c)) :
    (edges (tabulate rows).get).length=(∑ i,(rows i).length) ∧
      (edges (columns rows).get).length=(∑ i,(rows i).length) := by
  constructor
  · rw [edges_tabulate,edges_length_sum]
  · rw [edges_length_sum]
    change items (columns rows)=_
    rw [columns,bucket_items,←SparseSequentialProducts.edges_length,edges_length_sum]

def run {X : Type*} (code : X→ℕ) (table : List (List X)) (m mark : ℕ)
    (d v u : Fin m → Code (width m)) (e : Fin (keys code table).length → Code (width m)) :
    Option (List (ℕ×ZMod 2)) :=
  if h : mark<m then
    let rs := supports code table m
    let cs := columns rs
    (SparseBitSeed.search (width m) (SparseBitSeed.candidates (width m))).bind fun f=>
      (trial f (tabulate rs) cs ⟨mark,h⟩ (tabulate d) (tabulate e) (tabulate v) (tabulate u)).reply
  else none

theorem check_outside {m c k : ℕ} (s : Seed k) (bw : List (ℕ×ℕ)) (z : Table m (Code k))
    (mark : ℕ) (bad : m≤mark) : SparseSequentialTrial.check c bw mark (keyed z)=none := by
  have h : (keyed z).length≤mark := by simpa only [keyed_length]
  have zero : isZeroCode (0:Code k)=true := (SparseRecoveryCodec.zero_iff s _).mpr (SparseRecoveryCodec.codec_zero s)
  simp only [SparseSequentialTrial.check,SparseSequentialTrial.atCoordinate,
    List.getD_eq_default _ _ h,zero,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false]

theorem trial_outside {m c k : ℕ} (s : Seed k) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Table m (Code k)) (e : Table c (Code k)) (v u : Table m (Code k)) (mark : ℕ) (bad : m≤mark) :
    SparseSequentialTrial.trial (seedWord s) m c (edges fw.get) (edges bw.get) mark
       (keyed d) (keyed e) (keyed v) (keyed u)=none := by
  dsimp only [SparseSequentialTrial.trial]
  cases SparseRecoveryEuclid.recover (seedWord s) m
      (SparseSequentialBits.observations (seedWord s) m c (edges fw.get) (edges bw.get)
        (keyed d) (keyed e) (keyed u) (2*m) (keyed v)) with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    split
    · rw [←replay_value]
      exact check_outside s _ _ mark bad
    · rfl

/-- Includes the empty row matrix and every out-of-range mark. No
feasibility, uniqueness, parity, or certified-history hypothesis is needed. -/
theorem raw_value {X : Type*} (code : X→ℕ) (table : List (List X)) (m mark : ℕ)
    (d v u : Fin m → Code (width m)) (e : Fin (keys code table).length → Code (width m)) :
    run code table m mark d v u e = LiteralNumericReplay.raw code table m mark
      (coordinates d) (coordinates e) (coordinates v) (coordinates u) := by
  dsimp only [run,LiteralNumericReplay.raw]
  rw [←keyed_tabulate d,←keyed_tabulate e,←keyed_tabulate v,←keyed_tabulate u]
  by_cases mh : mark<m
  · rw [dif_pos mh]
    cases SparseBitSeed.search (width m) (SparseBitSeed.candidates (width m)) with
    | none => rfl
    | some f =>
      simp only [Option.bind_some,trial_value,edges_tabulate,keyed_tabulate,LiteralNumericReplay.trial_eq]
  · rw [dif_neg mh]
    have bad : m≤mark := Nat.le_of_not_gt mh
    by_cases mp : 0<m
    · let s := SparseFieldSeedSearch.picked (width m) (SparseSolverField.width_pos mp)
      rw [SparseBitSeed.exact_word]
      simp only [Option.bind_some]
      rw [keyed_tabulate,keyed_tabulate,keyed_tabulate,keyed_tabulate,LiteralNumericReplay.trial_eq]
      rw [←edges_tabulate (supports code table m),←keyed_tabulate d,←keyed_tabulate e,
        ←keyed_tabulate v,←keyed_tabulate u]
      exact (trial_outside s _ _ _ _ _ _ mark bad).symm
    · have mz : m=0 := by omega
      subst m
      cases SparseBitSeed.search (width 0) (SparseBitSeed.candidates (width 0)) with
      | none => rfl
      | some f =>
        simp only [Option.bind_some,keyed_tabulate,LiteralNumericReplay.trial_eq]
        rfl

/-- The mounted public caller obtains its exact result from the same
trial to which the index-operation budget applies. `j` is the mark width. -/
theorem actual_core {X : Type*} (code : X→ℕ) (table : List (List X)) (m : ℕ) (i : Fin m)
    (d v u : Fin m → Code (width m)) (e : Fin (keys code table).length → Code (width m)) (j : ℕ) :
    let c := (keys code table).length
    let rs := supports code table m
    let fw := tabulate rs
    let bw := columns rs
    let w := width m
    let s := SparseFieldSeedSearch.picked w (SparseSolverField.width_pos (Nat.zero_lt_of_lt i.isLt))
    let r := trial (seedWord s) fw bw i (tabulate d) (tabulate e) (tabulate v) (tabulate u)
    let reads := (observe (seedWord s) fw bw (tabulate d) (tabulate e) (tabulate u) (2*m) (tabulate v)).1
    let q := (SparseRecoveryTrace.shifts (seedWord s) m (2*m) (SparseRecoveryEuclid.first w m)
      (SparseRecoveryEuclid.second reads.reverse)).sum
    let S := ∑ a : Fin m,(rs a).length
    run code table m i.val d v u e=r.reply ∧
      charged m c (2*S) j q (SparseBitSeed.candidates w).length r≤printedCharge m c (2*S) j := by
  intro c rs fw bw w s r reads q S
  have edges := oriented_lengths rs
  have occ : (SparseSequentialProducts.edges fw.get).length+(SparseSequentialProducts.edges bw.get).length=2*S := by
    change (SparseSequentialProducts.edges (tabulate rs).get).length+
      (SparseSequentialProducts.edges (columns rs).get).length=2*∑ a : Fin m,(rs a).length
    rw [edges.1,edges.2,two_mul]
  constructor
  · unfold run
    rw [dif_pos i.isLt,SparseBitSeed.exact_word]
    rfl
  · rw [←occ]
    exact actual_bit_bound s fw bw i (tabulate d) (tabulate e) (tabulate v) (tabulate u) j

section Caller
open NativeMixedLedger NativeObservedArchive NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate
open MainPrivatePostQuota MainPrivateEpochProbability MainInternalChildLoop

theorem read_word_total (w : ℕ) (bits : List Bool) (h : w≤bits.length) :
    ∃ x rest,KalaiExactCoin.readWord w bits=some (x,rest) := by
  induction w generalizing bits with
  | zero => exact ⟨(),bits,rfl⟩
  | succ w ih =>
    cases bits with
    | nil => simp at h
    | cons b bits =>
      obtain ⟨x,rest,done⟩ := ih bits (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using h)
      exact ⟨(b,x),rest,by simp [KalaiExactCoin.readWord,done]⟩

theorem read_vec_total (w n i : ℕ) (bits : List Bool) (h : n*w≤bits.length) :
    ∃ x rest,LiteralSparsePacket.readVec w i n bits=some (x,rest) ∧ rest.length+n*w=bits.length := by
  induction n generalizing bits i with
  | zero => exact ⟨[],bits,rfl,by simp⟩
  | succ n ih =>
    have budget : n*w+w≤bits.length := by simpa only [Nat.succ_mul] using h
    obtain ⟨a,rest,head⟩ := read_word_total w bits ((Nat.le_add_left _ _).trans budget)
    have l := KalaiExactCoin.read_word_length head
    obtain ⟨x,tail,body,len⟩ := ih (i+1) rest (by omega)
    refine ⟨(i,LiteralSparsePacket.readCode w a)::x,tail,?_,?_⟩
    · simp only [LiteralSparsePacket.readVec,head,body]
    · rw [Nat.succ_mul]; omega

/-- Every complete bit prefix gives one packet. The output cursor has
advanced by exactly the fixed budget even when the returned mark is invalid. -/
theorem packet_total (j m c w : ℕ) (bits : List Bool) (h : j+(3*m+c)*w≤bits.length) :
    ∃ p tail,LiteralSparsePacket.read j m c w bits=some (p,tail) ∧
      tail.length+(j+(3*m+c)*w)=bits.length := by
  have area : (3*m+c)*w=m*w+c*w+m*w+m*w := by ring
  rw [area] at h ⊢
  generalize mEq : m*w = mBits at h ⊢
  generalize cEq : c*w = cBits at h ⊢
  obtain ⟨mark,a,hm⟩ := read_word_total j bits (by omega)
  have la := KalaiExactCoin.read_word_length hm
  obtain ⟨d,b,hd,lb⟩ := read_vec_total w m 0 a (by rw [mEq]; omega)
  rw [mEq] at lb
  obtain ⟨e,v,he,lv⟩ := read_vec_total w c 0 b (by rw [cEq]; omega)
  rw [cEq] at lv
  obtain ⟨x,u,hx,lu⟩ := read_vec_total w m 0 v (by rw [mEq]; omega)
  rw [mEq] at lu
  obtain ⟨y,tail,hy,lt⟩ := read_vec_total w m 0 u (by rw [mEq]; omega)
  rw [mEq] at lt
  refine ⟨⟨KalaiExactCoin.value j mark,d,e,x,y⟩,tail,?_,by omega⟩
  simp only [LiteralSparsePacket.read,hm,hd,he,hx,hy]

/-- Move the result of the indexed core across the exact original public
packet boundary. In particular, the same bits remain after every result. -/
theorem archive_packet {N raw a j : ℕ} (F : Family N a) (pivots : PivotRows a)
    (rows : NativePhysicalPrepared.Returned raw)
    (t : let m := rows.length+pivots.length
         let table := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw a)
         let c := (keys (RetainedColumnCodes.code F.probeCount) table).length
         KalaiExactCoin.Word j×Seed.Tape (width m) (Fin m) (Fin c))
    (tail : List Bool) :
    let m := rows.length+pivots.length
    let table := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw a)
    let mark := KalaiExactCoin.value j t.1
    LiteralSparsePacket.run F pivots rows j (LiteralSparsePacket.write t++tail)=
      ((match BitSparsePublic.run (RetainedColumnCodes.code F.probeCount) table m mark t.2.1.1 t.2.2.1 t.2.2.2 t.2.1.2 with
        | none => MainInternalChildLoop.Outcome.failed
        | some payload => MainInternalChildLoop.Outcome.row (pivots,payload)),tail) := by
  dsimp only [LiteralSparsePacket.run]
  rw [LiteralSparsePacket.roundtrip]
  dsimp only [LiteralSparsePacket.packet,LiteralPublicPhase.run]
  rw [raw_value]
  rfl

/-- A parser rejection occurs within the bounded prefix and preserves
the entire input to the caller. -/
theorem archive_short {N raw a : ℕ} (F : Family N a) (pivots : PivotRows a)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool) :
    let m := rows.length+pivots.length
    let table := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw a)
    let c := (keys (RetainedColumnCodes.code F.probeCount) table).length
    LiteralSparsePacket.read j m c (width m) bits=none →
      LiteralSparsePacket.run F pivots rows j bits=(MainInternalChildLoop.Outcome.failed,bits) ∧
        bits.length<j+(3*m+c)*(width m) := by
  intro m table c h
  constructor
  · unfold LiteralSparsePacket.run
    change (match LiteralSparsePacket.read j m c (width m) bits with
      | none => (MainInternalChildLoop.Outcome.failed,bits)
      | some (z,tail) => (LiteralPublicPhase.run F pivots z.mark z.left z.right z.vector z.test rows,tail))=_
    rw [h]
  · by_contra hn
    obtain ⟨p,tail,done,_⟩ := packet_total j m c (width m) bits (by omega)
    rw [h] at done
    cases done

end Caller

end BitSparsePublic
set_option linter.hashCommand false in
#print axioms BitSparsePublic.raw_value
set_option linter.hashCommand false in
#print axioms BitSparsePublic.oriented_lengths
set_option linter.hashCommand false in
#print axioms BitSparsePublic.archive_packet
set_option linter.hashCommand false in
#print axioms BitSparsePublic.packet_total
set_option linter.hashCommand false in
#print axioms BitSparsePublic.actual_core
set_option linter.hashCommand false in
#print axioms BitSparsePublic.archive_short
