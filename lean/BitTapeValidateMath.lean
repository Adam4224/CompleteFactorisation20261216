module

public import BitTapePassProduct
public import BitTapeDegreeFacts
public import BitSparseCost

@[expose] public section

/-! Value identities for the two validation products and the first
nonzero basis coefficient at the distinguished row. -/
namespace BitTape.Validate
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code isZeroCode)
open SparseSequentialProducts (coordinates coordinates_lookup coordinates_ordered)
open SparseSequentialJoin (attach merge lookup Ordered)
open SparseSequentialTrial (zeroField zeroBinary)
open BitSparseIndexed (keyed tabulate get_tabulate multiply row)
open Sparse (payloads encode)
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def fieldRows {m k : ℕ} (z : Table m (Code k)) : List Row := payloads encode (keyed z)

def mark {k : ℕ} (x : Code k) := (List.finRange k).find? (fun j => decide (x j = 1))

def project {m k : ℕ} (z : Table m (Code k)) (j : Fin k) : Table m (ZMod 2) :=
  tabulate (fun i => z.get i j)

def unary {n : ℕ} (x : Table n (ZMod 2)) : Table n (Code 1) := tabulate (fun i _ => x.get i)

def binary (w : ℕ) (answer : Option (List (ℕ × ZMod 2))) : List Cell :=
  match answer with
  | none => []
  | some xs => output w (payloads (fun b => [decide (b ≠ 0)]) xs)

theorem field_rows {m k : ℕ} (z : Table m (Code k)) :
    fieldRows z = coordinates (fun i => encode (z.get i)) := by
  simp only [fieldRows,payloads,keyed,coordinates,List.map_map,Function.comp_def]

theorem field_order {m k : ℕ} (z : Table m (Code k)) : Ordered (fieldRows z) := by
  rw [field_rows]; exact coordinates_ordered _

theorem field_lookup {m k : ℕ} (z : Table m (Code k)) (i : Fin m) :
    lookup i.val (fieldRows z) = some (encode (z.get i)) := by
  rw [field_rows]; exact coordinates_lookup _ _

theorem field_fit {m k w : ℕ} (z : Table m (Code k)) (fit : m ≤ 2^w) :
    ∀ x ∈ fieldRows z, x.1 < 2^w ∧ x.2.length ≤ k := Sparse.keyed_fit z fit

theorem distinguished {m k : ℕ} (z : Table m (Code k)) (i : Fin m) :
    merge ([(i.val,0)].length+(fieldRows z).length) [(i.val,0)] (fieldRows z) = [(0,encode (z.get i))] := by
  rw [SparseSequentialJoin.merge_correct _ _ _ (by simp) (field_order z) le_rfl]
  simp [attach,field_lookup]

theorem field_zero {m k : ℕ} (z : Table m (Code k)) :
    (fieldRows z).all (fun p => p.2.all (fun b => !b)) = zeroField (keyed z) := by
  simp [fieldRows,payloads,zeroField,List.all_map,Function.comp_def,Degree.encode_zero]

private theorem binary_bit (a : ZMod 2) : decide (a ≠ 0) = decide (a = 1) := by
  revert a
  decide

theorem first_mark {k : ℕ} (x : Code k) :
    (encode x).findIdx? id = (mark x).map Fin.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [encode,List.ofFn_succ,List.findIdx?_cons,id_eq,mark,List.finRange_succ,List.find?_cons]
    rw [binary_bit]
    cases decide (x 0 = 1) with
    | true => simp
    | false =>
      have rest := ih (fun i => x i.succ)
      simp only [encode,mark] at rest
      simp only [Bool.false_eq_true,ite_false,List.find?_map,Function.comp_def,rest,Option.map_map,Fin.val_succ]

theorem chosen_nonzero {k : ℕ} {x : Code k} {j : Fin k} (h : mark x = some j) : x j = 1 := by
  exact of_decide_eq_true (List.find?_some (p:=fun i : Fin k => decide (x i = 1)) h)

theorem chosen_gate {k : ℕ} {x : Code k} {j : Fin k} (h : mark x = some j) : isZeroCode x = false := by
  have trueMem : true ∈ encode x := by
    apply List.mem_ofFn.mpr
    exact ⟨j,by simp [chosen_nonzero h]⟩
  cases eq : isZeroCode x with
  | false => rfl
  | true =>
    rw [←Degree.encode_zero] at eq
    have impossible := (List.all_eq_true.mp eq) true trueMem
    cases impossible

private theorem row_unary {n : ℕ} (x : Table n (ZMod 2)) (indices : List (Fin n)) (b : Fin 1) :
    (row (unary x) indices).1 b = (row x indices).1 := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [row,Pi.add_apply,ih]
    simp only [unary,get_tabulate]

theorem multiply_unary {m n : ℕ} (bw : Table m (List (Fin n))) (x : Table n (ZMod 2)) :
    (multiply bw (unary x)).1 = unary (multiply bw x).1 := by
  simp only [multiply,get_tabulate,unary]
  apply congrArg tabulate
  funext i b
  exact row_unary x (bw.get i) b

private theorem one_zero (v : ZMod 2) : isZeroCode (fun _ : Fin 1 => v) = decide (v=0) := by
  rw [←Degree.encode_zero]
  simp [encode,List.ofFn_succ]

theorem zero_unary {n : ℕ} (x : Table n (ZMod 2)) :
    zeroField (keyed (unary x)) = zeroBinary (keyed x) := by
  simp [zeroField,zeroBinary,keyed,coordinates,unary,List.all_map,Function.comp_def,one_zero]

theorem unary_output {n : ℕ} (w : ℕ) (x : Table n (ZMod 2)) :
    Pass.vector w (unary x) = binary w (some (keyed x)) := by
  simp [Pass.vector,binary,unary,payloads,keyed,coordinates,encode,List.ofFn_succ,List.map_map,Function.comp_def]

theorem check_reply {m c k : ℕ} (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code k)) :
    (BitSparseCost.check bw i z).1 =
      if zeroField (keyed (multiply bw z).1) then
        (mark (z.get i)).bind (fun j =>
          let x := project z j
          if zeroBinary (keyed (multiply bw x).1) then some (keyed x) else none)
      else none := by
  cases f : zeroField (keyed (multiply bw z).1) with
  | false => simp [BitSparseCost.check,f]
  | true =>
    cases h : mark (z.get i) with
    | none =>
      have no := h
      unfold mark at no
      simp only [BitSparseCost.check,f,no,Bool.true_and,ite_true,Option.bind_none]
      split <;> rfl
    | some j =>
      have gate := chosen_gate h
      have set := chosen_nonzero h
      have yes := h
      unfold mark at yes
      simp [BitSparseCost.check,f,yes,gate,set,project]
      rfl

end BitTape.Validate
