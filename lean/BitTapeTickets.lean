module

public import BitTapeTicketsCore

@[expose] public section

namespace BitTape.Tickets
open ScaleRun (maskRow)
open BitTape.Zero (bump bump_low low_zero)
open Lookup (requests)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open SparseRecoveryCodec (Code)

def code (w i : ℕ) : Code w := fun j=>if i.testBit j.val then 1 else 0

theorem digits_fn (i d w : ℕ) :
    digits i d w = List.ofFn (fun j : Fin w => i.testBit (d+j.val)) := by
  induction w generalizing d with
  | zero => rfl
  | succ w ih =>
    rw [List.ofFn_succ,digits,ih]
    apply congrArg (List.cons (i.testBit d))
    apply congrArg List.ofFn
    funext j
    simp only [Fin.val_succ]
    rw [show d+1+j.val=d+(j.val+1) by omega]

theorem code_low (w i : ℕ) : Sparse.encode (code w i) = low i w := by
  rw [Sparse.encode,low,digits_fn]
  apply congrArg List.ofFn
  funext j
  simp only [code,Nat.zero_add]
  by_cases h : i.testBit j.val=true <;> simp [h]

theorem poly_plain (w : ℕ) (ids : List ℕ) :
    BitTape.Field.poly (ids.map (code w)) = plain w ids := by
  simp only [BitTape.Field.poly,BitTape.Field.word,List.flatMap_map,plain,code_low]

theorem plain_cons (w i : ℕ) (ids : List ℕ) :
    plain w (i::ids) = maskRow (low i w) ++ plain w ids := rfl

theorem plain_len (w : ℕ) (ids : List ℕ) :
    (plain w ids).length = ids.length*(w+1) := by
  rw [←poly_plain,BitTape.Field.poly_length,List.length_map]

theorem walk (w j : ℕ) (ids : List ℕ) (s o : L) :
    Runs rule start (bank (plain w ids) (bits (low j w)) [] s [] o)
      start (bank [] (bits (low (j+ids.length) w)) [] ((plain w ids).reverse++s) []
        ((requests w (ids.zipIdx j)).reverse++o)) (ids.length*(3*w+4)) := by
  induction ids generalizing j s o with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .refl _ _
  | cons i ids ih =>
    have h := one w i j (plain w ids) s o
    have g := ih (j+1) ((maskRow (low i w)).reverse++s) ((pack (low i w) [] (low j w)).reverse++o)
    have eq : requests w ((i::ids).zipIdx j) =
        pack (low i w) [] (low j w) ++ requests w (ids.zipIdx (j+1)) := by
      rw [List.zipIdx_cons]
      rfl
    rw [eq,plain_cons,List.length_cons,show j+(ids.length+1)=j+1+ids.length by omega]
    simp only [List.reverse_append,List.append_assoc]
    exact (h.trans g).mono (by ring_nf; omega)

theorem clear (q s o : L) :
    Runs rule .clear (bank [] q [] s [] o) .restore (bank [] [] [] s [] o) (q.length+1) := by
  induction q with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c q ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans ih).mono (by omega)

theorem restore (x s o : L) :
    Runs rule .restore (bank x [] [] s [] o) .output (bank (s.reverse++x) [] [] [] [] o)
      (s.length+1) := by
  induction s generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c s ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::x))).mono (by omega)

theorem send (x y o : L) :
    Runs rule .output (bank x [] y [] [] o) done (setup x [] (o.reverse++y)) (o.length+1) := by
  induction o generalizing y with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c o ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::y))).mono (by omega)

def price (w q : ℕ) := q*(6*w+8)+w+4

theorem run (w : ℕ) (ids : List ℕ) :
    Runs rule start (setup (plain w ids) (template w) [])
      done (setup (plain w ids) [] (requests w ids.zipIdx)) (price w ids.length) := by
  let x := plain w ids
  let q := bits (low ids.length w)
  let y := requests w ids.zipIdx
  have h := walk w 0 ids [] []
  rw [low_zero,Nat.zero_add,List.append_nil,List.append_nil] at h
  have t : Runs rule start (bank [] q [] x.reverse [] y.reverse)
      .clear (bank [] q [] x.reverse [] y.reverse) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have a := restore [] x.reverse y.reverse
  have b := send x [] y.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a b
  exact ((((h.trans t).trans (clear q x.reverse y.reverse)).trans a).trans b).mono (by
    simp only [q,x,y,bits,low,List.length_map,digits_length,plain_len,
      Lookup.requests_length,List.length_zipIdx,price]
    ring_nf; omega)

theorem halts (w : ℕ) (ids : List ℕ) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (setup (plain w ids) (template w) []) p)
      (enter done (setup (plain w ids) [] (requests w ids.zipIdx)) p)
      (2*price w ids.length) :=
  (run w ids).halts stopped p r

end BitTape.Tickets
#print axioms BitTape.Tickets.halts
