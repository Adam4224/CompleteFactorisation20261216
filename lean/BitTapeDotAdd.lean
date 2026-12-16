module

public import BitTapeDotEnds
public import BitTapeScaleRun
public import BitTapeSparseCode

@[expose] public section

/-! Consume the scaled coordinates one row at a time. Fixed layout
permits an XOR with a single accumulator regardless of row order. -/
namespace BitTape.Dot.Sum
set_option autoImplicit false
set_option maxRecDepth 4096

open ScaleRun (maskRow)
open Sparse (encode payloads encode_add length_encode)
open SparseSequentialBits (Tape)
open SparseRecoveryCodec (Code)
variable {k : ℕ}

theorem header_run (t : List Bool) (x a z d : Cells) :
    Runs rule .header (bank (bits t ++ .sep::x) a [] z d)
      .add (bank x a [] z d) (t.length+1) := by
  induction t with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    simp only [bits,List.map_cons,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans ih).mono (by omega)

theorem add_run {u v : List Bool} (len : u.length=v.length) (x r z d : Cells) :
    Runs rule .add (bank (maskRow u ++ x) (maskRow v) r z d)
      .restore (bank x [.last] ((bits (List.zipWith Bool.xor u v)).reverse++r) z d)
      (u.length+1) := by
  induction u generalizing v r with
  | nil =>
    cases v with
    | nil => exact .one rfl (by intro i; cases i <;> rfl)
    | cons => simp at len
  | cons p u ih =>
    cases v with
    | nil => simp at len
    | cons q v =>
      have h := ih (Nat.succ.inj len) (.bit (p ^^ q)::r)
      simp only [ScaleRun.mask_cons,List.cons_append,List.zipWith_cons_cons,bits,List.map_cons,
        List.reverse_cons,List.append_assoc,List.length_cons]
      exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem restore_run (x a r z d : Cells) :
    Runs rule .restore (bank x a r z d)
      .read (bank x (r.reverse++a) [] z d) (r.length+1) := by
  induction r generalizing a with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c r ih =>
    have h := ih (c::a)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

def stored (u : Code k) := maskRow (encode u)

@[simp] theorem stored_length (u : Code k) : (stored u).length=k+1 := by
  simp [stored]

theorem row_run (w i : ℕ) (u v : Code k) (x z d : Cells) :
    Runs rule .read (bank (ready w (i,encode u) ++ x) (stored v) [] z d)
      .read (bank x (stored (u+v)) [] z d) (w+2*k+4) := by
  let rest := stored u ++ x
  have f : Runs rule .read (bank (ready w (i,encode u) ++ x) (stored v) [] z d)
      .header (bank (bits (high i w) ++ .sep::rest) (stored v) [] z d) 1 := by
    simp only [ScaleRun.ready_eq,ScaleRun.badge,List.cons_append,List.append_assoc]
    exact .one rfl (by intro j; cases j <;> rfl)
  have h := header_run (high i w) rest (stored v) z d
  have a := add_run ((length_encode u).trans (length_encode v).symm) x [] z d
  rw [List.append_nil,←encode_add] at a
  have r := restore_run x [.last] (bits (encode (u+v))).reverse z d
  rw [List.reverse_reverse] at r
  exact (((f.trans h).trans a).trans r).mono
    (by simp only [high,low,bits,List.length_reverse,List.length_map,length_encode,digits_length]; omega)

theorem walk (w : ℕ) (xs : Tape k) (v : Code k) (z d : Cells) :
    Runs rule .read (bank (output w (payloads encode xs)) (stored v) [] z d)
      .done (setup [] z (stored ((xs.map Prod.snd).sum+v)++d))
      (xs.length*(w+2*k+4)+(2*k+5)) := by
  induction xs generalizing v with
  | nil =>
    simp only [List.map_nil,List.sum_nil,zero_add,List.length_nil,Nat.zero_mul]
    exact (finish (stored v) z d).mono (by rw [stored_length]; omega)
  | cons e xs ih =>
    obtain ⟨i,u⟩ := e
    have h := row_run w i u v (output w (payloads encode xs)) z d
    have t := ih (u+v)
    rw [List.map_cons,List.sum_cons,List.length_cons]
    dsimp only
    rw [add_comm u,add_assoc]
    exact (h.trans t).mono (by rw [Nat.succ_mul xs.length]; omega)

theorem run (w : ℕ) (xs : Tape k) (d : Cells) :
    Runs rule .init (setup (output w (payloads encode xs)) (stored (0 : Code k)) d)
      .done (setup [] (stored (0 : Code k)) (stored (xs.map Prod.snd).sum++d))
      (xs.length*(w+2*k+4)+(4*k+9)) := by
  have r := initial (output w (payloads encode xs)) (stored (0 : Code k)) d
  have h := walk w xs 0 (stored (0 : Code k)) d
  rw [add_zero] at h
  exact (r.trans h).mono (by rw [stored_length]; omega)

end BitTape.Dot.Sum
#print axioms BitTape.Dot.Sum.run
