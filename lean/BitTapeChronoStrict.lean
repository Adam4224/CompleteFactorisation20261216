module

public import BitTapeChronoStrictCore

@[expose] public section

namespace BitTape.Chrono.Strict
open Tickets (plain plain_cons)
open ScaleRun (maskRow)
open Merge (key key_succ Order order advance)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

theorem back (x p t c : L) :
    Runs rule .back (bank x p [] t c) .more (bank x (t.reverse++p) [] [] c) (t.length+1) := by
  induction t generalizing p with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons a t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (a::p))).mono (by omega)

theorem clear (p c : L) :
    Runs rule .clear (bank [] p [] [] c) .done (setup [] c) (p.length+1) := by
  induction p with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons a p ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans ih).mono (by omega)

theorem flip (i w : ℕ) : (bits (low i w)).reverse=key i w := by
  simp [bits,key,high]

theorem one {i j w : ℕ} (hi : i<2^w) (hj : j<2^w) (x : L) (c : ℕ) :
    Runs rule .more (bank (maskRow (low j w)++x) (key i w) [] [] (tally c))
      .more (bank x (key j w) [] [] (tally (c+1+fee i j))) (3*w+3) := by
  have h := more (low j w) x (key i w) [] (tally c)
  rw [List.append_nil,flip] at h
  have g := cmp i j w x [] (c+1)
  rw [Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,List.append_nil] at g
  have z := back x [] (key j w).reverse (tally (c+1+fee i j))
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,Merge.key_length] at z
  exact ((h.trans g).trans z).mono (by simp [low]; omega)

theorem walk {w i : ℕ} {ids : List ℕ} (hi : i<2^w) (fit : ∀ j∈ids, j<2^w) (c : ℕ) :
    Runs rule .more (bank (plain w ids) (key i w) [] [] (tally c))
      .done (setup [] (tally (c+cost i ids))) (ids.length*(3*w+3)+w+2) := by
  induction ids generalizing i c with
  | nil =>
    have h : Runs rule .more (bank [] (key i w) [] [] (tally c))
        .clear (bank [] (key i w) [] [] (tally c)) 1 :=
      .one rfl (by intro j;cases j <;> rfl)
    exact (h.trans (clear _ _)).mono (by simp;omega)
  | cons j ids ih =>
    have hj := fit j List.mem_cons_self
    have h := one hi hj (plain w ids) c
    have t := ih hj (fun z hz=>fit z (List.mem_cons_of_mem _ hz)) (c+1+fee i j)
    rw [plain_cons,cost,List.length_cons,show c+(1+fee i j+cost j ids)=c+1+fee i j+cost j ids by omega]
    exact (h.trans t).mono (by ring_nf;omega)

def price (w q : ℕ) := q*(3*w+3)+w+2

theorem run {ids : List ℕ} {w : ℕ} (fit : ∀ i∈ids,i<2^w) :
    Runs rule .first (setup (plain w ids) []) .done (setup [] (tally (required ids)))
      (price w ids.length) := by
  cases ids with
  | nil => exact (Runs.one rfl (by intro i;cases i <;> rfl)).mono (by simp [price])
  | cons i ids =>
    have h := first (low i w) (plain w ids) []
    rw [List.append_nil,flip] at h
    have g := walk (fit i List.mem_cons_self) (fun z hz=>fit z (List.mem_cons_of_mem _ hz)) 1
    rw [plain_cons,required,List.length_cons]
    exact (h.trans g).mono (by simp only [low,digits_length,price];ring_nf;omega)

end BitTape.Chrono.Strict
#print axioms BitTape.Chrono.Strict.run
