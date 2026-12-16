module

public import BitTapeOrientCore

@[expose] public section

/-! Copy the old payload as the new unprocessed key. The reversed
old key is already in low-bit order for its role as payload. -/
namespace BitTape.Orient
set_option autoImplicit false
set_option maxRecDepth 4096


def left (w i j : ℕ) := ready w (i,low j w)
def right (w i j : ℕ) := incoming w (j,low i w)

@[simp] theorem length_left (w i j : ℕ) : (left w i j).length=w+w+3 := by
  simp [left,ready,low]

@[simp] theorem length_right (w i j : ℕ) : (right w i j).length=w+w+3 := by
  simp [right,incoming,low]

namespace Swap

theorem key_run (t : List Bool) (s d a b : List Cell) :
    Runs rule .key (bank (bits t ++ .sep::s) d a b)
      .payload (bank s ((bits t).reverse++d) (.sep::((bits t).reverse++a)) b)
      (t.length+1) := by
  induction t generalizing d a with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons u t ih =>
    have h := ih (.bit u::d) (.bit u::a)
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem payload_run (t : List Bool) (s d a b : List Cell) :
    Runs rule .payload (bank (bits t ++ .last::s) d a b)
      .emitSep (bank s d (.last::((bits t).reverse++a)) (.mark::((bits t).reverse++b)))
      (t.length+1) := by
  induction t generalizing a b with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons u t ih =>
    have h := ih (.bit u::a) (.bit u::b)
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem flush_run (s d a b : List Cell) :
    Runs rule .flush (bank s d a b)
      .start (bank s [] a (.last::(d.reverse++b))) (d.length+1) := by
  induction d generalizing b with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons u d ih =>
    have h := ih (u::b)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem row_run (w i j : ℕ) (s a b : List Cell) :
    Runs rule .start (bank (left w i j ++ s) [] a b)
      .start (bank s [] ((left w i j).reverse++a) ((right w i j).reverse++b))
      (3*w+5) := by
  let key := high i w
  let pay := low j w
  let rest := bits pay ++ .last::s
  let d := (bits key).reverse++[]
  let r := .sep::((bits key).reverse++ .mark::a)
  let save := .last::((bits pay).reverse++r)
  let old := .mark::((bits pay).reverse++b)
  have f : Runs rule .start (bank (.mark::(bits key++ .sep::rest)) [] a b)
      .key (bank (bits key ++ .sep::rest) [] (.mark::a) b) 1 :=
    .one rfl (by intro c; cases c <;> rfl)
  have h := key_run key rest [] (.mark::a) b
  have t := payload_run pay s d r b
  have sep : Runs rule .emitSep (bank s d save old)
      .flush (bank s d save (.sep::old)) 1 := .one rfl (by intro c; cases c <;> rfl)
  have out := flush_run s d save (.sep::old)
  have src : left w i j = .mark::(bits key++ .sep::(bits pay++[.last])) := rfl
  have dst : right w i j = bits pay ++ .mark::.sep::(bits (low i w) ++ [.last]) := rfl
  have eq : d=bits (low i w) := by simp [d,key,bits,high]
  have h₀ := (((f.trans h).trans t).trans sep).trans out
  rw [eq] at h₀
  have bound : 1+(key.length+1)+(pay.length+1)+1+((bits (low i w)).length+1) ≤ 3*w+5 := by
    simp only [key,pay,high,low,bits,List.length_map,List.length_reverse,digits_length]
    omega
  simpa [src,dst,rest,save,old,r,List.reverse_append] using h₀.mono bound

end Swap
end BitTape.Orient
#print axioms BitTape.Orient.Swap.row_run
