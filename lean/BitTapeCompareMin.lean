module

public import BitTapeGcd
public import BitTapeModDivision

@[expose] public section

/-! Select the smaller of two padded low-first words while retaining
both inputs. The comparison uses the same final borrow as subtraction. -/
namespace BitTape.Compare.Min
open BitXHeap (sub subDigit)
open BitTape.Pick.Scalar (num)
open BitTape.Mod

inductive Stack where
  | x | y | xBack | yBack | out
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.x,.y,.xBack,.yBack,.out}
  complete i := by cases i <;> simp

inductive PC where
  | scan (borrow : Bool)
  | restore (chooseX : Bool)
  | done
  deriving Fintype, DecidableEq

def store (x y xb yb o : List Cell) : Store Stack Cell
  | .x => x
  | .y => y
  | .xBack => xb
  | .yBack => yb
  | .out => o

def scanCmd (a b : Cell) : Stack → Cmd Cell
  | .x | .y => .pop
  | .xBack => .push a
  | .yBack => .push b
  | .out => .stay

def restoreCmd (a b o : Cell) : Stack → Cmd Cell
  | .x => .push a
  | .y => .push b
  | .xBack | .yBack => .pop
  | .out => .push o

def rule : Rule Stack Cell PC
  | .scan c,v =>
    match v .x,v .y with
    | some (.bit a), some (.bit b) => (.scan (subDigit a b c).2,scanCmd (.bit a) (.bit b))
    | _,_ => (.restore c,fun _=>.stay)
  | .restore chooseX,v =>
    match v .xBack,v .yBack with
    | some a, some b => (.restore chooseX,restoreCmd a b (if chooseX then a else b))
    | _,_ => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def price (w : ℕ) : ℕ := 2*w+2

theorem scan (x y : List Bool) (len : x.length=y.length) (xb yb : List Cell) (c : Bool) :
    Runs rule (.scan c) (store (bits x) (bits y) xb yb []) (.restore (sub x y c).2)
      (store [] [] ((bits x).reverse ++ xb) ((bits y).reverse ++ yb) []) (x.length+1) := by
  induction x generalizing y xb yb c with
  | nil =>
    have ey := List.length_eq_zero_iff.mp len.symm
    subst y
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have one : Runs rule (.scan c) (store (bits (a :: x)) (bits (b :: y)) xb yb [])
          (.scan (subDigit a b c).2) (store (bits x) (bits y) (.bit a :: xb) (.bit b :: yb) []) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have later := ih y (by simpa using len) (.bit a :: xb) (.bit b :: yb) (subDigit a b c).2
      simpa [sub,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans later

private theorem restore (x y xb yb o : List Cell) (fit : xb.length=yb.length) (chooseX : Bool) :
    Runs rule (.restore chooseX) (store x y xb yb o) .done
      (store (xb.reverse ++ x) (yb.reverse ++ y) [] [] ((if chooseX then xb.reverse else yb.reverse) ++ o))
      (xb.length+1) := by
  induction xb generalizing x y yb o with
  | nil =>
    have hy := List.length_eq_zero_iff.mp fit.symm
    subst yb
    cases chooseX <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons a xb ih =>
    cases yb with
    | nil => simp at fit
    | cons b yb =>
      let out := if chooseX then a else b
      have one : Runs rule (.restore chooseX) (store x y (a :: xb) (b :: yb) o)
          (.restore chooseX) (store (a :: x) (b :: y) xb yb (out :: o)) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have later := ih (a :: x) (b :: y) yb (out :: o) (by simpa using fit)
      cases chooseX <;> simpa [out,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans later

theorem runs {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) :
    Runs rule (.scan false) (store (num w a) (num w b) [] [] []) .done
      (store (num w a) (num w b) [] [] (num w (min a b))) (price w) := by
  let x := low a w
  let y := low b w
  have fit : x.length=y.length := by simp [x,y,low]
  have h := scan x y fit [] [] false
  have g := restore [] [] (bits x).reverse (bits y).reverse [] (by simpa using fit) (sub x y false).2
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Verify.bits_length] at h g
  have xval : BitXHeap.value x=a := by
    change BitXHeap.value (low a w)=a
    rw [Update.low_eq,BitXHeap.value_encode ha]
  have yval : BitXHeap.value y=b := by
    change BitXHeap.value (low b w)=b
    rw [Update.low_eq,BitXHeap.value_encode hb]
  have lt : (sub x y false).2 = true ↔ a<b := by rw [BitXHeap.sub_borrow x y fit.symm.le,xval,yval]
  have pick : (if (sub x y false).2 then bits x else bits y) = num w (min a b) := by
    by_cases t : a<b
    · rw [ite_eq_left (lt.mpr t),min_eq_left t.le]; rfl
    · rw [ite_eq_right (mt lt.mp t),min_eq_right (Nat.le_of_not_gt t)]; rfl
  rw [pick] at g
  exact (h.trans g).mono (by simp only [price,x,low,digits_length]; omega)

end BitTape.Compare.Min
